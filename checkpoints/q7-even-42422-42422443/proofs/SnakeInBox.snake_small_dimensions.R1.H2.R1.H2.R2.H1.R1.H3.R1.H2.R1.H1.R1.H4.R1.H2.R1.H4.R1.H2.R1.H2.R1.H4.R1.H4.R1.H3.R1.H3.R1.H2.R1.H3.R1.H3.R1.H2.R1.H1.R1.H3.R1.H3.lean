import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s13772 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 990873288056438804) (lf 90119) (lf 90119)) (lf 33538930286613) (lf 8389566517) (lf 12080627764)) (node (node (lf 79174434898054) (lf 999913479236878398) (lf 79174434898054) (lf 79174434898054)) (lf 127008023044291) (lf 3391803) (lf 117656066457686)) (node (lf 12550627467) (lf 9003002017000365523092) (lf 810742499852582956) (lf 1044959918186889238)) (node (lf 11342766245) (lf 107598678076771388835266596) (lf 783720900679024684) (lf 1022435875420307518))) (node (node (node (lf 172037) (lf 999913476552523798) (lf 172037) (lf 172037)) (lf 171527639466008) (lf 1007707) (lf 116560715481146)) (node (lf 14026940559) (lf 14027399367) (lf 3473751) (lf 1022413881831981068)) (node (lf 120957017735316) (lf 12691792317210438467608) (lf 954862085975212084) (lf 1022431475360464928)) (node (lf 1417261) (lf 909387) (lf 11543740460) (lf 1022438076188426328))) (node (node (node (lf 204817) (lf 999917875270189088) (lf 204817) (lf 204817)) (lf 68723570860077) (lf 3211529) (lf 917582)) (node (lf 7748434236364146507923) (lf 14027391120) (lf 3375461) (lf 1022413881966198798)) (node (lf 1319057) (lf 9224371956933029675162) (lf 786439) (lf 124805710282790)) (node (lf 91277957943849737030778894) (lf 8389501029) (lf 810743597954924590) (lf 5682263785514463297550))) (node (node (node (lf 1646761) (lf 1044926379994841126) (lf 1646761) (lf 1646761)) (lf 12752126112) (lf 3244321) (lf 14630748250)) (node (lf 963853893275631750) (lf 14698569923) (lf 3219847) (lf 1022435872601735188)) (node (lf 10847144904496058220550) (lf 53332555800609) (lf 1035944471454072916) (lf 124807723647032)) (node (lf 11879686313) (lf 958547) (lf 981880384600621102) (lf 7674728318260832927758)))) (node (node (node (node (lf 155659) (lf 122055723286548) (lf 155659) (lf 155659)) (lf 134152566751396) (lf 2007253) (lf 981883681256456244)) (node (node (lf 1140973581) (lf 999920076709396548) (lf 1140973581) (lf 1140973581)) (lf 1035945575395639430) (lf 3350935) (lf 119855224062042)) (node (lf 981886983751221386) (lf 12618104419557713788998) (lf 11543814188) (lf 1022431474957811738)) (node (lf 15637749925) (lf 1071984270166999238) (lf 810742498443296812) (lf 1022431477776384068))) (node (node (node (lf 1220741) (lf 122056125939738) (lf 1220741) (lf 1220741)) (lf 94905178124558541550665770) (lf 14020088513050675347548) (lf 126456320278586)) (node (lf 14027202705) (lf 15638012101) (lf 3277145) (lf 1022424876948422668)) (node (lf 2214813711) (lf 14564384921) (lf 98964972765236) (lf 1044959918857977888)) (node (lf 33538124849165) (lf 1958125) (lf 954857685445673004) (lf 127558584352872))) (node (node (node (lf 598057) (lf 999895885305741348) (lf 598057) (lf 598057)) (lf 4228341807) (lf 3326217) (lf 119860995244116)) (node (lf 83418980840614172431630340) (lf 14027391120) (lf 3457383) (lf 1022435872199081998)) (node (lf 55528894308389) (lf 1810525) (lf 1089648) (lf 1022435873809694758)) (node (lf 105015105872015) (lf 8523751535) (lf 837765195719196718) (lf 675618013189423118))) (node (node (node (lf 1812045835) (lf 999920075367219248) (lf 1812045835) (lf 1812045835)) (lf 8338874188302428700867) (lf 3309861) (lf 1032288)) (node (lf 3825410069) (lf 51133264076821) (lf 3441021) (lf 1022401787874983958)) (node (lf 8486285992611741450374) (lf 1585320401323098144) (lf 981902375571374166) (lf 124809334456376)) (node (lf 3959857203) (lf 679987) (lf 102266661453876) (lf 999913476015652878)))) (node (node (node (node (lf 77978150488493595035746308) (lf 693636809745448982) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 134152566636692) (lf 8523800663) (lf 98964368785460)) (node (node (lf 2214731789) (lf 999920077514702928) (lf 2214731789) (lf 2214731789)) (lf 5973286983) (lf 3260741) (lf 126452293927014)) (node (lf 10403094669) (lf 119311441649815) (lf 94566926385196) (lf 1022407286104293408)) (node (lf 3959808043) (lf 1908841) (lf 837764095133827116) (lf 1044959921273897028))) (node (node (node (lf 122887) (lf 122056528592928) (lf 122887) (lf 122887)) (lf 94905178124557991190806554) (lf 1720444884832141422) (lf 954865382027067450)) (node (lf 10134659219) (lf 14698504387) (lf 3440987) (lf 1022438071088152588)) (node (lf 4228128783) (lf 1794139) (lf 98964973010996) (lf 124805576097828)) (node (lf 1062946280693907620) (lf 2056431) (lf 981879285088993324) (lf 7010501415318493364236))) (node (node (node (lf 1384583) (lf 990882084149461028) (lf 1384583) (lf 1384583)) (lf 1564859) (lf 3326221) (lf 14227996756)) (node (lf 12147957909) (lf 6107619411) (lf 3441009) (lf 1022399588717477908)) (node (lf 99517413531813) (lf 68725987057749) (lf 1089662) (lf 124806381404208)) (node (lf 8781505959233624260750) (lf 7449927759) (lf 11677958190) (lf 999883789201260558))) (node (node (node (lf 7453250302387237781643) (lf 122058541875260) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97926681115941660810297348) (lf 3522861) (lf 15436054630)) (node (lf 5973155865) (lf 102762974726246480931749908) (lf 3359103) (lf 1022413882503069718)) (node (lf 3825541159) (lf 843875) (lf 119855827910746) (lf 124807723647036)) (node (lf 12148170899) (lf 2007219) (lf 12080234548) (lf 5903633724897170210836)))) (node (node (node (node (lf 1597575) (lf 122055857504278) (lf 1597575) (lf 1597575)) (lf 11946737814) (lf 1908953) (lf 1035926878798266420)) (node (lf 5436088337) (lf 7047028805) (lf 3457359) (lf 1022401787203895308)) (node (lf 14832378005) (lf 999917328870719638) (lf 95666572099630) (lf 124805307662368)) (node (lf 12550791339) (lf 909421) (lf 119858310889516) (lf 1022435876628267088))) (node (node (node (lf 1171591) (lf 999907979665391648) (lf 1171591) (lf 1171591)) (lf 1126002723126591642) (lf 3293443) (lf 102262903668794)) (node (lf 10403111059) (lf 12322920481182758518798) (lf 3375457) (lf 1022401787338113038)) (node (lf 4228046863) (lf 104576584816600607743361050) (lf 1105998) (lf 1022438072698765348)) (node (lf 1062946280693858444) (lf 1859755) (lf 1035922480751755308) (lf 855760899175579660))) (node (node (node (lf 1253521) (lf 990882084149493796) (lf 1253521) (lf 1253521)) (lf 12819243169) (lf 3293461) (lf 14362116182)) (node (lf 1237015) (lf 14295916691) (lf 3424627) (lf 124804502323220)) (node (lf 810742502000967812) (lf 14967062742) (lf 126452763508814) (lf 1022435874480783408)) (node (lf 91882494582086001678942224) (lf 62129454063665) (lf 954858784957300782) (lf 7674584203072756809742))) (node (node (node (lf 11610988683) (lf 122060555386940) (lf 11610988683) (lf 11610988683)) (lf 116561454579844) (lf 3227961) (lf 1032316)) (node (lf 1269787) (lf 9003002018649834406084) (lf 3473791) (lf 1022425977131155478)) (node (lf 7046766629) (lf 59930430971973) (lf 8926396516) (lf 15235530812)) (node (lf 12550824099) (lf 1728691) (lf 12080382004) (lf 7674584206371291693076))))) (node (node (node (node (node (lf 155655) (lf 855765297222090772) (lf 155655) (lf 155655)) (lf 31339638464533) (lf 7852564565) (lf 954862083492184116)) (node (node (lf 95667176464518) (lf 999920076306743358) (lf 95667176464518) (lf 95667176464518)) (lf 963880284776317062) (lf 3506491) (lf 117655261184086)) (node (lf 14698111115) (lf 9003002018649834291348) (lf 810742494416699399) (lf 1022405086678351898)) (node (lf 11879653543) (lf 57731273252903) (lf 98967589650476) (lf 1022438074443595838))) (node (node (node (lf 303109) (lf 999920073622388758) (lf 303109) (lf 303109)) (lf 1405154423310975000) (lf 1007675) (lf 117660227125306)) (node (lf 11879456909) (lf 14564270279) (lf 3490135) (lf 124803965452300)) (node (lf 120957017735308) (lf 12691792317210304249880) (lf 954862082686615559) (lf 1022435873407041568)) (node (lf 33538393350181) (lf 909355) (lf 11543756844) (lf 124809469689944))) (node (node (node (lf 335889) (lf 999920074293477408) (lf 335889) (lf 335889)) (lf 68723570810925) (lf 3227913) (lf 1015886)) (node (lf 1220629) (lf 14027391120) (lf 3391845) (lf 1022424877082640398)) (node (lf 2617548835) (lf 9224371956933029609626) (lf 1106016) (lf 1022424878693253158)) (node (lf 105015240155303) (lf 7315693613) (lf 810743598760230958) (lf 5903624714399380570126))) (node (node (node (lf 7379454317793767374980) (lf 1044931877552980016) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 4765294659) (lf 3178789) (lf 14630764634)) (node (lf 2214797335) (lf 14698569875) (lf 3375485) (lf 1022438071625023508)) (node (lf 127005338427555) (lf 53332555735073) (lf 116557158940756) (lf 124807857881144)) (node (lf 11879686289) (lf 958515) (lf 95665833902126) (lf 999906878945787918)))) (node (node (node (node (lf 286731) (lf 999907978860085268) (lf 286731) (lf 286731)) (lf 134152566751380) (lf 2007221) (lf 98962758172724)) (node (node (lf 2214731791) (lf 999917877820325958) (lf 2214731791) (lf 2214731791)) (lf 1646665) (lf 3547567) (lf 8456732768)) (node (lf 10805797013) (lf 12618104419557713788950) (lf 954857687928700972) (lf 1022435873004388378)) (node (lf 15637815465) (lf 1071984270166999206) (lf 810742499248603180) (lf 1022435875822960708))) (node (node (node (lf 1351813) (lf 999903581216161818) (lf 1351813) (lf 1351813)) (lf 94905178124558541550665754) (lf 14020088513050675347516) (lf 12483166266)) (node (lf 1204243) (lf 14564335817) (lf 3293529) (lf 1022425976460066828)) (node (lf 4228128795) (lf 14564368585) (lf 98962489376775) (lf 1022408385884373028)) (node (lf 90673421238059478307651620) (lf 1941731) (lf 954857687324721196) (lf 5903597691702104670220))) (node (node (node (lf 79791760605869320014184452) (lf 8560081973902582349860) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 69823216705583) (lf 3195149) (lf 14227865684)) (node (lf 10182981059645284720644) (lf 1728595) (lf 3309929) (lf 1022438071222370318)) (node (lf 55528894341157) (lf 53332555817045) (lf 1106032) (lf 1022438072832983078)) (node (lf 7010555477762724118670) (lf 7584211023) (lf 116559910174766) (lf 7674521152677973508110))) (node (node (node (lf 9597722763) (lf 104457765879864) (lf 9597722763) (lf 9597722763)) (lf 1613893) (lf 3162407) (lf 1015908)) (node (lf 5972893717) (lf 48933972254741) (lf 3473789) (lf 1022405086409916438)) (node (lf 1384489) (lf 1585320401323032608) (lf 117656804655190) (lf 15235530808)) (node (lf 1482931) (lf 111830139851395718072385586) (lf 7822257255745224917044) (lf 999917874062229518)))) (node (node (node (node (lf 1138823) (lf 999883789738131478) (lf 1138823) (lf 1138823)) (lf 12819259543) (lf 7986798679) (lf 1035926877187637300)) (node (node (lf 3288473613) (lf 999920078051573848) (lf 3288473613) (lf 3288473613)) (lf 7047028807) (lf 3293509) (lf 1022395190134030348)) (node (lf 14832328853) (lf 122609976533143) (lf 837765197262700590) (lf 1022408385615937568)) (node (lf 11745468587) (lf 62129454243941) (lf 837764096207568940) (lf 1022431477910601798))) (node (node (node (lf 188423) (lf 7305793446681575456800) (lf 188423) (lf 188423)) (lf 1126004372998078634) (lf 14093884496544902529086) (lf 963872581281824826)) (node (lf 10403094675) (lf 14698504331) (lf 3490139) (lf 124809469067276)) (node (lf 1812127759) (lf 12765696388745191374922) (lf 12483338298) (lf 1022424878559035428)) (node (lf 8707655931444491223180) (lf 1958091) (lf 981879285223211052) (lf 999889286625263628))) (node (node (node (lf 1646727) (lf 1044925280483213348) (lf 1646727) (lf 1646727)) (lf 12819325103) (lf 3178773) (lf 14228095060)) (node (lf 14295441557) (lf 14430150867) (lf 3457393) (lf 1022405086275698708)) (node (lf 6641602578041397330052) (lf 14832853205) (lf 1106046) (lf 1022424879364341808)) (node (lf 1450033) (lf 8523735119) (lf 11677974574) (lf 720654009463209998))) (node (node (node (lf 9887652990688889487364) (lf 122058944577596) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 117111478853827) (lf 3457327) (lf 15436071014)) (node (lf 10268893333) (lf 121510599237829) (lf 3383707) (lf 124804636540950)) (node (lf 7046766631) (lf 1892579) (lf 119855828140122) (lf 124808529051708)) (node (lf 1532083) (lf 2056419) (lf 116560312827956) (lf 5903651739295679725588)))) (node (node (node (node (lf 1204363) (lf 8117459187627968741398) (lf 1204363) (lf 1204363)) (lf 12752044182) (lf 16376463576) (lf 98964503134260)) (node (lf 5436219409) (lf 5973352521) (lf 3375445) (lf 1022405085738827788)) (node (lf 14832377997) (lf 1777753) (lf 837768495663366196) (lf 1022421579755667488)) (node (lf 11745452171) (lf 893003) (lf 11543511084) (lf 1022438075651555408))) (node (node (node (lf 1237127) (lf 8560181050895361425440) (lf 1237127) (lf 1237127)) (lf 9224227823600260169882) (lf 3416479) (lf 102263038115898)) (node (lf 12013723795) (lf 1712209) (lf 3408225) (lf 1022405085873045518)) (node (lf 1318945) (lf 12765696388194831515674) (lf 14228185172) (lf 124809469263908)) (node (lf 1433647) (lf 1663147) (lf 94566456623148) (lf 122055186415628))) (node (node (node (lf 1384593) (lf 122056797028388) (lf 1384593) (lf 1384593)) (lf 1564849) (lf 3326229) (lf 14362312790)) (node (lf 10256777027746147745798) (lf 14698602707) (lf 3252619) (lf 124804502355988)) (node (lf 1368103) (lf 1827034) (lf 9060712526) (lf 1022438073504071728)) (node (lf 11216124826914795094032) (lf 13577312605488510992464) (lf 954858786836348974) (lf 7674593210272011567118))) (node (node (node (lf 774698310208405636) (lf 8117459209618201296958) (lf 774698310208405636) (lf 774698310208405636)) (lf 1630279) (lf 3277113) (lf 8322285646)) (node (lf 6107389979) (lf 8117540287063797563540) (lf 3506559) (lf 1022431474689376278)) (node (lf 3825606697) (lf 57731139018789) (lf 8926511204) (lf 127558583386172)) (node (lf 12550824083) (lf 1126034062429536434) (lf 126455917625396) (lf 8117306064141126238228))))) (node (node (node (node (node (lf 286727) (lf 936830091722719252) (lf 286727) (lf 286727)) (lf 33538661720085) (lf 7852564533) (lf 954862083760619572)) (node (node (lf 95667109314694) (lf 999907982081310788) (lf 95667109314694) (lf 95667109314694)) (lf 1035937878814244998) (lf 3522875) (lf 119855089713242)) (node (lf 14698373275) (lf 1761367) (lf 837764097616855084) (lf 124804905009178)) (node (lf 15637749927) (lf 108203214782563847118798886) (lf 7822230229749414133804) (lf 1044959920871243838))) (node (node (node (lf 565253) (lf 720660606532976666) (lf 565253) (lf 565253)) (lf 1531963) (lf 2056411) (lf 119859250413626)) (node (lf 14026940557) (lf 15638012103) (lf 3211609) (lf 124803965485068)) (node (lf 120957017686156) (lf 14564384981) (lf 963869285229969460) (lf 1022438072430329888)) (node (lf 26941055082509) (lf 811083) (lf 94564443078700) (lf 124809469722716))) (node (node (node (lf 598033) (lf 792723698129174564) (lf 598033) (lf 598033)) (lf 1423205656064065580) (lf 3260681) (lf 1032270)) (node (lf 10182836929063844724740) (lf 1712272) (lf 3424613) (lf 1022425976594284558)) (node (lf 11208532131) (lf 9224362949183415074970) (lf 1089636) (lf 1022425978204897318)) (node (lf 97318524477583) (lf 8389500973) (lf 810743598894448686) (lf 7674512145478718750734))) (node (node (node (lf 1138699) (lf 855780690384879664) (lf 1138699) (lf 1138699)) (lf 13356277955) (lf 3195173) (lf 917600)) (node (lf 3825410071) (lf 1744981) (lf 3391869) (lf 124809469132820)) (node (lf 15503515811) (lf 53332287299617) (lf 116557159039060) (lf 124808529051704)) (node (lf 797232803100295312) (lf 974931) (lf 1035923580263383086) (lf 7674737325460087685134)))) (node (node (node (node (lf 548875) (lf 999913476418306068) (lf 548875) (lf 548875)) (lf 1098977826827436180) (lf 16443416757) (lf 1035926877187604532)) (node (node (lf 3288473615) (lf 999920076843614278) (lf 3288473615) (lf 3288473615)) (lf 4899528773) (lf 3195205) (lf 126452159529060)) (node (lf 10805797005) (lf 122610110881991) (lf 963864887183458348) (lf 1022438072027676698)) (node (lf 3154485291) (lf 1044962122311188646) (lf 810742499382820908) (lf 1022438074846249028))) (node (node (node (lf 1613957) (lf 999920073890824218) (lf 1613957) (lf 1613957)) (lf 94905178124558541550600218) (lf 14020088513050138345532) (lf 12483264570)) (node (lf 1543675923) (lf 15638077641) (lf 3359067) (lf 1022431474018287628)) (node (lf 2214780943) (lf 14564368537) (lf 98964972798004) (lf 1022413883442593828)) (node (lf 97318390243469) (lf 1941707) (lf 981879283209945132) (lf 7674485122781442850828))) (node (node (node (lf 1187975) (lf 855774093315080228) (lf 1187975) (lf 1187975)) (lf 8523341883) (lf 3244301) (lf 14227898452)) (node (lf 12147925139) (lf 5839167571) (lf 3285391) (lf 124809469083662)) (node (lf 88253503491431971867082756) (lf 68725987057755) (lf 1089660) (lf 1044959919260631078)) (node (lf 8781505959783715651750) (lf 7584210991) (lf 117659421818926) (lf 999881590177972238))) (node (node (node (lf 10403029131) (lf 114354578489400) (lf 10403029131) (lf 10403029131)) (lf 11953868501719538221060) (lf 3211559) (lf 1032292)) (node (lf 3825475609) (lf 51132995510293) (lf 3506557) (lf 1022407285433204758)) (node (lf 2751782949) (lf 1585320401054597152) (lf 117656670470230) (lf 127558583386168)) (node (lf 12550840499) (lf 2007267) (lf 837768493180338228) (lf 999920073085517838)))) (node (node (node (node (lf 1204359) (lf 720658407509721110) (lf 1204359) (lf 1204359)) (lf 12752142502) (lf 2007273) (lf 98964503035956)) (node (lf 5435957261) (lf 5436416069) (lf 3342661) (lf 1022398488668962828)) (node (lf 14832328845) (lf 999917878962176198) (lf 11678031918) (lf 1022413883174158368)) (node (lf 12550774955) (lf 13282160193960214593576) (lf 116559775957036) (lf 1022438074980466758))) (node (node (node (lf 319495) (lf 8560172043696106668064) (lf 319495) (lf 319495)) (lf 1126004372998078618) (lf 1720444884832141374) (lf 981886979791339578)) (node (lf 12013707411) (lf 44535523106831) (lf 3539291) (lf 1044959917515800588)) (node (lf 4228079639) (lf 12765696388745191374874) (lf 954865384510095418) (lf 1022431475628900388)) (node (lf 1062946280693907596) (lf 1958059) (lf 94566322274348) (lf 7010555458514021908492))) (node (node (node (lf 1187973) (lf 855774093315112996) (lf 1187973) (lf 1187973)) (lf 1564847) (lf 3195157) (lf 14228111444)) (node (lf 14295670933) (lf 14698586323) (lf 3482023) (lf 1022407285298987028)) (node (lf 774711505958748292) (lf 14832845012) (lf 119855827861582) (lf 1022425978875985968)) (node (lf 62125695688749) (lf 8523735087) (lf 95665028448302) (lf 7674566188674247294990))) (node (node (node (lf 1206973497100812292) (lf 122059749982268) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 109964384813188) (lf 3244337) (lf 1015920)) (node (lf 14563877015) (lf 121510599237781) (lf 3408255) (lf 124804636573718)) (node (lf 3288670245) (lf 1859779) (lf 126452897726560) (lf 124809065988156)) (node (lf 1466531) (lf 1859795) (lf 117659824472116) (lf 8117288049742616723476)))) (node (node (node (node (lf 7158066364012550996100) (lf 999907978994302998) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 104465551376534) (lf 1024123) (lf 98964503232564)) (node (lf 9731956877) (lf 7047094345) (lf 3424597) (lf 1022407284762116108)) (node (lf 14832279693) (lf 53332287348821) (lf 12080685108) (lf 1022424878290599968)) (node (lf 12550758563) (lf 892971) (lf 11543543852) (lf 124809469624400))) (node (node (node (lf 1368199) (lf 8117504229121800667168) (lf 1368199) (lf 1368199)) (lf 33539064504365) (lf 3514795) (lf 14227767374)) (node (lf 14161207443) (lf 62128917192783) (lf 3490145) (lf 1022407284896333838)) (node (lf 6509830169) (lf 122610379350171) (lf 14630821978) (lf 1044959919126413348)) (node (lf 26941189316623) (lf 7584194661) (lf 94566456721452) (lf 999920072951300108))) (node (node (node (lf 1646737) (lf 792724797640802342) (lf 1646737) (lf 1646737)) (lf 1564833) (lf 3162391) (lf 14362329174)) (node (lf 14429659287) (lf 14430134467) (lf 3449251) (lf 1022424877485293588)) (node (lf 10846892702916925472774) (lf 1827030) (lf 116557158842452) (lf 1044959919931719728)) (node (lf 11216124826914660876304) (lf 13577312605488510992432) (lf 981880382721572910) (lf 8117423154432903200782))) (node (node (node (lf 5301985295) (lf 999907981678657598) (lf 5301985295) (lf 5301985295)) (lf 56630687948871) (lf 3309881) (lf 116556554829908)) (node (lf 12550627475) (lf 9003002018649834406036) (lf 3539327) (lf 1022435872735952918)) (node (lf 7046832169) (lf 107598678076773038304280644) (lf 126452763705446) (lf 1022424880303865918)) (node (lf 1482805) (lf 8389566565) (lf 12080513076) (lf 855765297222058004))))) (node (node (node (node (node (lf 548871) (lf 990873288056471572) (lf 548871) (lf 548871)) (lf 99517749035156) (lf 7852433461) (lf 963869282746941492)) (node (node (lf 1187857) (lf 999913479639531588) (lf 1187857) (lf 1187857)) (lf 8486466154191170060422) (lf 3244349) (lf 119854284439642)) (node (lf 120409073868947) (lf 48934106488855) (lf 837764092583575559) (lf 1022424877887946778)) (node (lf 11879653541) (lf 108203214782563297027211302) (lf 810742497369554988) (lf 1022425980218163268))) (node (node (node (lf 1155205) (lf 999887088541499418) (lf 1155205) (lf 1155205)) (lf 34638710399003) (lf 2056379) (lf 12483035194)) (node (lf 14027071633) (lf 14564270277) (lf 3227993) (lf 1022421578413490188)) (node (lf 2214813719) (lf 14564384969) (lf 981883683739484212) (lf 124809469231136)) (node (lf 33538393350157) (lf 614443) (lf 8043735273822407524396) (lf 1044959922884509788))) (node (node (node (lf 598041) (lf 7010555471708161441828) (lf 598041) (lf 598041)) (lf 1564735) (lf 3293449) (lf 117661971955796)) (node (lf 10182981044251920580612) (lf 14027391120) (lf 3457381) (lf 1022431474152505358)) (node (lf 1351717) (lf 9224371956382669815962) (lf 1106020) (lf 1022431475763118118)) (node (lf 105015240155279) (lf 7584211047) (lf 102266258800686) (lf 999880490666328078))) (node (node (node (lf 1006739467) (lf 122057602334768) (lf 1006739467) (lf 1006739467)) (lf 13624729795) (lf 3260709) (lf 1015904)) (node (lf 2214797333) (lf 51133264076869) (lf 3416479) (lf 1044959918052671508)) (node (lf 15503581351) (lf 1585320401323098192) (lf 116557293256788) (lf 124809065988152)) (node (lf 1466419) (lf 974899) (lf 95665968349230) (lf 8117504219226196017166)))) (node (node (node (node (lf 286739) (lf 999920073488171028) (lf 286739) (lf 286739)) (lf 1098977826827436180) (lf 8523800679) (lf 98963563479092)) (node (node (lf 5435957263) (lf 999917878491414608) (lf 5435957263) (lf 5435957263)) (lf 5436416071) (lf 3227973) (lf 8456732772)) (node (lf 14832378011) (lf 122610110881943) (lf 981879282806915079) (lf 1044959918455324698)) (node (lf 3959791659) (lf 1071983720075411622) (lf 102266124582956) (lf 124809469526084))) (node (node (node (lf 1105927) (lf 990879885126205472) (lf 1105927) (lf 1105927)) (lf 94905178115550791936065562) (lf 114852565098911132447113276) (lf 12483280954)) (node (lf 1812111379) (lf 6107553867) (lf 3391835) (lf 1022435872064864268)) (node (lf 4228128791) (lf 977398781112287384) (lf 98964972896308) (lf 124805576065060)) (node (lf 792728653582860428) (lf 1941675) (lf 981879284283686956) (lf 7674566187574735667212))) (node (node (node (lf 1253511) (lf 936838887815708708) (lf 1253511) (lf 1253511)) (lf 8523341871) (lf 3293453) (lf 126458065109076)) (node (lf 14295408787) (lf 6107603027) (lf 3408241) (lf 1044959917650018318)) (node (lf 99517413499043) (lf 68725718605909) (lf 1106044) (lf 124806381371440)) (node (lf 8781505959783715618958) (lf 8523735143) (lf 11677728814) (lf 693632411698937870))) (node (node (node (lf 10403045515) (lf 120952453562424) (lf 10403045515) (lf 10403045515)) (lf 11953940559313576148996) (lf 3309863) (lf 15435956326)) (node (lf 5972959257) (lf 102762974726248130400632852) (lf 3539325) (lf 1022408384944848918)) (node (lf 3288670247) (lf 827491) (lf 1035945570965700694) (lf 124807320944700)) (node (lf 12148170915) (lf 2007251) (lf 837768494254080052) (lf 5682272796012252938260)))) (node (node (node (node (lf 1335431) (lf 999887088273063958) (lf 1335431) (lf 1335431)) (lf 12752142486) (lf 2007257) (lf 1035926878664048692)) (node (lf 3288604689) (lf 5973286981) (lf 3227975) (lf 1022399588180606988)) (node (lf 10805747853) (lf 972895731106496662) (lf 11678048302) (lf 124805307629600)) (node (lf 11745452195) (lf 128108541313192) (lf 117659287601196) (lf 124809469542470))) (node (node (node (lf 581639) (lf 8117459193125526880288) (lf 581639) (lf 581639)) (lf 1126004372998013082) (lf 1720444884832075838) (lf 981886980865081402)) (node (lf 14161191059) (lf 12322920481182758551566) (lf 3318163) (lf 1022399588314824718)) (node (lf 4228079631) (lf 12765696388745191309338) (lf 1089614) (lf 1022435873675477028)) (node (lf 1062944631225090188) (lf 1859787) (lf 94566456524844) (lf 999895883695128588))) (node (node (node (lf 1646725) (lf 936838887815741476) (lf 1646725) (lf 1646725)) (lf 12819325103) (lf 3277077) (lf 14362083414)) (node (lf 7822230218758660702340) (lf 14295916739) (lf 3391859) (lf 1022413882368851988)) (node (lf 810740302977712260) (lf 14967062742) (lf 9060483150) (lf 1022431476434206768)) (node (lf 11215841098488869093392) (lf 16040911023) (lf 8043735274921919152174) (lf 999887087736193038))) (node (node (node (lf 1206988890464952324) (lf 122060286918716) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 954873085387358340) (lf 3309873) (lf 1032304)) (node (lf 14563877013) (lf 119311307415701) (lf 3441023) (lf 1022424877619511318)) (node (lf 3825541157) (lf 1859747) (lf 126452763508836) (lf 124809334456380)) (node (lf 1466515) (lf 1859763) (lf 119858847760436) (lf 7010501419716539875348)))) (node (node (node (node (lf 106501) (lf 8117504223624242528278) (lf 106501) (lf 106501)) (lf 1405154423310975000) (lf 1040507) (lf 12482887738)) (node (lf 11879456911) (lf 13490512069) (lf 3424599) (lf 1022408384273760268)) (node (lf 87971266199692) (lf 12691760790363645214744) (lf 12080701492) (lf 1022425977802244128)) (node (lf 12550758539) (lf 909411) (lf 11543642156) (lf 1044959922079203408))) (node (node (node (lf 1630343) (lf 999913477223612448) (lf 1630343) (lf 1630343)) (lf 68723570860085) (lf 3383707) (lf 786510)) (node (lf 12013756563) (lf 1712328) (lf 3514795) (lf 1022408384407977998)) (node (lf 1297089471455625232) (lf 9224371956933029675210) (lf 14630838362) (lf 1022413883576811558)) (node (lf 91277957943850287122169870) (lf 8389533805) (lf 8043591159733843034158) (lf 5534689832924518449166))) (node (node (node (lf 1384601) (lf 8560081975002093977638) (lf 1384601) (lf 1384601)) (lf 1450145) (lf 3211553) (lf 14630518874)) (node (lf 14429642899) (lf 14430134419) (lf 3187075) (lf 1022431474555158548)) (node (lf 88859811084653856798556166) (lf 53332555800657) (lf 116557293060180) (lf 15234203704)) (node (lf 11879702701) (lf 974965) (lf 981880383795314734) (lf 999903580410855438))) (node (node (node (lf 783705509597364358) (lf 8117504245614475083838) (lf 783705509597364358) (lf 783705509597364358)) (lf 98530627489893313900199942) (lf 3359035) (lf 116556689047636)) (node (lf 14698111123) (lf 9002984002601856041108) (lf 8926511111) (lf 1022438071759241238)) (node (lf 7046897705) (lf 107598678076773038304280612) (lf 8926511228) (lf 1022431477373730878)) (node (lf 33538930286629) (lf 8389566549) (lf 12080611380) (lf 936830091722686484))))))
set_option maxRecDepth 524288 in
private def p13772 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1bc03f41db888211bc0ed480d919e10ba279c19911490c0e46e843b0605139e205820a89c301bc04044df85aa0cfa26ec1e90461136e467842889ab028404144d383160e5a266c2cf03c70abc19941e183c6078403144cb888211bc0ee44c5832208c2261c01f09e51076124889e8607107418144bf884622d21c2c371070912de212880c8933108c24c41c3807a070a256c1f309590df61b7837c818b0084062414d80460532137c02504dd09b6012826c84e300941384073803e01ca03ac01f00e901de00f807681b700cc06d40c9804203220afc03502bd058601a816082bb00d40ae40cb8042032a063c021018d09fe01b827e886b107c21a449789ce130a248c4cd0921119e2668466891f136c247448b89b6125a238c48b08e1128e25f84a2893b1354269449589ba1272246c4dd09891226244849488ef12dc265446f896e11da235c4b708dd11a625b846888931384246444789be11aa025c44900951106223804a88731104025401188720042470c41f11cd08a621182288463108c118422b884608aa117c423045d10a620e8428885f1074217442d883a10b219dc42106750cce2108332866b108419a433988420ce21bfc36f06fd0e061b78380913300e444c48cb8052232a46dc3d311a920ee0c0883a82d300f40b44287807e0a1a144c03f05110a1601f8284850700fc1414155805605521a1c42506850d0621283408477109c11d4347884a0d1a19fc425067d0d16212834484d30dd41344085807202121c7c373071d038601d80e0810700e4041407f807201fa040c039010101ee013807a81af00a406b438d86e60e321c5c37307150e261b9838882a700ac0a941578056055a0acc02b02b109d6016827484f300b413c4277805a09da11ac427046922c620e88b0901700ac40548cd884a236a440c03d11c10b7e1dc819f033a0fec16ec2dd05be0072038c3b900e121f60758025120d01c61db807111ad0f3e092812100da01ea1c2c3cf070906ae1e1814b035506ce1bb83b902ae06ca406c40905aa0fea405c051002e055a3e3c80d0f8e0ad440547df8fbe220415a887c887f107421f4433883a10ca454c3fd078210ae20e842a913b0abc44e479784fa1e5a24cc191115110ce21588cd086511fe26a8498887f10fc23f490785d6241a485c0290056081a484c16d0e99240e481804a89e7012c4818076895b094410a4367895a13cc25c8366898f1354263444389b6110c02548f9809623e40a644d7898a137427441c3838605a222ec4df08b90fae27384d707d522de1a688b6888b11140254907920a031c252845589c211522c8c23f0b21241614b8322920723ec220490188c204fa47fc34d069e192a225c6610cce0d2c32940b7816e112a47ec40509b3137426c83ea894f136c25348fb89c2112a280c241047e140247cc4650881111622280c7099a115a181c89d07fe0e6c21442fb85f60fbc181449f89ba127a278c0a900c51216245848489931354264443389e211fc20f843307ce08a247bc8bd09c523d61ee81d303990cde21180fb066d23ce082823691e30414450438786e20e1a477c40f079e10c246dc3b707ea0d1246cc4af11b122ae21381991155226604f8080912f0aa40314239884e225c11c889903f207ec46d48c7918e012a44bc427077606740cf889688f3136c23c44ab895611f625b847c86170b4418548eb879223aa272c3c9086110ee21d84e4887f10fc271842a846f109c0cc8253046d23ae21084af11d62362476c3f107f20bf2475c4ad086210fc1ef84e3085123a627984ac91b3108419b83350742236221bc41f086d239e1e9843691cb094421381f3046912f603e87de895f107427884f5087e10ec27184af11c910f621e84bc9193012c464822291cb0cdc19a839b07c210a2471c427046d0b5e16b82d9003923861b9837702d112ce21e84b291bf109c11c48b7883e0b1421484e3087e12b427888b6858b0abc1e9841f07be0f8421882c50665237627384ae91b70acc158801c858b0b1425748d987ca10c246bc37506ee007246ac411086122ae12988aa91a70f7427284e7099d234620f843289432334278423383e608ca1c3c27d070d0ec626484d5094108ce1da83b104a208ca184c2cd061110c620f8430919f12b4466c4f309c511ce26a8472919702c406b48c988f6231e2668444842300ac0c0814502ad081e10383f1042102de270845e816b02dc05a83fa918b07ac10b483b828a055241ac183030206c2419c83310760a3441a483385260a6441948c3807e0a9403148c1822e083a232c4e108c922fe20e847f090610fc21e84e309660cd419b83e1073610ba18ac327062922f6279847e917722cc1b342c5887613d215fc2bf00ba0b12450c427114122e606a8120916f107c1e982af08620f9419948b581f608c2459c89b097122c620083c5048610aa455c1f30465120620f88b0845b107c455843f09c608b4240843b09ea22c621a843707be0e64215422d84560f8c11648af89ea22b627384809157107c23f84f104560f9c21a48a983d208a2116c22d073a10aa453c1f3114b109c11948a3883e12b4257843f0876138c27a8429073210c2450c195046d227e07d8191066a0fa4118489d88420b3c1a78332913713cc2784899868a0fe411c4897868a0b84171801c912b0dcc1eb8167071d) (q (ReplayFast.packedGroup 6 0x1a42237c16708dd0ce616783389133073444c81d0916b235416888b509e92656263849d06fe068c1ee45b187ae07342d8838a93230f041fe837e85c723d4255834106860b8c4bdc2b3003923d617082b1067d13be27783f9067d0eb610383ad035e04441a244ef86860cfc1f782e10412053c255447187ae0eec0b3839111e906560ca88a6835722c4250892c831b090c0c681d5116206ac23884ee92eb16a447b849891a707a411e88d2844303c4110431f81d60c7a1c4c373071124f61d5897488b703a422d42df884e0b7a20ec423083920ee07489908b3f05b449e4303869e0c0a079c0f3132901561d5805489c30eac4bd41ad830e06b2228c3bf0b3d0e1620783848387060c0e140a9854e02a2137c02b1075054e0f889aa80ef061c0a940498092010c03b845104dd059601e81650039028605084e0891f00942478443000e09b24d8c09f113d02de05b813e935f028403f49ad814a01ea132c26504e926ae0f7801c9353040407e88d6934f07ac10441cf85420a120e5c1cf076a072a4d2c4fd086d268e1a1834513430b6c1ae499f83e6094448a494983e6094410b488b86ea09da3f5c3bf0b51105e3f5888f056a222a0aec14302b902ee20b80ba894b01a44cd41b98406088a0d7c1af075e06e218fc31f12921292141c2a505052676132829f04ed266e04a807484ff0a3c13f499985aa0d124cbc0bb01c1265605880e093270b541a04293806e0a4a004c8fb0011032e22c80ca814f0aac053494b81ce252a47fc2ab01ea0c3c197485b8302216a222c0210889019e0338072889723fc225865f06a2192247fc8ff0895264605782030189263e07a830f01c1263601a88c882c311ac0b0498b85a60c9420482fe931320d40e18216930f0f644b049858d5a0d9435747818f020d943bf498380de235a385c70b06ca1c224bdc3b912f5260601d803d128d078e16781e292ff1d941b287668dab1b54397875f040a1b624bec08b0d8d25ee0db8941036925e636980eb0e4525be04a807692a3096c4a8490992de1e4414a879e8e571cac484873c927b081449e46e181de039c370479d813a1e724bac3b907ee0ddc1f681b50362232c4ba4977812201a4039494186ee25024bac20b02ad25ce10286048dab25cc36d81ff0da925ce10082030e6125c63b983650ee91cae0bc81730e5525be14e82990f1123e60a188f892d725ac21c496d81220264356400988aa00224b5c45501951e8e01a80310d7d1e76035807e83b30f640ec473f8e7e1d740b7874c8e7f05f40b9873e861b0a8c18647278e4e1e741b287a292d31b841b286de90fb02bc43e4967837a1b3a4b2c79b07b21d6a4b1c37b0e391be601b80330df1258604b84ca92bf0fd41b98375050a0c5a4acc95f0e4a2564391495f92be0d941b187a092bf1e6c1b0879892bb0ddc4adc18902ad0bce38e82eb0e4506ce168833481530dd4179827680ab015402d80a5015206ca186c37306ea0c3414341d9837a07624acc35f0e41232e01488ca92af0e4c39e86e704061db24aac37300a601441cb4797842207322bac3f506e600ec01f8575063215ac3cb855692a71c5c38882030da5241e0c18168919702cc03688d68957040c07f801c84430884255831e814f029c160486781e6232a42dc14502a507e60ab821103120e2a0cec1f903390e261c483fa8f771eec42d81a510cd0d9e20882d106cd228e483843086cf0d3445141e386ce078a480c443120125460b48214929f0aa413a494d83d60fea469c18f045116c61c881d307b9125e24b84ce8b5b0ab416345ab83e20334105440d85aa0d4c20645a9880208fc21545a786a20ffc21440bd817a16a42d3834d0b5516a61a583510b6102f62d485ad069e16d205dc0bd01760fea237c3d70399116e062821f08b311f422c40c7851a098c063845b04d9111e223815d037601fa0ecc44108de0762244c26d08a3122422842c981520b2222dc48908b511de030805b058d11a61df88d285270a4c22143bb87ae059c1c543ad875a0eec0d8444f813a11da023c047008a01240a6846908b2113c004c0c5001201ca4a5c0af018d252622a80c6810301ac04e8080928f0fdc10c494591a2250e45782289283061c0ab48d391a610a248ec34d1239225e016889688ef01ac03d43e787ce08a21cac44108ee0e5249fc3c507fe10aa49ec143029906b60d68154925f109c497493b859a0bba10ec167043924e605c80e0926f0f941d08332925f07cc1fd44b5896a12cc24284fb125d22960f98251114924d60a5840506fd24ce1d382309263093c21a492f849a10dc21a83a307ce08c2496c24f1259126611f8498925b0f5421b441583d6139a1c4c415071124660f58918897f09240c884b5090a12fa495c1930369172607d822e8b83172411f85c092530b3c19a491981aa2462493c47508f2088a492c429094210d21d2c3a50665247e20083c5123d248e035801c92430f14214459f878a167a48fc243085d24762578434923703ec11883a7066d103620680d505f92466206820a833b067445241ed83da082a48bc455087124560ca88a492270f041fe8428922306740cf82d689e7094c27948a391460ccc1cd83a108521284218490f89660cd2486c2d505f1241e250842a8473041411c48e789da10a245ac8dd0665012e136848900950fae1f584f4913f) (ReplayFast.packedGroup 6 0x5a43b6815103fa0fdc0c2821504221cf40ff877a830b0884128863b044215fc0b4876d02a207f44c083f706ee0dd43bd820103fe08f4373873d0b7a0844270821900f227220b4c15103fa08841dc83f7075625740b48215095a096c31d81b1062a16f411e873082d307f44ae87411302106436a8867030a03ca0a8c3f702a205a40ea818b04b6085446889ce83ab26041fb89cd07720eac1bb83ed041216ac4fc88d700f206d20b4c2210c39054611083f706e60ddc1f6861d041608240ea815102d2077c4a8416984420ee4452863b0afe1dec4c083f707560dcc1bb875d036a24f438782270f0a09540b485e704321d34058806b11ad07561f683f70412088433b83770b7a273c0aa8215030e09543ae81d50bcd0c56347814b0b79088611082bb062a0df43b686e70ef60804300437d8cee088415d831506fa26041dc83f707560ddc1ba83dd079a25040ac8211036a086403c801d01be0d74372876b04021de21eec3730c290f3611086d486fb0dcc01585310af6255c2be431584420aec4ae86d50c010aee1fb83ed041508863368029130219dc1df83f706e613fc17280d30b6e0e444fd87410832133c0798305030a085412a825d079a088424684e912260d244c185e484430e441df83dd07b6026c15d83fd13220df40ba829504421d9c3ba87230e9207fc076898c830b27ec1b9802901a60fd41f68185072e230c44b831505f20d4c1ad45b789fe16dc30c4673804605dc4804619805226041f6841b05ea260c3d385e58cc60d3433445b78cee0dcc33944ff89fe19dc1dc83f707560dcc1bb8867042e251c3a08255038608440b4805b00be035c00d80b300fe06c441a83930b6e18640c685e4906b1c0438781330d9d13fe1f683f70412051c2d58981123219dc27f8669106a239c4c8848d09d227c432a483580520dcc20c88351306112c3d38673872619ca4c1c37706ea260a41ac3f507ee0fb40898355131e0d1a1e6c3cd078e179230ac6150726186227fc3b907ee0eac1b98377042e251c12a89cf106a05a2110c14706360f6c1ee809b02ea088438b836509fd1d061fb8217128e09543a048e787da13461c8841a899f133c21d84d1091a0fd41f683fd12260df41a488e68ec71b5c17587528e83061444044ff8e5e1d9c38b8765004603bc14d83230952231c01b803509fe1d8c3a08185118527ee1b9805d80ba016c1cb49c9816200724c1c4ab119916de1b985b691170a9c445496787ee071c0e2821492cb061c0aa494392ca1e9a499c73906f61e32483c907042923460ef888090b302e44c1474d92ce1d3241ec2010406216221fc2d3087d0fbe1f78482906f22443f682b511190c6616d83188b6304b441b82b51079120e01d803f06310eb60fa83fa80af00fc16d842507f60eb41ba88d700ae0a1221fc409125d0f5607c88ce87470f541c5414f8816053c4d3423185a2120c499823109ea0e8c468443385420a1a1c3c413070d10c62058425076e0acc2d84347884a27241a343df83d210c2117c43f045d0e3e05285ac871710cc1c583e312850e2e46883df08650a0e1df842a84cf0e3c1c58267050525d61df897493f306240aa43d1881608221c3c3d1070d27de036801c938310944e049cd88162732002c005029903ae01a80ea8b9303ec2e483e9066922761e0889c93eb220c09887ec87cf22f444d824d07cd27be1ea89ee93e7128421b49f18782169a49dc31d127527be125843687cf10dc21a83a307cd27b627a89eb879210da4eec39313b9107647488bd083927a61df85a6919f233c2d349e7877e10a4271889b09c922d615788b4923b0a8c14348e784d60be246cc2f902320bfa257c4af11b2247421b84b307be0e6447349e580de042245ac3d31169278e20884e491f30e441e14303869a244a0b6c437060613d2075c16d11f1032607580af0191135e4c884d71225273e1fb89ce9253104449449b9884a0eb2237c25508dd24d61df89b887870f0c49a498d804626324f0c0e70889277e1e582bd07b527761e383da926722b446e893293b70f241ed49b5857a19d22ccc34d0b3124ce499833a922f09ac1804483890a13f424184b305a223441d0833a8193245c064492987a623421d6c3731381079600a81e4840f081c1d648f791aa0e3a0fdc3bf0851079602780d680b301640f2419789ea23744da867a820f07ec083823482c7065c0b14431831e090449488f704510e96210843109ee0e9427a4945849a234a26cc24b07aa06444a244b189b212c419943b5876a06d24ecc3f9137e0ac41a3497b91ea25ec19f49d782060acc1a3493f820a2392494c241127d11be0c981df08dd233e467892893ab22f42e449d382420494036810893a3114421449cf87da09bc10449bf83ea26fa4e6c02b0052083a25ac0fb096a0cd21d2c4d911ba0e9244ec34f09b622724e5c0f9125103460f580d10415081e0d7811d040d27261db83fa8b63054c1fd416382c616c24e3c40b083524a61a7892886730d3c19c45b987de106a2dbc5b7072616e21f8c3f1083527160a2816888d703e409d8120802311ac00849c385660ac40a9801d029e08224e0c2db07f526fe0fb801c937b059c10a4497892e0f6a4ddc02b004e06ba4dcc3bd0cd526de051807a936b0b3c157833a9367049405183ce935703dc06b48d5807e0a0400e46918726))) (q (ReplayFast.packedGroup 6 0xdcc1ba828907ea000c13583ed008a1aac359830d05fe1a5c015869b07ee0fb40358699021e1ac422580ff0206015a035c087026a04cc3538693039e1ab4041809b038e1a82022c06b0d2e0114356809b0d421a5405680430c2a1a8c36a845a808b00ac34d806b008a1a5c34a80ad000609ac05385310d5e0c1c18f406b80d61ab404d86a10056097c34d406b80561a6c0358693011a1a8408581370d3101ae015869b04f6021c359803900520fd408c82c113060aac10f402b8122022c035896d0d2600ac34b80a103a900ae048806b012e25b412c86b501161a4c0e2869f039e1aac1c1802b0072216403f402b80060dcc015857706f61a7203fc09100d61a640358091012e022c349896d00fe04ac353407f838e1352035c0970132021c0b080a9007201ac0e287730e8e09c4142870900fe04ac3bf428586ee06b439a88cb0dbe167c0d0807a84e302640b08377012e06b439a80a9038a1d1c0a1806b0086021c223846282c3058404b82590161058604b818b0556000c0458081039e1b14131809704b21b3c1bb81ad0d7a0dec0138045010e00ec07a806303061afc1c18161092609c417288ff0d9905860a1804302c1073e1b98375039d01fe0e3807e84b30ab40a64097812e02042de4245838e1e7210fc31706ad085e057844484170dcc1cb41d982fa05ec3b64097812e024435041d5824e1a620dec037006a1d120b5c0ed0ecd02a604c897c8007000c00fc375129e007a04ec711038a1c4c0a180ab00d6027436984470e32114c30e401f8152007c1f681d5083504de09b82590d4d05361b984d2815302a4058c3ed0835007e1fa837507da09e413a82a705f9002e01d80b903b1002633080fb0c59000e00186dd0f1e06f418280b10f1605341898787006e0a440b581130232047438387710e3a1aa4077801f012200244bb844d094e110c19083650f12002c3b0416b80061b740de80b1041600a41fa83ed0f1a0be44c1844a829b06f4058820b07ea0fb437b814d02d61e3417c844a84170fd401d803f062d02c60de878f061e1bdc05881bd0f1e0c3c37b814d0f1a000c36e83b707ea042c1a283250895075e2d085990b3506f600186dd01e61bdc0a681bd119a042c05841bd86ae1e3a0a6c003029a1b720b5c0030dba00a44c1814d823202c6058871c81b700e449140b180061b74093812d0e0e011c36140558162263a023c0390b6d003e1b98375086500260d081a9034e1ccc26787528007000c3b080c302f605dc3a986150e65000e00487890ec203a400186f7015a0154062800f0136062c3a9400f815a00cc3c4876101d200841b9837508a6115c22e88c705160a3c3c38287060a036a001c0090f121d840748021007605ac0de845703ae000c3618031087211940238733040620ec06287070156003c0a681d90c761aa20ecc37706ea009c4fb404780121e240eb816b00061b0c06183f707da082c06186150ea600c43b080e900420ddc108895d02b21d0c3c881a103b1000e0de845700761d8407480030e6600ac42c8707015e011c0624003837a115c10b875300121e240eb816b00761d840748021040620ec06287070006003c42c8439004e119435481a50299085e3b080c30c2a1ccc41d870712ce26c20ebc09b01321d4c12f871c837b00243c48467037a026c04786190ea61b0c3a181c58306071444041bd80121e240b5876101d200841f688c7006e1e1c0de82a3054a106a0dec02100121e240b5876101d2231c01b857b0f0d05ae145829b051e085c3c5400980121c1c057876100aa002c22d4055808e1d82004c761008e030c1fb83ed00121aa402a8733041a1dc427081a90b05015600480c307720eac1bb8615052606d40ac40098012043438e40098012022c33640098ec2002c004804784021dc2005c37302d605fc3c882ad072d00263b080e9050a1a3c3be813f043e1134243847500aa096c06183f707da0834399876101d20fd43a981bd00121aa408a878d06021dc40d1824506a21612004c021034a01cc00485030016011c21c41bd87720eac0d8405581860ddc30a87530526056410881a100aa1d0c0eb81bb037a227c361429381860aea10fc21f0ec10a163b084610d221ccc14281fd08f10a163b080c30c2a1d4c0bd80e900420dcc1bb837512ba055c3c8806105260a1223cc76101861a4439986150ea605ec230821f88f203a410f469188c211e40dcc0e902ee06e2347c1310cdb0284361463b83521dc230ec205018918663c483770136023c04a87530d861aa40d6844f0ee21ccc0d0859e850b0a143c34217842e1e1a30ac3f707da082c4a045bd8116025c36044698b7a049c09486b6878f0f1c23445e78f021c6a2dec6eb02661aea2dbc02906ee0dd403780b3003915fe2bf87928afb15f438f457f8f3e0e0c3a3457d8e260e0c394457b86e60dd414245318d521abc175869485e70bcc3694185830a1ca227fc7630eb1070e1dc83f70385133e1bb8964891b1c540d1871887bb179434543cd8e02049c38743c38dd21ae4096870286fb0f0c24684e911610c56388871703fe1c62188c74f0e5e069435142f782ee05ec396422184d60bfa10bc37306ea0c44143420986a219520eac2f71115070e4d488de83170fdc1b98377042e070c4a3418592c61c420b4c9710e3105461b9867704420544348868e82a3) (q (ReplayFast.packedGroup 6 0x2712144c92f0416229205ac0b513550a1e1a9821e805300a442c41c38052070a142c02913050a0e014843084fb00a447b4275805226fa138c02912f5099e01489d884cb00a416f42598052270a122c02911a908e601489b2846300a41714229805213ba0b2c02902c9054e0148152843f00a411c420f805212aa105c029122107b601482dc83c300a41e74071805201c20edc02903c1073e01482d6837f00a446b401d80520072031c02900c506161fa8917000505764f98282829700a415584f081d710441184023804603aa0a4c2ad041504f61d9826682730ddc1d640d188160342098c40b03d901d620589a68097102c2d5402f85a604c2006c24f09790006247844d00ea0004006804a802f10ec45681e90b520e74114401585a60c940b040138aa6150c29c8013057a152a009c539002601f40c24013803200e4029801304ea1f82009c03f00721f9414682630a8614e43f4835d0d8e04e41e98013009e00540e784f909f611cc23f849d087a0adc1d3839b002e015c236844904da0b9417680d70f89005e2a3803f00721f94146802505b600ec3e5803d0fb61b1c017801700a2015c0ab851f062e1f6418d814902960dec1b6815d07b604f40978961037d073e4968184827300e401d8138830b083428b4139903e1f9c01f85b1007e00e401d8185056a04e440d4185807e00e401d881f027304e412e8184826300fc01d8325062d042601f803b0631004e1ad8553039e15c42ab8575055e083c0ed813111c213d446e8013007e00ec096881d056a2082009c571002a004c01c803b0f9a049c3e8833b02120b2c168856b07de24ba098c039007604c409787cc841f00fc01e803904be09743ef81cb049e14620e7c03d0076073c01c803b0aaa156c1a687ed104604b409c884304ba220a106c03d0076095410d41cf839e08340ed825d0435083601c803b06c61fa4096882083b700fc01c883f0fae0ad441c41d586be20fa0e7c03f007220da0e3c9e90942278a0afc40b0419004601a801102bd061643d87dd056a21fa0b0c40905f904de15582c8826b0ffc1a7880d0671012e0128295009500a60148550804f009c3f140db890a13f44f5402980521532056c1e909b1029e11f80ac805300a41278549014e27b2014c0290a2902b612580ac818f104445140ad83220e8a054c2410715029e456843b121600a428a851d014e22c4299899f0a11029e1258498808b12840fd40298a6e1534022802907fe14f444e8544808b23cc022890b0aa2153401485330a12147412683de814309344f5402d89f212744ed4029814e1534204802d0052262c48580a1018e15e41df80a9015a0b5418083490852100429640ad8af20efc016802913160284054890b015a10ac21684010a520d3429340c7814200b4014898b12160f0405488a9015b22ac02285010a0902a62a884eb09c6127444d88ef015202b41e489e313d61434123819308e102b62378510815302b42a840a1805a00a44c585510152028447780ad8ade236c2ac40a1921613d421d88b10a5a0f1448583fd11560282054c3c5121615441dd8391015213e427a843b116214bc29683c907fa265445440a981520df429789e30a4902a62bc89e30ad9029e48585510a421594053850b116213ac27184c7113623bc2b083bb11f21572053c5650152242c29084010aa2064c2b183c9077e10ac45184eb09c6103c24e889b0ac2029c21b40a99216148411f88ab0a69029e1238470814322c421582410a3502760a584d6812f0dbc47e4093834e2122046c3bf0859021e19b83a70b9101fe099881680d709f41844057881607ac4e0404583be26ea021c29f04c901061ec829d03b5009e44382b51109003e015800304d60fd41fb837707da003c02086eb0236045c08686ff0da20c0406086f505da009c35b808d00861bc438081ad0dda23041bd897280870104047808d0df609643784041801e00ac1db83f507720fdc1bb8041022e044408e87030e4a0d1438c88df008606b40228721011e1aec01380cf019a015c3168227048a1c6a02bc3150bee0d3c2f940458056003c0208117008604440228377035a000c135811704b206141fb81110772237c38c8373038a009c0e7857d019a18a4309823f0d19010e0078041022200ac08b83f707ea0edc08e83450e2a023435d8027019e033402183ab0e4a0ee40d88711091a02f2021c21104310106007802b000609ac1fa83ed00ae043408a86d30e4a0c0417680410e2a023404086ba808300ac38c86d3001e000c13583f706ee0fb40d680410e22083c02186ba80af003c01583f507ee0304013804507ea0fdc060800f076e046c1a2805700d604cc386406b800609ac1f683f50602112a02bc3f5076e046c1a2800304d60fb4180802708961b2a022c4690e05010e102808f0c0a1c8412c818480830ddc00781ad0056010402183f507ee009c060810d0139009e013837706ea036a007c02b0082000c13583f507da0114049807f010e015c007818b0eaa1c543788759060e236403581190dae13fc05680c680d7000c035875a80af0fd402b8316810f021c022407f808a01fc043c09500561c84049825f0ead01fe1558087058d01ae173864680af0a844af4045808a1aac015869b000609ac1db83f507da015c08c810b0d620d1422582f9061a1aca02bc0450d56) (ReplayFast.packedGroup 6 0x239402e821f06ba07540068893108603bc080804302221ef4048813f08be23ec07988230f7a210c43c8361025e220c12989b1135e21a444881a712dd010e45581250f3a0be41b1822a801b017410f800d00860354225404380ba0034079821f06ba075403d83dd058e166c333824310622064097887104a606ac2e7400d80ba0d740ea81250086003443b883110120ba44cf809900da21d204cc0ef013204fc23084a70561010e098805c801b017410f807b001a22ac0ea80bd008619f4345868108221a1407c817d032e24c2021c2430c120d3c301400d83aa017403d812506ba23b4279879d02020bec4d6821f07ba0b1c2e7824f00860944156800d0486169203dc99f00bb0d7402e883101b620a4118812080bb036c090835d045a0d7406d812301fe075411e88b900ba048405e837d04821a2c079831f00fe09343ce8255105501761a1834103a20acc2dc807b04de04f402e40ff81b604841ae80ff02c220a4418823181e6049c40c40ff86ba036c07f81211172112c116416181b604841ae8161045b03cc16e416183aa0d7406d80ff0c4e0b1c11f831f045903fe0918121132608c40a7886706cd036e06d80ff06ba058420580d505f90586225804b04e6274a06dc0ff06ba075406d844b10f2224c1b782d504e6274c40780b905d6208c4448307133a223206dc0ff01f20d740ea816110f219941ee862701b60b1a0b0c0f9045a09cc122816084e702cc4f28360845b0f7431382c703d2093411f837a81ff09cc0ea80ff06ba03e420688f504f208b4333859b0482189a139c1d501fe0d7407c823d057e21d415085f90cce166c0f4845108020c6207fc35d04e603fc12c822885ab1a04319823f0c0d09ce1ae827301f207541ae88f504f208b41c18626845b21cc116887905ce21da139c4df081a0acc16a83370222034c13943838bf208fc3334273896e07d413a83f112b609cc0ed81ae86fb18d431c834f0c610dee34280eb0d0108f61bd823d048616421bdc6110bda09042c3423d8b6a08f431c422d8cfa18c4116867e845f10040f4822e86df19f4318823f0c050d9e040807e86c702e412889d286c303cc17c421784020bac10b435f8496131217ec24505f90cf625089e885ab0b540b0402d805a27aa0eac2bf03a90cee2c982430bdd0826205894c814b082433c406d814a01b2141c3ff07fa100430241d187a20fe40e8834483ab0d740ea8282812f108c04b433980ba16b206dc1e901b50cde204890c85070cdc421417982f20a0a19bc89106ca224a0eac33703aa210219bc36106c6223a162c2c506cd0c8e18e841682a7102c16d81528407080c0d28582853b0d2c167829c825b20443e7812d10490c7e07d86848633063c1174317867a0422189c48513490c26250828e83c7107c20783eb11dd050e1a581e280231cac00180250e121e4c3a386ad0e6a15fc034826302860042180c3cd0e510ade33482bd0c890a661df88ea82a7054c4dc407f80fe0a6415b426793ae099a006c67b0d1600342f14001812a00020aec3c902b90a461a5829080ff03e403f4257869a095a064c3bf13bd00a601c80288043008406440418136010212cc40b04b1036e12680da845727d442140db81b608aa0bec3010bb2176c1a685d682df05bc0be430186020d2c1a885e0860317741a785e285ff125c1bf41cd87520ebc0e642f98fda210c096882285db201c40081ff0ff50b8e0738800846f08dc4cc42dd85ba210a16fc46907850b764168127104501b6036807a85b30cf41aa40c187ee0fd406041f180a6013c197417d83e205f4422817910c50ad64198717056a1b4a16bc0ed119106de1d583b9036d0b4e1d583b903690b261d483b4858f17fc2fb834d0bf10a8e16382a3100a080c42b42c7854608040ff87f88547213c3ff820510d909b62fc82bd0be107c60be81f084d3000c0d786a10ea21d74153872c830b0fb40c2424585b20b544e940c1818206fa0bec17d02ea05ec0b7885283e307c40b7c21102dd07c60bb817f109507be0d1859c819705dc10180ca830700f40c1806282e700c4481408b811605ca047c02112d5022e0458129024e1efa045c7f102661f0a044c08b0112025404787aa81131ebc04487d48117024404c808b0f59054e0f781f102a60914134421782f6032e07480cb044505ce3e087f3025a1fba0b8c1a5054502ee05d80e0800f039c4a5821708ae001c248826c82df05c40b9817d02de21820b9c17110ba05cc431417182e205fc0bd885e85830804102884c857703b4339426583e60992148c2cf052101fe15b807f024e1f3215bc82700fe1f5a15ac0e90889000614a8000853b0a741d240a9831e02a203fc12900fd016602f805885630a6c19142ad86b61f7a155c8bb13d5024e3dd8093034606a43db409381261eca153c1a905470dec2ce42a18c56189c15e861e8533204c09687d080c3018402f832e85070dec14c839484f721544358203100508b6126822c84af093407d84ae846f0ac4159801c83a30ac4141401f87f6007c17c419984f60e32037c3d70332095c0b38237113201bc0e8429f92321802022c04513c5025e0f48096802f08fc00b429d87420e7c25842938912266a0a2c03d028a08c2148c90f05190a3e1468435086e12cc49b404182fa0102146c4fb086e13ec4f583d30c810a2e10c83d10302)))) (q (q (ReplayFast.packedGroup 6 0xdd40088325123a0eac00283b903620074010826902e200a401a81d6805300040088325000a0edc1fa835d067d0086000832d064a0614088844f019e00c200ec09b0006009439287a70ed2250c3ca873901da00dc0bc4011857e001400084190006009413583f706ee026c4848011003a07f41e88021139e055439f805100520a14091844b008e1c943b487a305ad00a60018025089e0a143d1844b0e4a0b5c3b44021813606841698111119a112c392875b0ed2250c0ec81dd01da249a00ec0110002001443389ab03ca0a14059801b8896082a008c001083200141fb837709ce00440ac8157101606040d082d3000609ac1fb84e702de242404d802502420a14005844b01c600cc3ad8943099500461d5800507720ddc1ba81b103c20484026820f08960d6c3d24005857e000420c800304d6242404d802507ea0ee41fb83ab06ee0fb400282f5022604741aa81b5068e0c34008815904de05540fe80cd0e7e06f4028805b00aa01c407183010106231c0dd847b04461d94020874e80230fdc1f683f5068e0c34001802507a209a443389ab01c61be4180801b0156098416f8085037607240208010800b000420c800304d6242404d802507ee0dcc1bb837509ce05bc01082e513162474014815902ae202c0c081a105a606f403c801d01560ad44f080050dae1b9c4c386de8063038416f4029800609ac000841907ee139c0b789090756026c1dc86d5036200c4227811f026609a401480050df2023c0bd86e707b21b7a018c031001a04c4002808f0dbd00861fb800109ce0fd41bb837507da0d54010815902ae202c169807900c2083c060830f068d0086000835507560ee40d8804900ba0d540108317023d01761fa83f707da113c08a8347061e0b7a024c35507ea0fdc1bb837507da07c4107835d068d00d60d181a70d3900861bb837506aa083c08f400d87ee057c0dc400581ce03b436c400187e60ddc1ba80b101ca000400280b3008e00840a4800d003e25642a18111041e06fc044844b00ca1c943cd86b1016e266a010c3f700be06241e881d0801b00140898000800b02c4002800d01e20014048800105b21c9a006c0ef12b1001605883f709ce257436a85f8800303c400088cd07e6007c0588377039e2564002814d054a001c091844b035a1c943b4873900560aea002c00112b20fcc00f8543119a039404d844b0f421c943cd813f001a118418284a702790006058837306720ee41fb88df01620e441bb8005029a0a9400081690042078c01a89f907a2096c2f380490e060c5411385e880931c2c0ff82270352163a01ac00703c6000c0e7834901ca06840db8147006a1c8c39087030e3e02544b7806904c6130c22680490526122c26b831d136a09fa01ac70b0256096c2f34007806207140de4001800a0ee41fb88df01620ddc00089f907a2096c11e87190e0a04ac3b740018002001408e80b112aa13840668071038a0fdc12d8214800b073c1dc83f711be000407280b107560ddc04d800702d200840da81e313f20f4401a80050e421c5c18a8711091a1c54281805c800b073c00180250e1607fc0938069035200140398867089a0d4c221850f01f6141a010c11d0001001e04d81cf0002039405883b907560ddc08e81b513f200d42a08196800b1bec1b286fc80030d240588001071e047a000c0b107ee139c4ae800500420002002c0b107ee139c4ae86d50772237c048800504b605d42f38169000e1c0c0c982270bd5001605881d307ee139c4ae86d501220e4407281a10252001436981930e2e032c3884005839e000c012802b12d21c2c0ff80af018a115c22a8467000a05dc4bf4005800a10e2094c3730c161834301860f0c22100c1e34021839e02c41fb84e712ba1b541dc83ab013606c401a8021025214ac0b5402181221c8c369870303260082094c70b089e04a40ea417587720fdc46f823d02e90086291802083731c844a98130800f04ac385400181ca000c04d80350372078c0038721032600020dcc09b039e15040b54007806a073c00189690e1607fc00382eb0ece20ec22c81b884171c9438681270dfd04ce0db8133000507fe39b83650e6905c600186a50e6205c43bd41e3930a1a6a0eac6bb0d8e0d94364409b80561c8404d871483a302cc1f980d70226007a0cbc003004a10e448088fb0e421c0c252869a82eb000c3ba86db10fa1c120b5c19700060094463890109521c8c0c98904806b00d417b81750e5d0396072816b0e4500c601b80310d89073e0018295052e1e620cbc6e112f1064e001826b05e505ee0018025088211f4111874f0622132a099c7110e321a6c153872881e302c4077c4770291039607880ef0e2d00d617b874e806700d401986ee81c7038c38b80e50dd5038e07180ed0de504b6096817b0fa604cc40a417b8252049c3e440e981d203b417140e9905e03a43fa406386520c9c031416185821fdc0ff87fc827b0a6c190413184da17f2035c41300d504be1de82fe81ff10240e7892e81d70dc40f140db859a025a05ec1e901d50266457835e80bb069c02e407b881224bc0f9807a81230fb41fa8221000501ee105823a803f0fb41fb83f5003d01b614189d080cf064c3cb405d813605ec26140438056011c46586cb00ce1ac2006c043001a0fdc1f683f507e6007c1ac844b0f49010e142800d80ba) (q (ReplayFast.packedGroup 6 0xefc0fd84eb09c6127444d892d13d6236c47785c7048e0144009c0130c51021e0528668810b03cc20a402b861e00aa039c07305d9020e04180850f6a068c3d840858352069c423408390aa21940d287b8806f00dc1c3405386a6007c0fb81f500a502061a680fb083a138c0fd83e107c612fc19a402d857a00b2024c9e309f61044024407f849a03ec05e407b83d609544de404f87f207d405f804e806b167401a85b2801f008c00740798102072a039c83d10a2081443740718bca19e202ac8bf09c623a402a4061851e13d4456828d09660182036c421053900a6204802880d724ec02840698bfe18b405685d080cb0cf44f5404b849a093c2e3404782c209ea01ac03b006a1804032804706f20194202867909b6012c032c34f0cf1011e300804700ca126a023c4050cf20f04023838100ca1302023c2cf080a0bc410280470cf20f0421784e311d20b3c199406591d2012e2668644808f0abc322403580761804334834b0cf20f0404e80350b46267c3174045833e0404471403f928a0934189403d813227ba007c40b001d00ee32a80038ca6011401e86210006015c2f940038ca60114025803d0c42112c1a48651077e00ec2e583c9049a000c21b859509f2077c02384c70c9a00fc1fe89a1007e19441038345028e040c1bf8381072609ac327806506b9011632980450c9e103c03483fd0c9901a632989e70ca1011632586530ca201141c8864d122613ac24e80c90c79011601d83bb0b9500ee32686510ca60efc01d85f3014e18840c680688077194432983c900ba188412580030b2a193402583fd029e01ac2128023008e00c432382e1008a00ec1a489a280d7192c324844b06120c0a01ec349007a112a034c99f0b29018625a83e9049a246a02ec40b084e094402e80d1001e2312015c0f50055004e009806080cf004c143405d80260172031c01300c5000600980008067004c01940658026054a002c0130009014e00982368053004c014404f802609c2026c01304c9011e0098258807f004c114403d8026087a01dc013041d00e600981ec805f004c0ed4027877a277200cc36d116624b2009c013009a014c16140138aa6153c00c854b005e009c00989eb125a09341068512802700e427a843b03f6244c1ff801306a6157a013c027002500be01d8948804f0d640178354803314e400c8027007a154a013c02700a100f645a80398692004a00cc0390ae6019429c85670032004a01cc0390a76019429f40398a72013c01f803900a60b942a18351106e00640138569065e0c8a013c03d0076120c1fc821880330b9400c805304ee0424029804f05ca0cbc01f80390076009c08c804680cb0d4c009406188e2059c44a83d702c6066c140827d04ea037c10e405f835e0b240334027804e1f1c175841680bb102c13288a480930c741a5804880b703e4148405180a217d432d865d00ae188c4cf8597115606ac2e64057849a005e11f83e7002e138c27a848080ab0d3404340518cba196c32b80510b9a24b427a843b00aa2464323405593e21962028c41504aa03cc4624049896610f425181b306d2049c1854047822601fa021c9b7023d01061ff81fa806f0ec4035403581f60ffc0f4823f085e04d427183a713a9000600080fe8067000403d403180020822015c001017500a60008288804b000405a40238002015a010c0011381007e00084b6803b0efc4ed401b800210fa008c19109b9003e0008996801b0a040b2400b847e08ba003c34d058900161fc826680070f1405440019302000412f8007050a0eac001800107720fdc20c825d000a002c08b81b504de0852005c3f709ce084410a400580020eac1dc81b10022112c192818506ae045c0028778800f070c000800304be000408d811906920c6c1dc83f707560ddc0da84e702b21b54003800102760dcc11e815106d212ec25c843b113623bc33786130c2e0ff40fd40038002002c0e1828504be000c1d583f3003e00041dc825d08961e0c3d087770ed21d6c10b86e3022e042c35881b50e1a069c113858e80170fdc000811909ce046c1fa83ed000609ac46c80b112ba1b54270834902a217fc03684e3113623bc1b985fa800f0fdc27384e10ea21b6c39886a504061d7a002c0030f521acc153873a800326040008419000a000c012826b07ee0ddc00380f7001600341e881ad030e133c0a581a11212035414281230896011c39287a70ed21b2c021808901da05fc0b9400d80160004142800512821064001800d09c20d6c35987a90e760a9c3bc400d800a096c0058007000203dc14283f701460444006832b03060852006c8670035002e0008007000a0fdc089811d00160f44025818700e2027c03180f30315002e003800105ea219c0c58004800f00040028137000a185436a83f700021064001826b07720eac1b983771212001c0c28285024208e4092844b001606844c4873901d21d2c0078022800f000420c800304d6242400286150daa0dcc1ba800d13162474003400d80021064001826b1212001430a86d507ea0fdc1bb837507da0d541078347061a001e00383f702be000c0128131001a1d9439a802b02ee0b5a002c2bf000900461dc83ab0362000c13587770eb61e9c39c893303dd00160088005030a03540028011030a0ddc00e815910160b4c0678079037d0076000841906e6) (ReplayFast.packedGroup 5 0x17620580390722106c18d891900ba004c0f58667007617441258643006a050c3308021010a01641a482aa80b307ac205802100ea0d740a24039923200ec3358403079201d40a3812f006b0254333400d91ca25244cf805d095a216c001825103e6000421384f3033a22941198029033e219c023800d04be043404185850b0e1634032858a8003109c12388ab0002267c0f9819d11ca2294119819f129212b4006c0b900b201bc06e8039001a0e22000c073127e01744cf88e5021a097c4558247095a00a4000885b049e024c01a4073927e0d6a037c90704c1016649c805904c101860968201011500ce1288032800b013c0878004808b231412a804480ab0154046404b82b613441c2404583d60a2a021c1cd00f224aa000c001127e010c001817d11ca03e4087810b00c201cc0ca826f0959010e02282610096019c08288f1020e010c02c80d680970984001819d03e6245411a807700b203e407e800102fa035c030804b00e501862e185c5053216fa021c25f1142010a02bc24d00c1013e0278004801b003407040038cee000c01480130006246433a80570bf9000e001865080bf077c130805f022e046c03c821100e5000e33b806f0cea199412b8057049a089405184e909c6125444d83e7125a23bc337809b0006027a04dc675013611bc2e040a38cca19d41a882e50b4e244c1cc843709ee1254018809f8cea19941a883ff082a030c49d868300461a1a037c6650cea0d44009899f00ba01bc30d85bb123e138c474893f11ca272c344406f933e19d4332835107fe027c127806f0cde23bc27a843b124222ac2c0406f813e093c3328675133e01bc2c083c5127e23941ea85de813f028c271889b125a23bc470809f0cdd028e3328675133e0d441ff85a712420e640b688e5020a16ba04fc06f0ba9027620880da81370cec11f82410b11026612a81df00be04341304095857a190a026c03d0ba100ce02688a6800306740198101000102461eb81f8811305b401d40318bf200ec4f485fc801f1094068800e80070f041fe805d00ea051c20a80c300060d442d384d709d2138c1c884951136271c18d82ef05960f941678031084a13941e083fd0c6e093449240039232000a042c1eb010a086200ec3910039012e0828354802b056c0cc40138c5618bc30f80910076102431683bf123217a420080890692189c45b80130c4a090c00f80530b1e07d4027835d064a005419b841b0222034c154895b005e06ba009c62f0c5a17a420083c9077e10ac06388a302ba13ac028840f048e012c24e8012812318b404883510c4d024630f862d07fe0224317408f87fe0d444f340898796))) (q (q (ReplayFast.packedGroup 4 0x600186670002198449f80130792093405084f908e611fc24e8643006a24d4335802d004e0e4433883bb0ba2064403e82b9002a0702000c0370bfe000420480050012004402840018cce00ec00c88e50002016a00cc33108960062004c3310036004c0f4802107920024050803f007a13e42d085d10992077c2378043009619c2010c01304aa002402640118cce00dc024803b0052278c27b82d1082217fc00980970cd5001601b85ff0636001419280510822278c27b849f0022198418580d9129201fc00940118bfe0f2400f806700a6079c00980f9007a00fc2e880990b41001633380370bfe00ec00286710022014402489e309ee198449f8013013a19aa008c01108961984019801980ae004a008c31b0cce17fc21289b905b600940f382bf006a00cc09c82a30026024412685d1055600f400c834908d5001601b85ff0076103c01c8051064e0ca42ff803b080e199c1e48033002607a40368661084a008401280a109ea00fc45685a1005e004c12685ff000a00ac12e82550ba201a400880f9023e1e74030402b8436098402381810282018a002c425042600ac00282608073101c3338049059a198407581e9127e004a01bc40b123200ec01c839103d6106c18d805d00f60954338821502b6199c3218035028600dc330802100a1) (ReplayFast.packedGroup 3 0x3c0044005800219a4331807101f6001402a803b047e0a7a007c25508de000400786010132014c043805e801f003c02240098006000433480130ba609244ba80810c02198c003c9190076021c1ff89e909d2125420a8023018601aa002c3bf119d00060068013049a00040098017000a014400189eb09f213d424e843b000e00c4192840904da007420d40078046246401d844b0081001600380050076000400181c70c7d001e0008013002e001448c85f0800b000400983d3002e24a427a843b060a000c00285f9123200ec04480410cbe0d2402c8084800b10441828001000e023c01d89190bee0d4c00f835d009d)) (q (ReplayFast.packedGroup 1 0xc00280010cd200242d1800b000e1802005c18f000a0efc00086690fd6002c27184ed01f222f421e805311a6021c09582b706d500260098003000a) (ReplayFast.packedGroup 0 0x3000219e2001c00d0026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13772 : (runProg 6 (evenMask 217) (s13772,get4 s13772 0) p13772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h38 h47 h64 h78 h91 h94 h96 h102 h103 h114 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s13772 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7124 u92 92),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1300,(R u57 Z2953 57),(R (R (R Z5362 u38 38) u102 102) u127 127)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z7784 u47 47),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,Z1805,Z3591,(R (R Z5800 u112 112) u126 126)⟩,⟨(R u78 Z633 78),Z2187,Z4126,Z6226⟩,⟨(R u68 Z999 68),Z2585,(R Z5069 u120 120),Z6582⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z7280 u47 47),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R (R (R Z1419 u27 27) u32 32) u60 60),(R u57 (R u53 Z3122 53) 57),(R (R Z5522 u38 38) u102 102)⟩,⟨(R u68 Z367 68),(R u68 Z1851 68),Z3721,Z5982⟩,⟨(R (R u78 Z701 78) u94 94),(R Z2267 u60 60),Z4274,Z6326⟩,⟨Z1076,(R u53 Z2728 53),(R (R (R Z5136 u38 38) u102 102) u126 126),Z6674⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z7480 u47 47),(R u4 Z152 4),(R u4 Z152 4)⟩,Z1509,Z3352,(R (R (R (R Z5659 u38 38) u102 102) u103 103) u120 120)⟩,⟨Z436,(R (R (R Z2078 u102 102) u103 103) u112 112),Z3775,Z6054⟩,⟨(R u96 (R u78 Z798 78) 96),Z2344,(R (R (R Z4487 u38 38) u102 102) u112 112),(R Z6406 u92 92)⟩,⟨Z1155,(R u53 Z2758 53),(R Z5204 u120 120),Z6885⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7586 u92 92),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),Z3471,(R (R (R Z5685 u38 38) u102 102) u126 126)⟩,⟨(R Z541 u79 79),(R u121 Z2126 121),Z3868,Z6150⟩,⟨(R Z941 u27 27),Z2467,Z4570,(R Z6502 u92 92)⟩,⟨(R u96 Z1219 96),(R u57 Z2917 57),(R Z5290 u126 126),Z7010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7134 u47 47) u94 94),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1336 u92 92) u94 94),(R u124 (R u121 Z2975 121) 124),(R Z5390 u112 112)⟩,⟨⟨(R u4 Z335 4),(R Z7812 u47 47),(R u4 Z335 4),(R u4 Z335 4)⟩,(R Z1817 u103 103),Z3613,(R (R Z5834 u120 120) u127 127)⟩,⟨(R Z651 u79 79),(R Z2210 u47 47),(R (R Z4142 u38 38) u102 102),Z6270⟩,⟨(R u68 Z1012 68),(R Z2660 u123 123),(R Z5084 u120 120),Z6606⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z7359 u47 47) u94 94),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1469,(R Z3179 u64 64),(R (R Z5527 u38 38) u102 102)⟩,⟨(R u68 Z379 68),(R u68 Z1860 68),Z3729,Z5998⟩,⟨(R u15 Z707 15),(R u124 Z2278 124),(R Z4286 u112 112),Z6342⟩,⟨Z1093,(R u117 Z2737 117),(R Z5150 u112 112),(R Z6702 u47 47)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z7509 u47 47),(R u4 Z157 4),(R u4 Z157 4)⟩,(R u15 Z1567 15),Z3359,(R (R Z5664 u38 38) u102 102)⟩,⟨Z464,(R (R (R Z2082 u102 102) u112 112) u120 120),Z3789,Z6082⟩,⟨Z879,Z2348,(R (R (R Z4498 u38 38) u102 102) u120 120),Z6430⟩,⟨Z1172,(R u53 Z2808 53),(R Z5231 u120 120),(R Z6906 u92 92)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z7682 u47 47),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1706,Z3495,(R (R (R (R Z5692 u38 38) u102 102) u112 112) u127 127)⟩,⟨(R u4 Z560 4),Z2149,Z3876,Z6170⟩,⟨Z966,(R (R Z2477 u47 47) u64 64),Z4592,(R Z6518 u92 92)⟩,⟨(R u57 Z1242 57),(R u57 Z2928 57),(R (R Z5328 u38 38) u102 102),(R Z7024 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7177 u92 92),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1340 u92 92) u94 94),(R u57 Z3011 57),(R (R Z5401 u112 112) u126 126)⟩,⟨⟨(R u4 Z345 4),(R Z7837 u47 47),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u4 Z1827 4),Z3637,(R (R Z5868 u126 126) u127 127)⟩,⟨(R u78 Z683 78),Z2224,(R Z4174 u120 120),Z6294⟩,⟨(R u53 Z1038 53),Z2666,(R Z5108 u112 112),Z6622⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z7450 u47 47) u94 94),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1473,(R (R Z3232 u47 47) u64 64),(R Z5544 u112 112)⟩,⟨(R u65 Z415 65),(R u117 Z1914 117),Z3737,Z6014⟩,⟨(R u15 Z713 15),Z2295,(R Z4310 u127 127),(R Z6362 u94 94)⟩,⟨(R Z1124 u94 94),(R u117 Z2743 117),(R Z5170 u126 126),Z6797⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z7518 u92 92),(R u68 Z162 68),(R u68 Z162 68)⟩,(R u96 (R u91 Z1580 91) 96),Z3380,(R (R (R Z5668 u38 38) u102 102) u120 120)⟩,⟨(R u78 Z478 78),(R u57 Z2095 57),Z3828,Z6102⟩,⟨Z901,Z2360,(R (R (R Z4510 u38 38) u102 102) u127 127),(R Z6454 u94 94)⟩,⟨Z1181,(R u53 Z2818 53),(R (R (R Z5256 u38 38) u102 102) u126 126),(R Z6929 u47 47)⟩⟩,⟨⟨⟨Z225,(R (R Z7738 u47 47) u94 94),Z225,Z225⟩,Z1736,Z3534,(R (R (R Z5700 u38 38) u102 102) u126 126)⟩,⟨(R u4 Z566 4),Z2161,Z3880,Z6186⟩,⟨(R u4 Z978 4),(R u57 (R u53 Z2518 53) 57),(R Z4624 u112 112),(R Z6538 u94 94)⟩,⟨(R u121 Z1271 121),(R u121 Z2934 121),(R (R (R Z5352 u38 38) u102 102) u103 103),Z7038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7254 u47 47) u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),(R u128 (R u124 Z3095 124) 128),(R Z5411 u127 127)⟩,⟨(R u4 Z352 4),(R u4 Z1834 4),Z3684,Z5966⟩,⟨(R u78 Z691 78),(R Z2241 u123 123),(R Z4228 u112 112),(R Z6310 u94 94)⟩,⟨(R u117 Z1064 117),(R u53 Z2721 53),(R (R Z5130 u38 38) u102 102),Z6654⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z7471 u47 47),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R Z1498 u94 94),Z3325,(R (R Z5570 u112 112) u126 126)⟩,⟨(R u65 Z424 65),(R Z2002 u47 47),Z3758,Z6038⟩,⟨(R u15 Z722 15),Z2320,(R (R (R Z4472 u38 38) u102 102) u103 103),Z6386⟩,⟨(R Z1128 u94 94),(R u117 Z2748 117),(R Z5186 u127 127),(R Z6839 u94 94)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z7527 u94 94),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u96 Z1640 96),Z3418,(R (R (R Z5674 u38 38) u102 102) u114 114)⟩,⟨Z493,(R u121 Z2119 121),Z3837,(R Z6126 u92 92)⟩,⟨(R Z915 u114 114),(R (R (R Z2450 u79 79) u112 112) u127 127),(R Z4534 u103 103),Z6474⟩,⟨Z1205,Z2878,(R Z5270 u112 112),Z6953⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z7763 u47 47) u94 94),(R u78 Z262 78),(R u78 Z262 78)⟩,(R (R Z1763 u102 102) u114 114),Z3583,(R (R (R (R Z5707 u38 38) u102 102) u126 126) u127 127)⟩,⟨Z599,Z2183,Z3884,Z6206⟩,⟨(R u4 Z986 4),Z2572,(R (R Z4678 u114 114) u120 120),(R (R Z6558 u47 47) u94 94)⟩,⟨(R u121 Z1279 121),(R u121 Z2944 121),(R (R (R Z5356 u38 38) u102 102) u112 112),Z7089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7128 u94 94),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1302,(R u57 Z2954 57),(R Z5375 u112 112)⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z7791 u47 47),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,(R Z1813 u103 103),Z3595,(R (R Z5803 u114 114) u120 120)⟩,⟨(R u78 Z634 78),Z2188,Z4127,Z6234⟩,⟨(R u68 Z1002 68),Z2623,(R (R Z5076 u38 38) u102 102),Z6586⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z7287 u47 47),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R (R Z1420 u32 32) u60 60),(R u57 (R u53 Z3123 53) 57),(R (R Z5523 u38 38) u102 102)⟩,⟨(R u68 Z372 68),(R u68 Z1853 68),Z3722,(R Z5986 u92 92)⟩,⟨(R (R u78 Z702 78) u94 94),(R Z2268 u60 60),Z4275,Z6330⟩,⟨Z1087,(R u53 Z2729 53),(R (R (R Z5137 u38 38) u102 102) u127 127),(R Z6678 u47 47)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z7483 u47 47),(R u4 Z153 4),(R u4 Z153 4)⟩,Z1518,Z3353,(R (R (R (R Z5661 u38 38) u102 102) u103 103) u126 126)⟩,⟨Z440,(R (R (R Z2079 u102 102) u103 103) u120 120),Z3776,Z6070⟩,⟨(R u1 Z814 1),Z2345,(R (R (R Z4488 u38 38) u102 102) u112 112),Z6418⟩,⟨Z1160,(R u53 Z2760 53),(R Z5206 u126 126),Z6886⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z7641 u92 92),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u1 Z1663 1),Z3488,(R (R (R Z5686 u38 38) u102 102) u127 127)⟩,⟨(R u4 Z551 4),(R u121 Z2128 121),Z3873,Z6154⟩,⟨Z956,Z2469,(R Z4574 u120 120),(R Z6506 u92 92)⟩,⟨(R u96 Z1222 96),(R u57 Z2918 57),(R (R Z5296 u112 112) u126 126),(R Z7013 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z7155 u47 47),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1337 u92 92) u94 94),(R u124 (R u121 Z2976 121) 124),(R (R Z5397 u112 112) u114 114)⟩,⟨⟨(R u4 Z339 4),(R Z7824 u47 47),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1818,Z3620,(R (R (R Z5852 u112 112) u126 126) u127 127)⟩,⟨(R u78 Z679 78),(R Z2212 u47 47),Z4150,Z6274⟩,⟨(R u68 Z1015 68),(R Z2661 u123 123),(R Z5086 u126 126),Z6610⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z7367 u47 47),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1470,(R Z3180 u64 64),(R (R (R Z5528 u38 38) u102 102) u120 120)⟩,⟨Z387,(R u68 Z1862 68),Z3730,Z6002⟩,⟨(R u15 Z708 15),(R u124 Z2282 124),(R Z4287 u112 112),Z6350⟩,⟨Z1098,(R u117 Z2738 117),(R Z5155 u126 126),Z6716⟩⟩,⟨⟨⟨(R u4 Z158 4),Z7510,(R u4 Z158 4),(R u4 Z158 4)⟩,Z1568,Z3373,(R (R (R Z5665 u38 38) u102 102) u112 112)⟩,⟨(R Z466 u14 14),Z2083,Z3799,Z6086⟩,⟨Z882,Z2349,(R (R (R Z4500 u38 38) u102 102) u120 120),Z6434⟩,⟨Z1176,(R u53 Z2809 53),(R (R Z5248 u38 38) u102 102),Z6911⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z7688 u92 92) u94 94),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1712,Z3498,(R (R (R (R Z5696 u38 38) u102 102) u114 114) u126 126)⟩,⟨(R u4 Z561 4),Z2151,Z3877,Z6174⟩,⟨Z970,(R (R Z2478 u47 47) u64 64),(R Z4596 u112 112),(R (R Z6522 u47 47) u92 92)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u57 Z2929 57),Z5330,(R Z7028 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7185 u47 47),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u91 Z1379 91),(R u57 Z3013 57),(R Z5403 u114 114)⟩,⟨⟨(R u4 Z346 4),(R Z7843 u47 47),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u4 Z1828 4),Z3639,Z5954⟩,⟨(R u78 Z685 78),Z2233,Z4200,Z6298⟩,⟨(R u117 Z1053 117),Z2667,(R Z5111 u120 120),Z6630⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z7461,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R Z1495 u94 94),(R Z3233 u64 64),(R Z5552 u112 112)⟩,⟨(R u65 Z418 65),(R u117 Z1917 117),Z3739,(R Z6018 u47 47)⟩,⟨(R u15 Z716 15),(R Z2316 u47 47),(R (R Z4374 u38 38) u102 102),Z6370⟩,⟨Z1125,(R u117 Z2744 117),(R Z5171 u127 127),(R Z6803 u47 47)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z7520 u92 92),(R u68 Z163 68),(R u68 Z163 68)⟩,(R u96 Z1581 96),Z3412,(R (R (R Z5670 u38 38) u102 102) u126 126)⟩,⟨(R u78 Z479 78),(R u121 Z2112 121),Z3829,Z6110⟩,⟨Z911,(R u78 Z2381 78),(R (R (R Z4512 u38 38) u102 102) u127 127),Z6462⟩,⟨Z1182,(R u53 Z2820 53),(R (R (R Z5257 u38 38) u102 102) u127 127),(R Z6935 u92 92)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z7745 u47 47) u94 94),(R Z249 u14 14),(R Z249 u14 14)⟩,Z1740,Z3540,(R (R (R Z5701 u38 38) u102 102) u127 127)⟩,⟨(R u68 Z574 68),Z2173,Z3881,(R Z6190 u92 92)⟩,⟨(R u4 Z980 4),(R u121 (R u117 Z2544 117) 121),(R Z4644 u126 126),(R Z6546 u94 94)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u121 Z2939 121),(R (R Z5353 u38 38) u102 102),Z7053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7274,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R (R Z5414 u120 120) u127 127)⟩,⟨(R u4 Z353 4),(R u4 Z1836 4),Z3707,Z5970⟩,⟨(R u78 Z693 78),Z2242,Z4258,Z6314⟩,⟨(R u117 Z1065 117),(R u53 Z2724 53),(R (R (R Z5131 u38 38) u102 102) u112 112),Z6658⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z7472,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1499,Z3331,(R (R Z5586 u126 126) u127 127)⟩,⟨(R u65 Z427 65),Z2030,Z3759,Z6042⟩,⟨Z758,(R Z2321 u47 47),(R (R Z4476 u38 38) u102 102),(R Z6390 u47 47)⟩,⟨Z1129,(R u117 Z2751 117),(R (R Z5189 u120 120) u127 127),(R (R Z6845 u47 47) u94 94)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z7528 u47 47) u94 94),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u128 (R u96 Z1641 96) 128),Z3420,(R (R (R Z5678 u38 38) u102 102) u126 126)⟩,⟨(R Z517 u27 27),(R u121 Z2121 121),Z3854,(R Z6130 u94 94)⟩,⟨Z917,(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R Z4548 u103 103) u126 126),Z6478⟩,⟨(R Z1207 u32 32),(R Z2880 u64 64),(R Z5275 u126 126),Z6965⟩⟩,⟨⟨⟨(R Z277 u102 102),Z7778,(R Z277 u102 102),(R Z277 u102 102)⟩,Z1765,Z3585,(R (R (R Z5736 u103 103) u112 112) u126 126)⟩,⟨(R u15 Z615 15),Z2184,Z3885,Z6210⟩,⟨(R u4 Z987 4),Z2576,(R (R Z4690 u114 114) u127 127),(R Z6562 u94 94)⟩,⟨(R u121 Z1280 121),(R (R u121 Z2945 121) u123 123),(R (R Z5358 u38 38) u102 102),Z7091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z7131 u94 94),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1305,(R u57 Z2955 57),(R Z5376 u114 114)⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z7800 u47 47),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,(R Z1814 u103 103),Z3596,(R (R Z5821 u112 112) u126 126)⟩,⟨(R u78 Z635 78),Z2189,Z4134,(R Z6254 u94 94)⟩,⟨(R u68 Z1006 68),Z2635,Z5078,Z6594⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z7296 u92 92),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1447,(R u121 (R u117 Z3148 117) 121),(R (R Z5524 u38 38) u102 102)⟩,⟨(R u68 Z373 68),(R u68 Z1854 68),Z3726,(R Z5990 u94 94)⟩,⟨(R (R u78 Z704 78) u94 94),(R u124 Z2271 124),Z4278,Z6334⟩,⟨Z1088,(R u53 Z2731 53),(R (R Z5141 u103 103) u112 112),(R Z6690 u47 47)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z7501 u92 92),(R u4 Z154 4),(R u4 Z154 4)⟩,(R (R Z1526 u14 14) u32 32),Z3355,(R (R (R (R Z5662 u38 38) u102 102) u103 103) u127 127)⟩,⟨(R Z461 u14 14),(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120),Z3778,Z6074⟩,⟨(R u65 Z840 65),Z2346,(R (R (R Z4490 u38 38) u102 102) u114 114),Z6422⟩,⟨Z1161,(R u53 Z2762 53),(R Z5207 u127 127),Z6895⟩⟩,⟨⟨⟨Z175,(R Z7643 u94 94),Z175,Z175⟩,(R u65 Z1689 65),Z3489,(R (R (R (R Z5689 u38 38) u102 102) u112 112) u120 120)⟩,⟨(R u4 Z554 4),Z2136,Z3874,(R Z6158 u47 47)⟩,⟨(R u91 Z958 91),Z2472,(R Z4582 u126 126),(R Z6510 u92 92)⟩,⟨(R Z1231 u120 120),(R u57 Z2921 57),(R Z5306 u127 127),Z7016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z7160 u47 47),(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1338 u92 92),(R u121 Z2982 121),(R Z5398 u112 112)⟩,⟨⟨(R u4 Z340 4),(R Z7827 u47 47),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u4 Z1822 4),Z3633,(R (R Z5855 u114 114) u126 126)⟩,⟨(R u78 Z680 78),Z2220,Z4154,Z6278⟩,⟨(R u53 Z1027 53),(R Z2663 u123 123),(R Z5087 u127 127),Z6614⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z7392 u47 47),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1471,(R Z3182 u64 64),(R (R (R Z5530 u38 38) u102 102) u126 126)⟩,⟨(R u1 Z389 1),(R u68 Z1863 68),Z3733,Z6006⟩,⟨(R u15 Z710 15),(R u124 Z2284 124),(R Z4290 u114 114),Z6354⟩,⟨Z1114,(R u117 Z2740 117),(R Z5165 u112 112),Z6725⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z7513 u92 92),(R u68 Z160 68),(R u68 Z160 68)⟩,(R u15 Z1569 15),Z3375,(R (R (R Z5666 u38 38) u102 102) u114 114)⟩,⟨(R u78 Z472 78),(R u57 Z2086 57),Z3823,(R Z6090 u47 47)⟩,⟨Z885,Z2351,(R (R (R Z4506 u38 38) u102 102) u126 126),Z6442⟩,⟨Z1177,(R u53 Z2810 53),(R (R Z5249 u38 38) u102 102),(R Z6914 u47 47)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z7691 u92 92) u94 94),(R u65 Z206 65),(R u65 Z206 65)⟩,(R Z1734 u38 38),Z3500,(R (R (R (R Z5697 u38 38) u102 102) u114 114) u127 127)⟩,⟨(R u4 Z563 4),Z2154,Z3878,Z6178⟩,⟨(R u4 Z973 4),(R (R Z2479 u47 47) u64 64),(R Z4598 u114 114),(R Z6526 u92 92)⟩,⟨(R u121 Z1268 121),(R u121 Z2932 121),(R Z5333 u112 112),(R Z7031 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7191 u92 92),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u128 (R u124 Z3089 124) 128),(R (R Z5407 u114 114) u127 127)⟩,⟨(R u4 Z347 4),(R u4 Z1831 4),Z3641,Z5958⟩,⟨(R u78 Z687 78),(R Z2236 u123 123),(R (R Z4206 u38 38) u102 102),Z6302⟩,⟨(R u117 Z1058 117),(R Z2692 u60 60),(R (R Z5128 u38 38) u102 102),Z6638⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z7466,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R Z1496 u94 94),(R (R Z3234 u47 47) u64 64),(R Z5559 u112 112)⟩,⟨(R u65 Z421 65),Z1984,Z3741,Z6022⟩,⟨(R u15 Z717 15),(R Z2318 u47 47),Z4382,Z6378⟩,⟨(R Z1126 u94 94),(R u117 Z2745 117),(R (R Z5176 u112 112) u126 126),Z6820⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z7522 u94 94),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u96 (R u91 Z1584 91) 96),Z3413,(R (R (R Z5671 u38 38) u102 102) u127 127)⟩,⟨(R u78 Z485 78),(R u121 Z2115 121),Z3830,Z6114⟩,⟨(R Z913 u114 114),(R (R (R Z2395 u102 102) u112 112) u126 126),(R Z4524 u103 103),Z6466⟩,⟨Z1186,(R u53 Z2821 53),(R (R Z5264 u103 103) u120 120),Z6940⟩⟩,⟨⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z7756 u47 47) u94 94),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,(R (R Z1761 u102 102) u114 114),Z3547,(R (R (R (R Z5703 u38 38) u102 102) u120 120) u126 126)⟩,⟨(R u68 Z581 68),Z2175,Z3882,(R Z6194 u94 94)⟩,⟨(R u4 Z982 4),(R u121 (R u117 Z2550 117) 121),(R Z4656 u112 112),(R Z6550 u94 94)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u121 Z2942 121),(R (R Z5354 u38 38) u102 102),Z7078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7275 u47 47),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R u91 Z1393 91) u123 123),(R u57 (R u53 Z3110 53) 57),(R (R Z5417 u126 126) u127 127)⟩,⟨(R u68 Z361 68),(R u4 Z1837 4),Z3710,Z5974⟩,⟨(R u78 Z696 78),Z2243,(R (R Z4266 u38 38) u102 102),Z6318⟩,⟨(R u117 Z1067 117),(R u53 Z2725 53),(R (R (R Z5132 u38 38) u102 102) u114 114),(R Z6662 u47 47)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z7475,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1505,Z3337,(R (R (R Z5653 u38 38) u102 102) u103 103)⟩,⟨(R u65 Z428 65),Z2038,Z3762,Z6046⟩,⟨(R u15 Z765 15),Z2325,(R (R Z4482 u38 38) u102 102),Z6394⟩,⟨Z1135,(R u53 Z2754 53),(R (R Z5192 u126 126) u127 127),(R Z6878 u47 47)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z7567 u92 92),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u128 (R u96 Z1642 96) 128),Z3422,(R (R (R Z5679 u38 38) u102 102) u127 127)⟩,⟨(R u91 Z529 91),(R u121 Z2123 121),Z3861,Z6138⟩,⟨(R Z938 u27 27),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R Z4566 u114 114),Z6486⟩,⟨(R Z1208 u32 32),(R Z2881 u64 64),(R Z5285 u112 112),Z7005⟩⟩,⟨⟨⟨(R u15 Z301 15),(R Z7779 u47 47),(R u15 Z301 15),(R u15 Z301 15)⟩,Z1782,Z3586,(R (R Z5772 u112 112) u126 126)⟩,⟨(R u78 Z631 78),Z2185,Z3886,Z6214⟩,⟨(R u4 Z989 4),Z2581,(R Z4706 u127 127),Z6570⟩,⟨Z1288,(R u57 Z2951 57),(R (R (R Z5359 u38 38) u102 102) u120 120),(R Z7119 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z7133 u94 94),(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1335 u92 92) u94 94),(R u57 Z2956 57),(R Z5383 u112 112)⟩,⟨⟨Z334,(R Z7805 u47 47),Z334,Z334⟩,Z1815,Z3601,(R (R Z5824 u114 114) u120 120)⟩,⟨Z644,Z2198,Z4135,Z6262⟩,⟨(R u68 Z1008 68),Z2639,(R Z5081 u112 112),Z6602⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z7304 u47 47),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1450,(R u121 (R u117 Z3149 117) 121),(R (R (R Z5525 u38 38) u102 102) u112 112)⟩,⟨(R u68 Z378 68),(R u68 Z1859 68),Z3727,Z5994⟩,⟨(R u15 Z706 15),(R u124 Z2276 124),Z4282,(R Z6338 u47 47)⟩,⟨Z1090,(R u53 Z2735 53),Z5149,Z6694⟩⟩,⟨⟨⟨(R u4 Z156 4),Z7503,(R u4 Z156 4),(R u4 Z156 4)⟩,Z1553,Z3357,(R (R Z5663 u38 38) u102 102)⟩,⟨(R Z462 u14 14),(R (R (R Z2081 u103 103) u112 112) u120 120),Z3780,Z6078⟩,⟨Z864,Z2347,(R (R (R Z4492 u38 38) u102 102) u114 114),Z6426⟩,⟨Z1163,(R u53 Z2807 53),(R (R Z5223 u38 38) u102 102),(R Z6898 u47 47)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7649 u47 47) u94 94),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u65 Z1698 65),Z3493,(R (R (R (R Z5691 u38 38) u102 102) u112 112) u126 126)⟩,⟨(R u4 Z557 4),Z2147,Z3875,Z6162⟩,⟨(R u91 Z961 91),(R (R Z2475 u47 47) u64 64),(R Z4584 u126 126),(R Z6514 u92 92)⟩,⟨Z1235,(R u57 Z2922 57),(R (R Z5312 u126 126) u127 127),Z7023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7167 u47 47),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1339 u94 94),(R u57 Z3010 57),(R (R Z5399 u112 112) u120 120)⟩,⟨⟨(R u4 Z341 4),(R Z7834 u47 47),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u4 Z1825 4),Z3635,(R (R (R Z5862 u114 114) u126 126) u127 127)⟩,⟨(R u78 Z682 78),Z2222,Z4159,Z6286⟩,⟨(R u53 Z1032 53),(R Z2665 u123 123),(R (R Z5103 u38 38) u102 102),(R Z6618 u47 47)⟩⟩,⟨⟨⟨Z88,(R Z7440 u92 92),Z88,Z88⟩,Z1472,Z3183,(R (R (R Z5531 u38 38) u102 102) u127 127)⟩,⟨(R u1 Z392 1),(R u53 Z1885 53),Z3735,Z6010⟩,⟨(R u15 Z711 15),(R Z2290 u112 112),(R Z4298 u120 120),(R Z6358 u92 92)⟩,⟨(R Z1123 u94 94),(R u117 Z2741 117),(R Z5168 u120 120),Z6787⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z7516 u92 92),(R u68 Z161 68),(R u68 Z161 68)⟩,(R u15 Z1573 15),Z3378,(R (R Z5667 u38 38) u102 102)⟩,⟨(R u78 Z473 78),(R u57 Z2089 57),Z3827,Z6094⟩,⟨Z895,Z2354,(R (R (R Z4508 u38 38) u102 102) u126 126),(R Z6450 u92 92)⟩,⟨Z1180,(R u53 Z2817 53),(R (R (R Z5251 u38 38) u102 102) u112 112),(R Z6921 u92 92)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z7693 u92 92) u94 94),(R u65 Z212 65),(R u65 Z212 65)⟩,(R Z1735 u38 38),Z3505,(R (R (R Z5698 u38 38) u102 102) u120 120)⟩,⟨(R u4 Z564 4),Z2159,Z3879,Z6182⟩,⟨(R u4 Z976 4),(R u57 (R u53 Z2512 53) 57),Z4602,(R Z6534 u94 94)⟩,⟨(R u121 Z1270 121),(R u121 Z2933 121),(R Z5336 u120 120),Z7037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7199 u47 47),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u128 (R u124 Z3090 124) 128),(R Z5410 u126 126)⟩,⟨(R u4 Z351 4),(R u4 Z1833 4),Z3645,Z5962⟩,⟨(R u78 Z689 78),(R Z2239 u123 123),(R (R Z4208 u38 38) u102 102),(R Z6306 u92 92)⟩,⟨(R u117 Z1062 117),(R (R Z2715 u114 114) u120 120),(R (R Z5129 u38 38) u102 102),(R Z6642 u47 47)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z7470,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R Z1497 u94 94),(R (R Z3235 u47 47) u64 64),(R Z5562 u120 120)⟩,⟨(R u65 Z422 65),(R Z2001 u47 47),Z3756,Z6034⟩,⟨(R u15 Z719 15),(R Z2319 u47 47),(R (R (R Z4470 u38 38) u102 102) u103 103),Z6382⟩,⟨(R Z1127 u94 94),(R u117 Z2747 117),(R (R Z5182 u114 114) u127 127),(R Z6826 u47 47)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z7525 u94 94),(R u68 Z167 68),(R u68 Z167 68)⟩,(R u91 Z1590 91),Z3417,(R (R (R Z5673 u38 38) u102 102) u112 112)⟩,⟨Z490,(R u121 Z2117 121),Z3835,Z6122⟩,⟨(R Z914 u114 114),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R Z4528 u103 103) u112 112),Z6470⟩,⟨(R Z1203 u32 32),(R u117 Z2845 117),Z5269,(R Z6943 u47 47)⟩⟩,⟨⟨⟨(R (R Z254 u14 14) u38 38),(R (R Z7760 u47 47) u94 94),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,(R Z1762 u114 114),Z3550,(R (R (R (R Z5704 u38 38) u102 102) u120 120) u127 127)⟩,⟨(R u68 Z587 68),Z2177,Z3883,Z6202⟩,⟨(R u4 Z984 4),(R u121 (R u117 Z2551 117) 121),(R Z4674 u114 114),(R Z6554 u94 94)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u121 Z2943 121),(R (R Z5355 u38 38) u102 102),Z7086⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z7279,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R (R Z1415 u27 27) u32 32),(R u57 (R u53 Z3116 53) 57),(R (R (R Z5521 u38 38) u102 102) u103 103)⟩,⟨(R u68 Z366 68),(R u68 Z1848 68),Z3719,Z5978⟩,⟨(R (R u78 Z699 78) u94 94),(R Z2266 u60 60),(R (R Z4268 u38 38) u102 102),Z6322⟩,⟨(R u117 Z1069 117),(R u53 Z2726 53),(R (R (R Z5134 u38 38) u102 102) u120 120),Z6666⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z7476 u47 47),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1507,Z3341,(R (R (R (R Z5656 u38 38) u102 102) u103 103) u112 112)⟩,⟨(R u65 Z430 65),(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120),Z3763,Z6050⟩,⟨(R (R Z784 u14 14) u32 32),Z2342,(R (R Z4484 u38 38) u102 102),Z6402⟩,⟨Z1153,(R u53 Z2755 53),Z5200,Z6884⟩⟩,⟨⟨⟨(R u68 Z171 68),Z7576,(R u68 Z171 68),(R u68 Z171 68)⟩,(R u128 (R u96 Z1652 96) 128),Z3470,(R (R (R Z5680 u38 38) u102 102) u112 112)⟩,⟨(R u91 Z535 91),(R u121 Z2125 121),Z3866,Z6146⟩,⟨Z940,Z2465,(R Z4568 u114 114),(R (R Z6494 u92 92) u94 94)⟩,⟨(R u96 Z1210 96),(R u57 Z2914 57),(R Z5288 u120 120),(R Z7006 u47 47)⟩⟩,⟨⟨⟨(R Z328 u79 79),Z7783,(R Z328 u79 79),(R Z328 u79 79)⟩,Z1787,Z3589,(R (R Z5773 u112 112) u127 127)⟩,⟨(R u78 Z632 78),Z2186,(R Z3971 u127 127),Z6218⟩,⟨(R u4 Z990 4),Z2582,(R (R Z4730 u126 126) u127 127),Z6578⟩,⟨Z1299,(R u57 Z2952 57),(R (R (R Z5361 u38 38) u102 102) u126 126),(R Z7122 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13772 ok13772)
