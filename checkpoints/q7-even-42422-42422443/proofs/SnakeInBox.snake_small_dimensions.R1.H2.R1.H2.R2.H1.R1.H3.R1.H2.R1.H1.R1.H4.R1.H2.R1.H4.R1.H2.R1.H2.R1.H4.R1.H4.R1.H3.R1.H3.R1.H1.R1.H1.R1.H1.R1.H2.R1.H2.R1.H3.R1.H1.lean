import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s37755 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244321) (lf 7010609512704666730528) (lf 90117)) (node (lf 88255274414894044227608580) (lf 16643981319) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 105015911243935) (lf 14630469686) (lf 105015911243935) (lf 105015911243935)) (node (lf 135805189808295) (lf 972880880249536572) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1384593) (lf 3342673) (lf 990895283255083046) (lf 1384593)) (node (lf 1417261) (lf 12080021532) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 15301640276) (lf 13490512069) (lf 13490512069)) (node (lf 1941677) (lf 87970325725196) (lf 1941677) (lf 1941677))) (node (node (lf 11879587985) (lf 3473789) (lf 127556100358206) (lf 11879587985)) (node (lf 1369121227842846736) (lf 10603642910) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 113813078204559) (lf 9372081016405773746266) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859763) (lf 7969786151448175050766) (lf 1859763) (lf 1859763))) (node (node (lf 12550660243) (lf 1035926879268028468) (lf 12550660243) (lf 12550660243)) (node (lf 66524279119913) (lf 113261375242286) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769429) (lf 1022420480244023328) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056379) (lf 114359142055956) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335429) (lf 3457327) (lf 8560172043696106668064) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 1026933971449659399) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624729795) (lf 119853210615862) (lf 13624729795) (lf 13624729795)) (node (lf 15638257893) (lf 1044959921273897028) (lf 15638257893) (lf 15638257893))) (node (node (lf 1663115) (lf 3440987) (lf 103365904662576) (lf 1663115)) (node (lf 130304007577765) (lf 1144016568389681180) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 138553095848026) (lf 13893214411) (lf 13893214411)) (node (lf 1958095) (lf 6936804511016068513804) (lf 1958095) (lf 1958095))) (node (node (lf 46731190509587) (lf 98964972404764) (lf 8560262142076933308496) (lf 46731190509587)) (node (lf 12148170915) (lf 8486430102297896402974) (lf 12148170915) (lf 12148170915)) (node (lf 14027448465) (lf 1022424876948422668) (lf 14027448465) (lf 14027448465)) (node (lf 16712114357) (lf 127552879132686) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537050976269) (lf 126452763508790) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 9150548926545760272430) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1558312547387064394) (lf 1022424878559035428) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 14093884496544902529086) (lf 91269531746326) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1220741) (lf 3211577) (lf 7010510435711887654948) (lf 1220741)) (node (lf 3825541157) (lf 1026940568519524359) (lf 3825541157) (lf 3825541157)) (node (lf 1026930679425286276) (lf 126456320278586) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909411) (lf 1044959922616074328) (lf 909411) (lf 909411))) (node (node (lf 43433863667727) (lf 3359079) (lf 7674701319752812838968) (lf 43433863667727)) (node (lf 26941189316623) (lf 1144026463994478620) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124497688531386380) (lf 139654889193596) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941713) (lf 7674737324360576057356) (lf 1941713) (lf 1941713))) (node (node (lf 84023517546404981246148614) (lf 139646432673799) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447603) (lf 102266124582956) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972369477) (lf 1022407285298987028) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114800375) (lf 8560009907512451268628) (lf 17114800375) (lf 17114800375))) (node (node (lf 12819095695) (lf 963872583764852794) (lf 12819095695) (lf 12819095695)) (node (lf 33539064504349) (lf 119858847760436) (lf 33539064504349) (lf 33539064504349)) (node (lf 193520556703776) (lf 124809335062566) (lf 193520556703776) (lf 193520556703776)) (node (lf 3449251) (lf 107762206408726) (lf 3449251) (lf 3449251)))) (node (node (node (lf 204817) (lf 3350935) (lf 104464611000356) (lf 204817)) (node (lf 1400875) (lf 1026907583170199580) (lf 1400875) (lf 1400875)) (node (lf 7896134315035445444742) (lf 126457528238156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859787) (lf 7010429357724455305228) (lf 1859787) (lf 1859787))) (node (node (lf 2214731791) (lf 3473779) (lf 8560145037491505184828) (lf 2214731791)) (node (lf 96218744414351) (lf 125351037239324) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 9298276019115222040654) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 82472901722126) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 11678031918) (lf 3825410069) (lf 3825410069)) (node (lf 9002857884217955877012) (lf 1135001672419639340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 1022413882503069718) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130777) (lf 7231952420594004721684) (lf 16712130777) (lf 16712130777))) (node (node (lf 10805821584) (lf 14362402902) (lf 10805821584) (lf 10805821584)) (node (lf 138551150198964) (lf 1035926877187604532) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076771388835266596) (lf 1022421581366280248) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260687) (lf 91270202834976) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155655) (lf 3195173) (lf 990895282852429856) (lf 155655)) (node (lf 125905692565667) (lf 16912449543) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015844126878) (lf 16643981366) (lf 105015844126878) (lf 105015844126878)) (node (lf 9076870067985174806694) (lf 12617277500) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646761) (lf 3473749) (lf 104464745218086) (lf 1646761)) (node (lf 33538124849165) (lf 1035926877187244060) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399365) (lf 17046683732) (lf 14027399365) (lf 14027399365)) (node (lf 16980484301) (lf 6936714439023520940044) (lf 16980484301) (lf 16980484301))) (node (node (lf 1204243) (lf 3383707) (lf 990906280384790596) (lf 1204243)) (node (lf 11879702697) (lf 112160789856286) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 9298276032309361573990) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389599349) (lf 990893082621181966) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698373279) (lf 102263507337270) (lf 14698373279) (lf 14698373279)) (node (lf 11511308765289750265880) (lf 11677728814) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043081) (lf 1022425977802244128) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711436586065756220) (lf 1044956069761974292) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1204363) (lf 3244337) (lf 108862389141536) (lf 1204363)) (node (lf 127005338427555) (lf 125353251864660) (lf 127005338427555) (lf 127005338427555)) (node (lf 1613893) (lf 138546787385398) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 15235334214) (lf 15638257833) (lf 15638257833))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 990906279042613296) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 14362001436) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198019) (lf 16643981408) (lf 13893198019) (lf 13893198019)) (node (lf 16040911023) (lf 101164465455116) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 229381) (lf 15571058792) (lf 83418980840614172431630340)) (node (lf 837768498751226002) (lf 1116979577060229150) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728595) (lf 124809334849548) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748852) (lf 7969669061156398088212) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 18144022421519) (lf 138547391594550) (lf 18144022421519) (lf 18144022421519)) (node (lf 11585104751532957909034) (lf 1144009971320225838) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853195) (lf 1022435873675477028) (lf 14832853195) (lf 14832853195)) (node (lf 17114783983) (lf 7674674279463350894614) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 122887) (lf 3326265) (lf 7969786163542802956324) (lf 122887)) (node (lf 7046897705) (lf 138546787385351) (lf 7046897705) (lf 7046897705)) (node (lf 56630151028807) (lf 9150503897146556252218) (lf 56630151028807) (lf 56630151028807)) (node (lf 811083) (lf 127558584336488) (lf 811083) (lf 811083))) (node (node (lf 113810124972175) (lf 3309929) (lf 114361557975096) (lf 113810124972175)) (node (lf 91277957943850287122169894) (lf 125351037141020) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301387) (lf 112156629172300) (lf 121510062301387) (lf 121510062301387)) (node (lf 1908913) (lf 114358605185036) (lf 1908913) (lf 1908913))) (node (node (lf 118208171532435) (lf 10604306462) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996995733) (lf 117659287601196) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544308436063486623812) (lf 1022418280415428628) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783959) (lf 990882087907393556) (lf 17114783959) (lf 17114783959))) (node (node (lf 18144022470681) (lf 13690830853) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860061) (lf 136351522422836) (lf 68723570860061) (lf 68723570860061)) (node (lf 843875) (lf 1022420481317765168) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 118757322850326) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598041) (lf 3293509) (lf 6789194543922755797030) (lf 598041)) (node (lf 3959775267) (lf 1144001175226662940) (lf 3959775267) (lf 3959775267)) (node (lf 8486466157489704943750) (lf 13825114190) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023323630321834) (lf 8559955859918876213260) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473613) (lf 3375481) (lf 7969930291925018607676) (lf 3288473613)) (node (lf 131404458745999) (lf 139646433230876) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854107422429315212) (lf 126450683084884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056437) (lf 7674566188674247294990) (lf 2056437) (lf 2056437))) (node (node (lf 5973155865) (lf 1144009971924451374) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930791) (lf 9150395804158429397038) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 1022425977131155478) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114361) (lf 101165002326036) (lf 16712114361) (lf 16712114361))) (node (node (lf 11208532131) (lf 14630838362) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 9150611980239078457396) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 1022431476971077688) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227925) (lf 7674638256163890004000) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286731) (lf 3326245) (lf 7969849211738563002400) (lf 286731)) (node (lf 125906229502117) (lf 17046683655) (lf 125906229502117) (lf 125906229502117)) (node (lf 139650795946142) (lf 1117004865827602486) (lf 139650795946142) (lf 139650795946142)) (node (lf 57731273498665) (lf 972881979761164350) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9597722763) (lf 3424599) (lf 14765309990) (lf 9597722763)) (node (lf 97318390292645) (lf 113254932594716) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638077641) (lf 126458199326806) (lf 15638077641) (lf 15638077641)) (node (lf 8523735143) (lf 7010510422517748121612) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 3506559) (lf 118760409858116) (lf 12013707411)) (node (lf 797232803100295312) (lf 119857371365406) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1712209) (lf 1022398488668962828) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 990895281644470286) (lf 8389566565) (lf 8389566565))) (node (node (lf 119857371824266) (lf 1105974) (lf 119857371824266) (lf 119857371824266)) (node (lf 101716906541208) (lf 138550143057966) (lf 101716906541208) (lf 101716906541208)) (node (lf 136354006220952) (lf 138003474546720) (lf 136354006220952) (lf 136354006220952)) (node (lf 16980549853) (lf 990879889018322966) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1597587) (lf 3391797) (lf 8560226086891635212320) (lf 1597587)) (node (lf 1035923583082487942) (lf 138547391594580) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 55531042086981) (lf 1135043453861691446) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241449) (lf 15235416144) (lf 15638241449) (lf 15638241449))) (node (node (lf 112711552835723) (lf 3473761) (lf 14765391920) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 15435874332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504331) (lf 136354743648356) (lf 14698504331) (lf 14698504331)) (node (lf 1958121) (lf 7969840193544191967244) (lf 1958121) (lf 1958121))) (node (node (lf 83572884127876) (lf 113258757996572) (lf 83572884127876) (lf 83572884127876)) (node (lf 33538930286629) (lf 95669054717996) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933395) (lf 1022405085873045518) (lf 5704933395) (lf 5704933395)) (node (lf 8121147479) (lf 6493974571253223391252) (lf 8121147479) (lf 8121147479))) (node (node (lf 1288063580436160526) (lf 12483338298) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 12685107371) (lf 98962489393204) (lf 12685107371) (lf 12685107371)) (node (lf 138553297944780) (lf 1022413883576811558) (lf 138553297944780) (lf 138553297944780)) (node (lf 17114833145) (lf 7010609507207108591638) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1171591) (lf 3473723) (lf 7231952429390097743908) (lf 1171591)) (node (lf 15637749927) (lf 1135043454465704056) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 1135009369001033786) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 6789041407241773760524) (lf 1958125) (lf 1958125))) (node (node (lf 113811198828687) (lf 3457387) (lf 1044956072177893432) (lf 113811198828687)) (node (lf 105015240155307) (lf 117654187327516) (lf 105015240155307) (lf 105015240155307)) (node (lf 121510062301381) (lf 9150621000632472748108) (lf 121510062301381) (lf 121510062301381)) (node (lf 974965) (lf 1044956069225103372) (lf 974965) (lf 974965))) (node (node (lf 963857191877664902) (lf 11543085061) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 101716973625493) (lf 126455380754476) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486509076) (lf 1022431474555158548) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 66528440164409) (lf 990883187419037716) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 53328528777241) (lf 13825064967) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570745373) (lf 963869282075836468) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859779) (lf 1022431476434206768) (lf 1859779) (lf 1859779)) (node (lf 3293449) (lf 6936714450018637217824) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253511) (lf 3260743) (lf 8560081975002093977638) (lf 1253511)) (node (lf 12550774955) (lf 918828887084204060) (lf 12550774955) (lf 12550774955)) (node (lf 5973286983) (lf 125358150811726) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 82472767504396) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 3473785) (lf 14765490236) (lf 5436219409)) (node (lf 8781505959783715651726) (lf 1117019159478976540) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182758551622) (lf 1144040757645852756) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056439) (lf 8560009904213916385294) (lf 2056439) (lf 2056439))) (node (node (lf 14563877015) (lf 12080021511) (lf 14563877015) (lf 14563877015)) (node (lf 34638307581975) (lf 981880382318624814) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068054) (lf 15234940950) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9187586568371679461560) (lf 103364025614356) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013854883) (lf 1106016) (lf 12013854883) (lf 12013854883)) (node (lf 34638576082975) (lf 12482723894) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892455) (lf 124809335210040) (lf 1892455) (lf 1892455)) (node (lf 3227927) (lf 8560081971703559094304) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548899) (lf 3375405) (lf 7674728328156437577760) (lf 548899)) (node (lf 8412526040113556504708) (lf 113258758045774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033730115) (lf 139646433132598) (lf 5033730115) (lf 5033730115)) (node (lf 66527500738601) (lf 1022431477776384068) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1171595) (lf 3227993) (lf 8560118009296671146032) (lf 1171595)) (node (lf 95119232770189) (lf 138546787041308) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107537483) (lf 14630518874) (lf 6107537483) (lf 6107537483)) (node (lf 8523735087) (lf 7674638245168773726220) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 113258623778823) (lf 118760544075846) (lf 14161207443)) (node (lf 3557187603) (lf 136350046027806) (lf 3557187603) (lf 3557187603)) (node (lf 12396644407632368042000) (lf 1022413881831981068) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7852564533) (lf 107761669537806) (lf 7852564533) (lf 7852564533))) (node (node (lf 981886983952547978) (lf 8926167094) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 136351858360472) (lf 8486430111093989425198) (lf 136351858360472) (lf 136351858360472)) (node (lf 1794139) (lf 1022408385884373028) (lf 1794139) (lf 1794139)) (node (lf 139104664395965) (lf 6936723451720333836310) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 172037) (lf 3408183) (lf 14765260832) (lf 172037)) (node (lf 3288670247) (lf 1026938371845161046) (lf 3288670247) (lf 3288670247)) (node (lf 125907840311491) (lf 117660227125306) (lf 125907840311491) (lf 125907840311491)) (node (lf 909421) (lf 124809335472216) (lf 909421) (lf 909421))) (node (node (lf 7527046280383705464964) (lf 3391845) (lf 7674692312553558081592) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 112156629106716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 138553901154406) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040730801) (lf 990896381021896716) (lf 16040730801) (lf 16040730801))) (node (node (lf 47830836387863) (lf 9060483100) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337380) (lf 7896017206044386557996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1022425976594284558) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 7674566191972782178324) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521357582479) (lf 927843786745823290) (lf 88521357582479) (lf 88521357582479)) (node (lf 12550824107) (lf 112162266251316) (lf 12550824107) (lf 12550824107)) (node (lf 16913244364) (lf 1022424878693253158) (lf 16913244364) (lf 16913244364)) (node (lf 17047716088) (lf 7674701301061115166742) (lf 17047716088) (lf 17047716088)))) (node (node (node (lf 57349) (lf 3244349) (lf 7010609514903689986084) (lf 57349)) (node (lf 12416589993) (lf 86867055984668) (lf 12416589993) (lf 12416589993)) (node (lf 118211393151171) (lf 117661435084876) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958115) (lf 5903624713299868942348) (lf 1958115) (lf 1958115))) (node (node (lf 7600842271574581174406) (lf 3482023) (lf 7674701321951836094524) (lf 7600842271574581174406)) (node (lf 105015240155279) (lf 1144031961552699420) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 963883576398102606) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 81373390077966) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 918828887084204039) (lf 2214797335) (lf 2214797335)) (node (lf 6936804533563976614036) (lf 8043699245025388494892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419557713788998) (lf 15234924564) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13872496543863466164280) (lf 990888684977258516) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10625756950164750401552) (lf 688135) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 139100906021045) (lf 9150548929844295155764) (lf 139100906021045) (lf 139100906021045)) (node (lf 64328477483077) (lf 1044959919931719728) (lf 64328477483077) (lf 64328477483077)) (node (lf 3260685) (lf 6789149504627947126816) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253509) (lf 3490125) (lf 990893084231794726) (lf 1253509)) (node (lf 11745452171) (lf 810743593928343580) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 139651802185806) (lf 7047028805) (lf 7047028805)) (node (lf 13429788191944442740780) (lf 7010483400919983849484) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 14026940559) (lf 3375485) (lf 114361960628286) (lf 14026940559)) (node (lf 26941189365801) (lf 1144052852273938460) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858300615) (lf 9372062999808240975958) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056419) (lf 990883187016384526) (lf 2056419) (lf 2056419))) (node (node (lf 12416458905) (lf 963869285229969460) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 8043618181331607306286) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1022408385615937568) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 7305793440084505690132) (lf 1007675) (lf 1007675))) (node (node (lf 55528894341157) (lf 15435874309) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216672815) (lf 13690830902) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563297027211302) (lf 1044959920468590648) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490077) (lf 7969822190140798730272) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 7231970441589584003104) (lf 155653)) (node (lf 95119098552483) (lf 16644104312) (lf 95119098552483) (lf 95119098552483)) (node (lf 140200551866543) (lf 786486) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394310) (lf 1022435875286089788) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1646737) (lf 3375445) (lf 103365233573926) (lf 1646737)) (node (lf 33538393350181) (lf 918833285130780700) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399367) (lf 15435874388) (lf 14027399367) (lf 14027399367)) (node (lf 16980484325) (lf 8560009903114404757516) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027071633) (lf 3506557) (lf 990900782826569796) (lf 14027071633)) (node (lf 1369121227708629008) (lf 86867861487646) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 131405532684431) (lf 1135032458745249888) (lf 131405532684431) (lf 131405532684431)) (node (lf 1728691) (lf 990888684574605326) (lf 1728691) (lf 1728691))) (node (node (lf 14698143891) (lf 1116991672560844852) (lf 14698143891) (lf 14698143891)) (node (lf 66524279119897) (lf 11677630510) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769417) (lf 1130506871300915232) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072701) (lf 990910675210141716) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1138823) (lf 3522863) (lf 7674737335355692335136) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1035941173053407310) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 1026940568519524406) (lf 14161600707) (lf 14161600707)) (node (lf 136904835916005) (lf 1022431477910601798) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 3473755) (lf 990896383437815856) (lf 1155085)) (node (lf 103915728511117) (lf 13690830876) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980291) (lf 139652607492186) (lf 13758980291) (lf 13758980291)) (node (lf 1958063) (lf 7010591487311040937996) (lf 1958063) (lf 1958063))) (node (node (lf 46732801187861) (lf 98965106622492) (lf 14765654096) (lf 46732801187861)) (node (lf 12148170899) (lf 9298086841542593069086) (lf 12148170899) (lf 12148170899)) (node (lf 14027432137) (lf 1022425976460066828) (lf 14027432137) (lf 14027432137)) (node (lf 16980549861) (lf 5903633724897170210836) (lf 16980549861) (lf 16980549861))) (node (node (lf 1279055281669775372) (lf 126452897726518) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 11585104751533025091634) (lf 8412697177994545545262) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1558312547387064394) (lf 1022425978070679588) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1720444884832141374) (lf 8560036930209727168534) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1351813) (lf 3227961) (lf 6789194542823244169252) (lf 1351813)) (node (lf 7046766629) (lf 1117012563281772634) (lf 7046766629) (lf 7046766629)) (node (lf 1026932878448541828) (lf 136351925076026) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1007727) (lf 1802339) (lf 1007727) (lf 1007727))) (node (node (lf 81604190059559036492267526) (lf 3424615) (lf 990896383974686776) (lf 81604190059559036492267526)) (node (lf 61026184060967) (lf 1135020364117164060) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124496039062568972) (lf 8486430127586663841868) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941681) (lf 7969885229540465754124) (lf 1941681) (lf 1941681))) (node (node (lf 84023517546408279848181766) (lf 10603446277) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973740197) (lf 112161729380396) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369429) (lf 1022408384810631188) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 6493992585651732906004) (lf 16712130791) (lf 16712130791))) (node (node (lf 105014031999119) (lf 1026922978548154426) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570860085) (lf 12080382004) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401054597152) (lf 15235072038) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3514795) (lf 990900779739562006) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335889) (lf 3547567) (lf 990899681167441956) (lf 335889)) (node (lf 3154485291) (lf 1035914782559158300) (lf 3154485291) (lf 3154485291)) (node (lf 8486430125394151096454) (lf 136353133035596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859755) (lf 7674512144379207122956) (lf 1859755) (lf 1859755))) (node (node (lf 3288473615) (lf 3506547) (lf 990899682778054716) (lf 3288473615)) (node (lf 105015105904783) (lf 126450683084828) (lf 105015105904783) (lf 105015105904783)) (node (lf 8117504253868195217548) (lf 117654187327572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 6125039686479826386958) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 11678048302) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424645268) (lf 9372062976718496792620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 1022418280549646358) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130745) (lf 7674674278363839266836) (lf 16712130745) (lf 16712130745))) (node (node (lf 88521290481808) (lf 14630469637) (lf 88521290481808) (lf 88521290481808)) (node (lf 138551150198956) (lf 1116991671688233012) (lf 138551150198956) (lf 138551150198956)) (node (lf 134705812644037) (lf 882806688678707256) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326223) (lf 8560036935707285307424) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286727) (lf 3227941) (lf 103364830920736) (lf 286727)) (node (lf 125906229436579) (lf 16912539772) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650796044462) (lf 16912449590) (lf 139650796044462) (lf 139650796044462)) (node (lf 1908841) (lf 15235252284) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793767374980) (lf 3490133) (lf 108862791794726) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 1116991671687872540) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270277) (lf 119861129461846) (lf 14564270277) (lf 14564270277)) (node (lf 16980484269) (lf 7969732107153134878732) (lf 16980484269) (lf 16980484269))) (node (node (lf 1543675923) (lf 3408255) (lf 114362363281476) (lf 1543675923)) (node (lf 11879702673) (lf 113260301500446) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074416656526) (lf 124805308178464) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121131109) (lf 101164599672846) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698373267) (lf 442373) (lf 14698373267) (lf 14698373267)) (node (lf 11511308765289616048152) (lf 125356003328046) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 1022431475360464928) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436586065690684) (lf 6789122477532624715798) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1335435) (lf 3260721) (lf 8560181050895361425440) (lf 1335435)) (node (lf 783718705347707014) (lf 125351037140999) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 55531042021443) (lf 139646433230902) (lf 55531042021443) (lf 55531042021443)) (node (lf 136904835915945) (lf 1044959921408114758) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81000833945388945089052676) (lf 3375457) (lf 114361021104176) (lf 81000833945388945089052676)) (node (lf 130304812884133) (lf 14630469660) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698537163) (lf 16912449632) (lf 14698537163) (lf 14698537163)) (node (lf 17114718415) (lf 7010609501709550452748) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840616371656237060) (lf 1089564) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 9150548917749667250206) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 138003474382860) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 990874391325884436) (lf 2023543) (lf 2023543))) (node (node (lf 34636831121431) (lf 139646903238710) (lf 34636831121431) (lf 34636831121431)) (node (lf 105016045559979) (lf 837768490630168628) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698569931) (lf 124809335046180) (lf 14698569931) (lf 14698569931)) (node (lf 17114783935) (lf 7969822184643240591382) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 188423) (lf 3359035) (lf 990888686051000356) (lf 188423)) (node (lf 11342766245) (lf 139646433230853) (lf 11342766245) (lf 11342766245)) (node (lf 56630687948871) (lf 102261024522298) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 15571116136) (lf 811051) (lf 811051))) (node (node (lf 113811198713999) (lf 3342697) (lf 990910677626060856) (lf 113811198713999)) (node (lf 91277957943850287122169870) (lf 136347495596060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082829) (lf 1144026463994544204) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638077617) (lf 990910674673270796) (lf 15638077617) (lf 15638077617))) (node (node (lf 711652314142883974) (lf 927828393717252126) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 99517816152213) (lf 119858310889516) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544182333624451366932) (lf 1022420479438716948) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781975) (lf 6789149498030877360148) (lf 16577781975) (lf 16577781975))) (node (node (lf 18144022470673) (lf 13691297868) (lf 18144022470673) (lf 18144022470673)) (node (lf 33538661785629) (lf 138550545711156) (lf 33538661785629) (lf 33538661785629)) (node (lf 811075) (lf 1022421580829409328) (lf 811075) (lf 811075)) (node (lf 3211529) (lf 14765178902) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598057) (lf 3342661) (lf 6936768496512700645414) (lf 598057)) (node (lf 3959775243) (lf 810742494416699420) (lf 3959775243) (lf 3959775243)) (node (lf 1646665) (lf 117661569302606) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 6936651388628737638412) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 3408249) (lf 114361826410556) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 1035953265466703900) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 138546787385428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007267) (lf 7969714093854136991758) (lf 2007267) (lf 2007267))) (node (node (lf 10268893333) (lf 98964972421172) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930775) (lf 11677384750) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 1022431474689376278) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712016089) (lf 7010609506107596963860) (lf 16712016089) (lf 16712016089))) (node (node (lf 11476967587) (lf 786437) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148527) (lf 9371972909123995729972) (lf 34638576148527) (lf 34638576148527)) (node (lf 8707908163813707907236) (lf 972878681226281016) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277077) (lf 7969786161343779700768) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3162407) (lf 990896382364074016) (lf 548875)) (node (lf 6641602578041397330052) (lf 17046757502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1144019321196232862) (lf 981897974504865846) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500755017) (lf 16845881406) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155211) (lf 3473751) (lf 127554489745446) (lf 1155211)) (node (lf 103915728511147) (lf 119852807667740) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638143177) (lf 136353804124246) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 7969741114352389636108) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 3539327) (lf 8560262135479863541828) (lf 14161191059)) (node (lf 1466419) (lf 10603986974) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 1022405085738827788) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566549) (lf 103363622961166) (lf 8389566549) (lf 8389566549))) (node (node (lf 119859250970770) (lf 112159112134710) (lf 119859250970770) (lf 119859250970770)) (node (lf 136351858458792) (lf 139649654702126) (lf 136351858458792) (lf 136351858458792)) (node (lf 1117012018962432152) (lf 15235022880) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980549821) (lf 87970996813846) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1597603) (lf 3424565) (lf 990910676015448096) (lf 1597603)) (node (lf 1035923583015338118) (lf 139646903238740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926090784102505085681668) (lf 112162668904506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16712016073) (lf 16846028880) (lf 16712016073) (lf 16712016073))) (node (node (lf 112711552868493) (lf 3490145) (lf 127555160834096) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 16643981340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8043708269824413548682) (lf 138553766936676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040927409) (lf 990895281510252556) (lf 16040927409) (lf 16040927409))) (node (node (lf 810731505810817156) (lf 5637373957) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286613) (lf 8412499018511429255212) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107619411) (lf 1022408384407977998) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 6789122476433113088020) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829783) (lf 12482723847) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276715) (lf 1026919677798301748) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832845004) (lf 1022418281623388198) (lf 14832845004) (lf 14832845004)) (node (lf 2089213) (lf 7969840199041750106134) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1237127) (lf 3506491) (lf 7969822192339821985828) (lf 1237127)) (node (lf 11879653541) (lf 1144050653720461432) (lf 11879653541) (lf 11879653541)) (node (lf 118210990497987) (lf 1144016568389992506) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941731) (lf 7674485122781442850828) (lf 1941731) (lf 1941731))) (node (node (lf 6420178585566483398790) (lf 3539307) (lf 127555697705016) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 1035945568885194780) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 9298194953222417596492) (lf 130306155323589) (lf 130306155323589)) (node (lf 958563) (lf 6124985643284297842702) (lf 958563) (lf 958563))) (node (node (lf 963857191810515078) (lf 11543814188) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 134702591025317) (lf 136350985551916) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 1022435872601735188) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 6936768486617095995412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 53328528777233) (lf 13825531982) (lf 53328528777233) (lf 53328528777233)) (node (lf 11658617006051033448476) (lf 98962489638964) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1859747) (lf 1022435874480783408) (lf 1859747) (lf 1859747)) (node (lf 3326217) (lf 7969732118148251156512) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384583) (lf 3342663) (lf 6936804525309719674918) (lf 1384583)) (node (lf 11611234443) (lf 1035922479140667420) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 126457662455886) (lf 7047028807) (lf 7047028807)) (node (lf 8389501005) (lf 6493974566855176880140) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731956877) (lf 3506553) (lf 1044956072446328892) (lf 9731956877)) (node (lf 8781505959783715618958) (lf 1135033558256893980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322785372643846045710) (lf 1144050653250650196) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 2023651) (lf 6936723447322287325198) (lf 2023651) (lf 2023651))) (node (node (lf 10805780629) (lf 918833288956182580) (lf 10805780629) (lf 10805780629)) (node (lf 65425170161687) (lf 95663954509870) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076770979996205891734) (lf 16845553686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 8560136008302017871892) (lf 1024123) (lf 1024123))) (node (node (lf 12013887651) (lf 15301640197) (lf 12013887651) (lf 12013887651)) (node (lf 69823216705583) (lf 102261024309302) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 120958628094008) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277079) (lf 6936804522011184791584) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 7969876233336327274528) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 963883579015348302) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13356277955) (lf 117654187327542) (lf 13356277955) (lf 13356277955)) (node (lf 13282128667113555558440) (lf 1022435875822960708) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 3277145) (lf 7010609521500759752752) (lf 11476787339)) (node (lf 103915460059277) (lf 139646432886812) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167996939) (lf 125358956118106) (lf 5167996939) (lf 5167996939)) (node (lf 7449731119) (lf 7969786150348663422988) (lf 7449731119) (lf 7449731119))) (node (node (lf 1466515) (lf 139646903238663) (lf 14765572166) (lf 1466515)) (node (lf 3959873587) (lf 138549069316126) (lf 3959873587) (lf 3959873587)) (node (lf 14027448525) (lf 1022418279878557708) (lf 14027448525) (lf 14027448525)) (node (lf 7852433461) (lf 114358739402766) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143888187405) (lf 117656670355510) (lf 18143888187405) (lf 18143888187405)) (node (lf 1116994424494424216) (lf 963865983540953134) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1558312547387064394) (lf 1022413883442593828) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 9335178535360133824700) (lf 7674593214670058078230) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 303109) (lf 3424567) (lf 1044956070567280672) (lf 303109)) (node (lf 3825541159) (lf 1035945571099918422) (lf 3825541159) (lf 3825541159)) (node (lf 125907840344261) (lf 119859250413626) (lf 125907840344261) (lf 125907840344261)) (node (lf 893027) (lf 14496325720) (lf 893027) (lf 893027))) (node (node (lf 918828891447050372) (lf 3424613) (lf 7969840217733447778360) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 1026932871938015260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124497688531386436) (lf 139653412798566) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941737) (lf 104463000387596) (lf 1941737) (lf 1941737))) (node (node (lf 47832447049751) (lf 125351036682247) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337364) (lf 11543167020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569923) (lf 1022431474152505358) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 7969714097152671875092) (lf 7986798679) (lf 7986798679))) (node (node (lf 105014166282391) (lf 927843783054671879) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227824150620029098) (lf 113261777895476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287299617) (lf 1022425978204897318) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162371) (lf 990896381692985366) (lf 3162371) (lf 3162371)))) (node (node (node (lf 139271) (lf 3277117) (lf 7969840206738331500580) (lf 139271)) (node (lf 15637815465) (lf 963857187447488540) (lf 15637815465) (lf 15637815465)) (node (lf 127007486173379) (lf 119860458373196) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056431) (lf 6051198665889813790732) (lf 2056431) (lf 2056431))) (node (node (lf 7600842271574514024582) (lf 3359091) (lf 7969849227131725791292) (lf 7600842271574514024582)) (node (lf 131404458762415) (lf 119853210615836) (lf 131404458762415) (lf 131404458762415)) (node (lf 121509793800333) (lf 9150566958536455831630) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 6124994650483552600078) (lf 974931) (lf 974931))) (node (node (lf 3825410071) (lf 1026915281966759980) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 9150503889449974857772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788950) (lf 1044959918052671508) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496543863466033208) (lf 96766955749396) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88521290481808) (lf 1106004) (lf 88521290481808) (lf 88521290481808)) (node (lf 139100906021037) (lf 9298122882434240004148) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731139018789) (lf 846777891659677752) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293453) (lf 6936723457217891975200) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384581) (lf 3457359) (lf 8560118003799113007142) (lf 1384581)) (node (lf 12550758563) (lf 11677319196) (lf 12550758563) (lf 12550758563)) (node (lf 5973352521) (lf 14362001492) (lf 5973352521) (lf 5973352521)) (node (lf 1941733) (lf 7674566187574735667212) (lf 1941733) (lf 1941733))) (node (node (lf 10805715085) (lf 3391869) (lf 990910678028714046) (lf 10805715085)) (node (lf 26941189365777) (lf 94568603549726) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912858300559) (lf 1135026961187078234) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056403) (lf 91268994875406) (lf 2056403) (lf 2056403))) (node (node (lf 14563942553) (lf 981883683739484212) (lf 14563942553) (lf 14563942553)) (node (lf 66524279136309) (lf 837765194645454894) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348821) (lf 1022413883174158368) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072827) (lf 107762072190996) (lf 2072827) (lf 2072827))) (node (node (lf 88253503491431971867082756) (lf 15436128358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216672799) (lf 13825065014) (lf 69823216672799) (lf 69823216672799)) (node (lf 135805324288199) (lf 1022421581634715708) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408159) (lf 990893083829141536) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 548869) (lf 3293473) (lf 7674692299359418548256) (lf 548869)) (node (lf 99517145063587) (lf 16912449541) (lf 99517145063587) (lf 99517145063587)) (node (lf 140200551866527) (lf 15301640246) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394278) (lf 124809335242812) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1384601) (lf 3391829) (lf 7674701309857208188966) (lf 1384601)) (node (lf 26941055082509) (lf 98962489376796) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270279) (lf 16643981396) (lf 14564270279) (lf 14564270279)) (node (lf 15906676941) (lf 6493992581253686394892) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 3539325) (lf 108864805060676) (lf 14027202705)) (node (lf 97318524526761) (lf 102265185058846) (lf 97318524526761) (lf 97318524526761)) (node (lf 1071971074416656582) (lf 1144052852273938528) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9224480056518695862450) (lf 96766553096206) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550660235) (lf 1135006071070359604) (lf 12550660235) (lf 12550660235)) (node (lf 11511025036863824265240) (lf 117659421818926) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103972048137830297584074776) (lf 1022421579755667488) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1711436586065756268) (lf 118757188632596) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1204359) (lf 3178801) (lf 7969885240535582031904) (lf 1204359)) (node (lf 127004935774371) (lf 1144027563506122759) (lf 127004935774371) (lf 127004935774371)) (node (lf 14161633475) (lf 1035947767908483126) (lf 14161633475) (lf 14161633475)) (node (lf 16712016103) (lf 1022435875957178438) (lf 16712016103) (lf 16712016103))) (node (node (lf 42333143965709) (lf 3490139) (lf 104465416306736) (lf 42333143965709)) (node (lf 130304812916909) (lf 13825064988) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698520779) (lf 15301640288) (lf 14698520779) (lf 14698520779)) (node (lf 17114718439) (lf 7969822179145682452492) (lf 17114718439) (lf 17114718439))) (node (node (lf 83417800140907063963435012) (lf 3624108039) (lf 14765719640) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 963857187447930910) (lf 12550824099) (lf 12550824099)) (node (lf 14027432081) (lf 1022431474018287628) (lf 14027432081) (lf 14027432081)) (node (lf 16980549813) (lf 6789077440436839301140) (lf 16980549813) (lf 16980549813))) (node (node (lf 1279055281468375052) (lf 136348368306230) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 11585104751533025091626) (lf 9150566940944269787182) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 121510733439179) (lf 1022431475628900388) (lf 121510733439179) (lf 121510733439179)) (node (lf 1720444884832075838) (lf 96767089967126) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1613957) (lf 3277113) (lf 6936768495413189017636) (lf 1613957)) (node (lf 3825606697) (lf 126450683084807) (lf 3825606697) (lf 3825606697)) (node (lf 1026932878649892996) (lf 138550948364346) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 909387) (lf 1859804) (lf 909387) (lf 909387))) (node (node (lf 81605370651179753903570950) (lf 3457383) (lf 104465953177656) (lf 81605370651179753903570950)) (node (lf 34637904994319) (lf 117653516222492) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124497688531337228) (lf 9298086866831360507980) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906513073) (lf 108861046964236) (lf 15906513073) (lf 15906513073))) (node (node (lf 118207768879251) (lf 10604290078) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740181) (lf 113261241024556) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 1022413882368851988) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 6936714443421567451156) (lf 16712130775) (lf 16712130775))) (node (node (lf 855771900802154638) (lf 1116994971095728186) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 33539064438813) (lf 125356405981236) (lf 33539064438813) (lf 33539064438813)) (node (lf 1859683) (lf 1044959919260631078) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 108861718052886) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 3195205) (lf 14765293604) (lf 598033)) (node (lf 3959791659) (lf 1116979577059786780) (lf 3959791659) (lf 3959791659)) (node (lf 8486466154191170060422) (lf 138552156323916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056363) (lf 990873291277369356) (lf 2056363) (lf 2056363))) (node (node (lf 5435957263) (lf 3539315) (lf 107764756545596) (lf 5435957263)) (node (lf 105015105872015) (lf 136347495694364) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 1035947767908483156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 111830139851395718072385586) (lf 6493974567954688507918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 927837189810274350) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930803) (lf 810743594062610478) (lf 34638441930803) (lf 34638441930803)) (node (lf 119311441649815) (lf 1022420479572934678) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114409) (lf 7969822183543728963604) (lf 16712114409) (lf 16712114409))) (node (node (lf 10805772432) (lf 14630821978) (lf 10805772432) (lf 10805772432)) (node (lf 1135011022429913260) (lf 1135006070466150452) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 128108474179749) (lf 1022424879901212728) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178773) (lf 6789194540624220913696) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548871) (lf 3260709) (lf 8560136014899087638560) (lf 548871)) (node (lf 99517413531813) (lf 17046683653) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650796044446) (lf 17046683702) (lf 139650796044446) (lf 139650796044446)) (node (lf 66527500755045) (lf 1044959920737026108) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1138699) (lf 3359063) (lf 114360350015526) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 1135006070465789980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012101) (lf 14362083414) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 90169349013516) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 3441023) (lf 8560226106682844512324) (lf 10134659219)) (node (lf 11879686313) (lf 10603888670) (lf 11879686313) (lf 11879686313)) (node (lf 1071971074416623758) (lf 138003205611608) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121131093) (lf 7010609502809062080526) (lf 8121131093) (lf 8121131093))) (node (node (lf 14698373259) (lf 1089590) (lf 14698373259) (lf 14698373259)) (node (lf 136901614280873) (lf 126455514972206) (lf 136901614280873) (lf 136901614280873)) (node (lf 136354006221000) (lf 1022435873407041568) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020088513050675347516) (lf 6936696430122569564182) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597579) (lf 3309873) (lf 7969930276531855818784) (lf 1597579)) (node (lf 8486285992611741450374) (lf 136348368306260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 1144039658134208566) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712016101) (lf 1022435876628267088) (lf 16712016101) (lf 16712016101))) (node (node (lf 81000834017446539126980612) (lf 3408225) (lf 990910677089189936) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 786460) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 17046683744) (lf 13893197963) (lf 13893197963)) (node (lf 17114718383) (lf 7231970430594467725324) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516071190675) (lf 229383) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538930286643) (lf 1144001175227203614) (lf 33538930286643) (lf 33538930286643)) (node (lf 6107603027) (lf 15234859020) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 82473304375316) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636831121423) (lf 139647037456438) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819341499) (lf 12080037940) (lf 12819341499) (lf 12819341499)) (node (lf 1126020867820241098) (lf 15235055652) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17114718399) (lf 990893083158052886) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 319495) (lf 3391803) (lf 96768029491236) (lf 319495)) (node (lf 11879653543) (lf 139646433230855) (lf 11879653543) (lf 11879653543)) (node (lf 98530627489893313900199942) (lf 9150548933142830039098) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 5903597691702104670220) (lf 614443) (lf 614443))) (node (node (lf 96217938911371) (lf 3359083) (lf 118759604551736) (lf 96217938911371)) (node (lf 91277957943849737030778894) (lf 138546787287068) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 112713566560397) (lf 8486484170782192386124) (lf 112713566560397) (lf 112713566560397)) (node (lf 1712305) (lf 118756651761676) (lf 1712305) (lf 1712305))) (node (node (lf 7895918115861830975622) (lf 94566925910060) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 11543511084) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486623764) (lf 1130506870495608852) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1144050661371723990) (lf 6936723450620822208532) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 53328528793629) (lf 13691314252) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570810925) (lf 139650057355316) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876195) (lf 1022424879364341808) (lf 1876195) (lf 1876195)) (node (lf 3227913) (lf 127553416003606) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760605869320014184452) (lf 3162439) (lf 990888686185218086) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 94561624227868) (lf 11745468587) (lf 11745468587)) (node (lf 4899528773) (lf 119860592590926) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 7969669056758351577100) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288604689) (lf 3424633) (lf 990910677894496316) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 1117018059967332380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 139646433230932) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 990879888481452046) (lf 2007251) (lf 2007251))) (node (node (lf 10805780631) (lf 12080021509) (lf 10805780631) (lf 10805780631)) (node (lf 31339772698647) (lf 918829986595913774) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270019068102) (lf 1022435872735952918) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712016057) (lf 7674692292762348781588) (lf 16712016057) (lf 16712016057))) (node (node (lf 12013838499) (lf 1089632) (lf 12013838499) (lf 12013838499)) (node (lf 34638576148511) (lf 9150620987438333214772) (lf 34638576148511) (lf 34638576148511)) (node (lf 9003056068993060733092) (lf 1022435875017654328) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293461) (lf 990888685782564896) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 104464342564896) (lf 286739)) (node (lf 8412490009117514285188) (lf 1026932871938015239) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1597507) (lf 1135020364117164086) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 1044959920871243838) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476770955) (lf 3490135) (lf 6936804530807277813808) (lf 11476770955)) (node (lf 97318390292621) (lf 126450682740764) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 138552827412566) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 990883186882166796) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237139) (lf 8925921287) (lf 14765555780) (lf 1237139)) (node (lf 3691421747) (lf 125354929586206) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 1022407284762116108) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566517) (lf 990896381156114446) (lf 8389566517) (lf 8389566517))) (node (node (lf 119859250970762) (lf 113258623778870) (lf 119859250970762) (lf 119859250970762)) (node (lf 136351858458776) (lf 8412634127599762243630) (lf 136351858458776) (lf 136351858458776)) (node (lf 1117012018962432152) (lf 16845635616) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980484317) (lf 90170020102166) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 118757993938976) (lf 7158066364012550996100)) (node (lf 1384489) (lf 117656804655190) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 113262180548666) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016041) (lf 1044959922079203408) (lf 16712016041) (lf 16712016041))) (node (node (lf 774698310208405636) (lf 3514795) (lf 7010609525898806263864) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 16912449564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 139653278580836) (lf 1679437) (lf 1679437)) (node (lf 1958097) (lf 103363488743436) (lf 1958097) (lf 1958097))) (node (node (lf 98966046916740) (lf 5637373959) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 1022413881966198798) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 6936696429023057936404) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805829775) (lf 12483354682) (lf 10805829775) (lf 10805829775)) (node (lf 12819325107) (lf 1116991671687888948) (lf 12819325107) (lf 12819325107)) (node (lf 16913244378) (lf 1022420480646676518) (lf 16913244378) (lf 16913244378)) (node (lf 2089209) (lf 990895282181341206) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1368199) (lf 3522875) (lf 990893084097576996) (lf 1368199)) (node (lf 12416524453) (lf 774706000279355420) (lf 12416524453) (lf 12416524453)) (node (lf 118211393167559) (lf 113263388508236) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941707) (lf 7969633027961332547596) (lf 1941707) (lf 1941707))) (node (node (lf 7600770206283894702214) (lf 3195245) (lf 7231979464182001549372) (lf 7600770206283894702214)) (node (lf 105015240155303) (lf 1117010363385823260) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 9298276018015710412876) (lf 114912724033677) (lf 114912724033677)) (node (lf 958547) (lf 7010429358823966933006) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 11543085063) (lf 1253401) (lf 1253401)) (node (lf 134702591025301) (lf 138550008840236) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 124809334915092) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 7674638249566820237332) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10625473221738958618640) (lf 688133) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11658900734476825231388) (lf 1026919677798547508) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1876069) (lf 124809335144496) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 990882088712699936) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646727) (lf 3440973) (lf 7231952430489609371686) (lf 1646727)) (node (lf 11745452195) (lf 1116987273641295900) (lf 11745452195) (lf 11745452195)) (node (lf 5436416069) (lf 136353267253326) (lf 5436416069) (lf 5436416069)) (node (lf 8389500973) (lf 6789122472035066576908) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715087) (lf 3187075) (lf 107764890763326) (lf 10805715087)) (node (lf 8781505959233624260750) (lf 1135043453861691420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920481182758551566) (lf 9150566962934502342742) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023635) (lf 7674593210272011567118) (lf 2023635) (lf 2023635))) (node (node (lf 12416393365) (lf 927840488210939956) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407855654) (lf 1135002771930923054) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108004270018969750) (lf 1044959918186889238) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1040507) (lf 990896381558767636) (lf 1040507) (lf 1040507))) (node (node (lf 8338730055520019054755) (lf 15301910628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705567) (lf 1035930175722176566) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563847118798918) (lf 15235219512) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293463) (lf 7305739403486046912544) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 990899680899006496) (lf 1138821)) (node (lf 1368103) (lf 981897977524863054) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 1117010363385823286) (lf 13624713411) (lf 13624713411)) (node (lf 13282196222757367775272) (lf 124809335308356) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13624270987) (lf 3359067) (lf 7969840213335401267248) (lf 13624270987)) (node (lf 103915728511141) (lf 12482723868) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107553867) (lf 126458467762266) (lf 6107553867) (lf 6107553867)) (node (lf 1958119) (lf 990888684440387596) (lf 1958119) (lf 1958119))) (node (node (lf 1728659) (lf 86870478536732) (lf 990910679236673616) (lf 1728659)) (node (lf 3959840787) (lf 139648580960286) (lf 3959840787) (lf 3959840787)) (node (lf 114912858316945) (lf 1022420478901846028) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980582645) (lf 118756785979406) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477269) (lf 119855693643830) (lf 33537319477269) (lf 33537319477269)) (node (lf 1531963) (lf 1116988373153251374) (lf 1531963) (lf 1531963)) (node (lf 190223699632210) (lf 1022418281489170468) (lf 190223699632210) (lf 190223699632210)) (node (lf 2089087) (lf 7969741119849947774998) (lf 2089087) (lf 2089087)))) (node (node (node (lf 565253) (lf 3522871) (lf 127554087092256) (lf 565253)) (node (lf 7046766631) (lf 1117010364392734806) (lf 7046766631) (lf 7046766631)) (node (lf 918844288368394372) (lf 12483035194) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893003) (lf 15235481688) (lf 893003) (lf 893003))) (node (node (lf 918828891648401540) (lf 3457381) (lf 990895284463042616) (lf 918828891648401540)) (node (lf 1433647) (lf 1035940071326973980) (lf 1433647) (lf 1433647)) (node (lf 12248998395249496195084) (lf 138555109113976) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906709713) (lf 990899679556829196) (lf 15906709713) (lf 15906709713))) (node (node (lf 84022336846697872777953286) (lf 126450682527751) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568007182266614972436) (lf 918828887084285996) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569875) (lf 15234875406) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 990879888884105236) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671546511) (lf 927843786880041018) (lf 10671546511) (lf 10671546511)) (node (lf 1548349) (lf 12080283700) (lf 1548349) (lf 1548349)) (node (lf 193520556769360) (lf 1022431475763118118) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227907) (lf 104463671476246) (lf 3227907) (lf 3227907)))) (node (node (node (lf 204807) (lf 3309885) (lf 990895283120865316) (lf 204807)) (node (lf 15637881001) (lf 981871586225405980) (lf 15637881001) (lf 15637881001)) (node (lf 127008023044291) (lf 13690994764) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958091) (lf 6493920523659648335884) (lf 1958091) (lf 1958091))) (node (node (lf 1187857) (lf 3391859) (lf 990896384243122236) (lf 1187857)) (node (lf 131403519221903) (lf 1117012562409111580) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 1135020364117311566) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 6936651389728249266190) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 1026915279751708679) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759956) (lf 94564443127852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511405016791359471638) (lf 1022405086409916438) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 113643491687329514818043960) (lf 6936804515414115024916) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88521290481808) (lf 14362001413) (lf 88521290481808) (lf 88521290481808)) (node (lf 139100905971885) (lf 8412697181293080428596) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280644) (lf 1022420481854636088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 7969741125347505913888) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646725) (lf 3244369) (lf 7010609516003201613862) (lf 1646725)) (node (lf 12550758539) (lf 1026916379263352860) (lf 12550758539) (lf 12550758539)) (node (lf 7047094345) (lf 14630469716) (lf 7047094345) (lf 7047094345)) (node (lf 2072813) (lf 7969714092754625363980) (lf 2072813) (lf 2072813))) (node (node (lf 11879456909) (lf 3416479) (lf 118760007204926) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 95668115193886) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912858267791) (lf 9298194960918998990938) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056371) (lf 6936768483318561112078) (lf 2056371) (lf 2056371))) (node (node (lf 14564139161) (lf 1026919680013271092) (lf 14564139161) (lf 14564139161)) (node (lf 66524279136297) (lf 8412553062806469427246) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882133) (lf 1130500274231050272) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089211) (lf 108861583835156) (lf 2089211) (lf 2089211))) (node (node (lf 88255274378863047984037892) (lf 16643981317) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216607263) (lf 688182) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108608413863) (lf 1022424880169648188) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178785) (lf 101165807632416) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 7969840204539308245024) (lf 90119)) (node (lf 99517413499043) (lf 16912523388) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551768223) (lf 15435874358) (lf 140200551768223) (lf 140200551768223)) (node (lf 9076843046387410583718) (lf 138003474776124) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1646745) (lf 3424597) (lf 990896382766727206) (lf 1646745)) (node (lf 33538393350157) (lf 1026919677798285340) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012103) (lf 16912449620) (lf 15638012103) (lf 15638012103)) (node (lf 15906676909) (lf 6789140486433576091660) (lf 15906676909) (lf 15906676909))) (node (node (lf 7674638256168252850316) (lf 3359103) (lf 7969930296323065118788) (lf 7674638256168252850316)) (node (lf 11879702701) (lf 837756398552432670) (lf 11879702701) (lf 11879702701)) (node (lf 936862535504150670) (lf 9372063007504822370404) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007157) (lf 6936804512115580141582) (lf 2007157) (lf 2007157))) (node (node (lf 14698143883) (lf 1144013269854748677) (lf 14698143883) (lf 14698143883)) (node (lf 94300641405253634983526424) (lf 119858445107246) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048137830297449857048) (lf 1022424878290599968) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14020088513050675347516) (lf 14765162516) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335431) (lf 3211569) (lf 990900780410650656) (lf 1335431)) (node (lf 127005338443943) (lf 117656804573268) (lf 127005338443943) (lf 127005338443943)) (node (lf 8338874188302428700867) (lf 1117012562409111606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257865) (lf 124809335324742) (lf 15638257865) (lf 15638257865))) (node (node (lf 42334217805837) (lf 3539291) (lf 990899681972748336) (lf 42334217805837)) (node (lf 130304007577741) (lf 688156) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 15435874400) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 990893082486964236) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980732527781374738436) (lf 102263507337244) (lf 1044956074325377112) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 86867861733406) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 1022435872064864268) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443547829) (lf 6936651393026784149524) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302559) (lf 136347495350279) (lf 1302559) (lf 1302559)) (node (lf 11585104750433446281258) (lf 1135002771931267118) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14832853203) (lf 972867686110003236) (lf 14832853203) (lf 14832853203)) (node (lf 14093884496544902529086) (lf 6936804516513626652694) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1105927) (lf 3309881) (lf 7231916400593078714404) (lf 1105927)) (node (lf 7046832169) (lf 126452897726560) (lf 7046832169) (lf 7046832169)) (node (lf 1630279) (lf 139650460008506) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 2056412) (lf 909355) (lf 909355))) (node (node (lf 96217938927759) (lf 3211625) (lf 990899682509619256) (lf 96217938927759)) (node (lf 34637770711055) (lf 6443139100) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 9371873843126332932172) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908945) (lf 7969930265536739541004) (lf 1908945) (lf 1908945))) (node (node (lf 118208171548823) (lf 10603446279) (lf 118208171548823) (lf 118208171548823)) (node (lf 103915996995749) (lf 11543412780) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972254741) (lf 828743701940862996) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 7969732111551181389844) (lf 17114783975) (lf 17114783975))) (node (node (lf 1318945) (lf 1135009369605242938) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 126455917625396) (lf 68723570860077) (lf 68723570860077)) (node (lf 827491) (lf 1022418282294476848) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 114359276273686) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335897) (lf 3227973) (lf 1044956070835716132) (lf 335897)) (node (lf 3959808043) (lf 1134993975837704220) (lf 3959808043) (lf 3959808043)) (node (lf 8486466157489772093574) (lf 139651667968076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1663147) (lf 81373255860236) (lf 1663147) (lf 1663147))) (node (node (lf 2214731789) (lf 3252619) (lf 108864268189756) (lf 2214731789)) (node (lf 131403384938639) (lf 138546787385372) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 125351037239380) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023669) (lf 6789122473134578204686) (lf 2023669) (lf 2023669))) (node (node (lf 5972959257) (lf 95666572099630) (lf 5972959257) (lf 5972959257)) (node (lf 31339772796951) (lf 98967723868206) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415255) (lf 1022424877619511318) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114393) (lf 990893083023835156) (lf 16712114393) (lf 16712114393))) (node (node (lf 2617548835) (lf 14630469639) (lf 2617548835) (lf 2617548835)) (node (lf 138551150149804) (lf 8486529193584326639668) (lf 138551150149804) (lf 138551150149804)) (node (lf 9003074085041039229124) (lf 1022425979412856888) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195157) (lf 6936768493214165762080) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 7231979448788838760480) (lf 155659)) (node (lf 125906229469349) (lf 17046741118) (lf 125906229469349) (lf 125906229469349)) (node (lf 1144019321196232862) (lf 1035940071326974006) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731273498697) (lf 1022431477373730878) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1006739467) (lf 3408215) (lf 118758396592166) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 442396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564335817) (lf 125358687682646) (lf 14564335817) (lf 14564335817)) (node (lf 1957999) (lf 6936723446222775697420) (lf 1957999) (lf 1957999))) (node (node (lf 1220755) (lf 3473791) (lf 990910678431367236) (lf 1220755)) (node (lf 11879686289) (lf 117658348077086) (lf 11879686289) (lf 11879686289)) (node (lf 1071970524325265550) (lf 1022395190134030348) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121131061) (lf 7969840194643703595022) (lf 8121131061) (lf 8121131061))) (node (node (lf 102265185779850) (lf 442375) (lf 102265185779850) (lf 102265185779850)) (node (lf 136901614280857) (lf 136351119769646) (lf 136901614280857) (lf 136901614280857)) (node (lf 119311374549144) (lf 124809335013408) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436585663037500) (lf 7969714098252183502870) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1335443) (lf 3375413) (lf 114359947362336) (lf 1335443)) (node (lf 1035920284480454790) (lf 136348502523988) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 55531042054213) (lf 1135033558256894006) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241481) (lf 124809335406672) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017453136398098436) (lf 3440993) (lf 118759067680816) (lf 81000834017453136398098436)) (node (lf 130304812884109) (lf 15301640220) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698504387) (lf 126459138850916) (lf 14698504387) (lf 14698504387)) (node (lf 16040714415) (lf 7674692288364302270476) (lf 16040714415) (lf 16040714415))) (node (node (lf 810731505810817156) (lf 1105948) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638579221) (lf 9298194927933650157598) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704933443) (lf 1044959917515800588) (lf 5704933443) (lf 5704933443)) (node (lf 8121147495) (lf 6051252713483388846100) (lf 8121147495) (lf 8121147495))) (node (node (lf 34636696838159) (lf 12482723845) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685107379) (lf 98961684086836) (lf 12685107379) (lf 12685107379)) (node (lf 139103053766861) (lf 1044959919126413348) (lf 139103053766861) (lf 139103053766861)) (node (lf 1148555360443678910) (lf 101165136543766) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 581639) (lf 3440955) (lf 8560081973902582349860) (lf 581639)) (node (lf 12416524455) (lf 1144040758250029158) (lf 12416524455) (lf 12416524455)) (node (lf 98531217785703672605851654) (lf 9298140900131284402234) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133264657432618) (lf 6493893502061884063756) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113810124955787) (lf 3391851) (lf 14765457464) (lf 113810124955787)) (node (lf 97318524510375) (lf 139646433132572) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849485) (lf 1135019264605683788) (lf 121509793849485) (lf 121509793849485)) (node (lf 1071986469257216176) (lf 14765096972) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 963853893275631750) (lf 837764097616855084) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447573) (lf 125355869110316) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308434414017740820) (lf 1022424877485293588) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2039929) (lf 7010510426915794632724) (lf 2039929) (lf 2039929))) (node (node (lf 53328528793625) (lf 13825064965) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570810909) (lf 8043699249423435006004) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892579) (lf 1022425978875985968) (lf 1892579) (lf 1892579)) (node (lf 3260681) (lf 6789140497428692369440) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187975) (lf 3211591) (lf 96768163708966) (lf 1187975)) (node (lf 11611234467) (lf 11543085084) (lf 11611234467) (lf 11611234467)) (node (lf 5436416071) (lf 13825212494) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 990874390789013516) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 3449251) (lf 118759872987196) (lf 5436088337)) (node (lf 8781442908838841073806) (lf 1144039658134208540) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 1117018059967332436) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007219) (lf 87970459942926) (lf 2007219) (lf 2007219))) (node (node (lf 12416393367) (lf 12080685108) (lf 12416393367) (lf 12416393367)) (node (lf 34638307680279) (lf 963865983540707374) (lf 34638307680279) (lf 34638307680279)) (node (lf 972895731106496662) (lf 124809334931478) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16711884985) (lf 990895282047123476) (lf 16711884985) (lf 16711884985))) (node (node (lf 11476983971) (lf 786439) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705591) (lf 9372062981116543303732) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074083391570215076) (lf 120958627897400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162391) (lf 96767761055776) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 7305793446681575456800) (lf 548883)) (node (lf 8412526037914533249156) (lf 1117004866700378188) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4765294659) (lf 6443139126) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 1022425980218163268) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624254603) (lf 3211609) (lf 990893084902883376) (lf 13624254603)) (node (lf 103915460059301) (lf 136347495350300) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 139652339056726) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 6936768482219049484300) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 1105925) (lf 990910678565584966) (lf 12013723795)) (node (lf 3959857203) (lf 126454441230366) (lf 3959857203) (lf 3959857203)) (node (lf 12396576851988690042896) (lf 1022408384273760268) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852564565) (lf 104463134605326) (lf 7852564565) (lf 7852564565))) (node (node (lf 119859250872458) (lf 113254932594695) (lf 119859250872458) (lf 119859250872458)) (node (lf 1116994424494424216) (lf 9150503890549486485550) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136354006106264) (lf 1044959918857977888) (lf 136354006106264) (lf 136354006106264)) (node (lf 16980353213) (lf 6789149499130388987926) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 106501) (lf 3506485) (lf 8560262115688654241824) (lf 106501)) (node (lf 2751782949) (lf 1026938369496236039) (lf 2751782949) (lf 2751782949)) (node (lf 112713432342723) (lf 12482936890) (lf 112713432342723) (lf 112713432342723)) (node (lf 9150634525732254580904) (lf 120960775381080) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918813498284261508) (lf 3375461) (lf 7231970454783723536440) (lf 918813498284261508)) (node (lf 8707709976289488486540) (lf 17046683676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 136354877866086) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958065) (lf 8560136003903971360780) (lf 1958065) (lf 1958065))) (node (node (lf 98966248267908) (lf 117656804573212) (lf 98966248267908) (lf 98966248267908)) (node (lf 33538661720085) (lf 7527082324569524437036) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 1022420479036063758) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 7010483405318030360596) (lf 8523800663) (lf 8523800663))) (node (node (lf 12819112095) (lf 918836587491065914) (lf 12819112095) (lf 12819112095)) (node (lf 12819325099) (lf 102266661453876) (lf 12819325099) (lf 12819325099)) (node (lf 138553297944780) (lf 1022421580158320678) (lf 138553297944780) (lf 138553297944780)) (node (lf 2072825) (lf 103364159832086) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1630343) (lf 3195197) (lf 8560118002699601379364) (lf 1630343)) (node (lf 15637749925) (lf 10603446300) (lf 15637749925) (lf 15637749925)) (node (lf 127008023060679) (lf 13690896460) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941675) (lf 78074720927756) (lf 1941675) (lf 1941675))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 7305766440476973973564) (lf 7600842263877932630150)) (node (lf 97318524477583) (lf 1135024762163740700) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301325) (lf 113256140800078) (lf 121510062301325) (lf 121510062301325)) (node (lf 958515) (lf 990873291411587086) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 11543830572) (lf 1677910037) (lf 1677910037)) (node (lf 103915996881045) (lf 139649520484396) (lf 103915996881045) (lf 103915996881045)) (node (lf 47834326425623) (lf 138003474448404) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543863466164312) (lf 7969786154746709934100) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10625756950164884619280) (lf 1089620) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916399665325) (lf 1116991671688134708) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930430971941) (lf 15235153968) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244301) (lf 90170691190816) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187973) (lf 3457357) (lf 7674674288259443916838) (lf 1187973)) (node (lf 12550791339) (lf 1135001672419213340) (lf 12550791339) (lf 12550791339)) (node (lf 5973286981) (lf 138552290541646) (lf 5973286981) (lf 5973286981)) (node (lf 7315497005) (lf 6936696424625011425292) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456911) (lf 3219847) (lf 108864402407486) (lf 11879456911)) (node (lf 1450033) (lf 1144050653250650140) (lf 1450033) (lf 1450033)) (node (lf 12322920480632667160590) (lf 1135024762163822678) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023603) (lf 7969741115451901263886) (lf 2023603) (lf 2023603))) (node (node (lf 14563877013) (lf 98964972666932) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730988573316399126) (lf 102266258800686) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108003719927611542) (lf 1022407286104293408) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007707) (lf 104463537258516) (lf 1007707) (lf 1007707))) (node (node (lf 1351717) (lf 15301927012) (lf 1351717) (lf 1351717)) (node (lf 34638307647519) (lf 1116994970222805046) (lf 34638307647519) (lf 34638307647519)) (node (lf 108203214782563847118798886) (lf 12349038648) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326231) (lf 7674674284960909033504) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 107762877497376) (lf 1204357)) (node (lf 56628540203047) (lf 113258758144078) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161584323) (lf 1135024762163740726) (lf 14161584323) (lf 14161584323)) (node (lf 13282196222757233557544) (lf 15235317828) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1400971) (lf 3391835) (lf 990895283926171696) (lf 1400971)) (node (lf 97318390243469) (lf 981886979388424220) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107521091) (lf 136354072559706) (lf 6107521091) (lf 6107521091)) (node (lf 2089199) (lf 96766418878476) (lf 2089199) (lf 2089199))) (node (node (lf 1220629) (lf 95666571690012) (lf 118761215164496) (lf 1220629)) (node (lf 12550840499) (lf 8412643126002923978782) (lf 12550840499) (lf 12550840499)) (node (lf 14027448521) (lf 1130506869958737932) (lf 14027448521) (lf 14027448521)) (node (lf 16712114405) (lf 14765113358) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537319477261) (lf 125353251864630) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638710399027) (lf 1144009971320127534) (lf 34638710399027) (lf 34638710399027)) (node (lf 190223699632202) (lf 1022420480512458788) (lf 190223699632202) (lf 190223699632202)) (node (lf 1720444884832141422) (lf 990883187553255446) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1155205) (lf 3178809) (lf 6789149506826970382372) (lf 1155205)) (node (lf 3288670245) (lf 119855827910746) (lf 3288670245) (lf 3288670245)) (node (lf 8412634141899923931268) (lf 125356808634426) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 892971) (lf 14496522328) (lf 892971) (lf 892971))) (node (node (lf 1171471) (lf 3506533) (lf 103366441533496) (lf 1171471)) (node (lf 34637904994343) (lf 1117004865827602460) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827885064449117683724) (lf 139654620758136) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906709681) (lf 107761535320076) (lf 15906709681) (lf 15906709681))) (node (node (lf 84023517438318590189256710) (lf 136347495137287) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025196665124454420) (lf 981879282806997036) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 981902380672499858) (lf 1022405086275698708) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 87970862596116) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819095703) (lf 102263507550266) (lf 12819095703) (lf 12819095703)) (node (lf 33539064504365) (lf 117659824472116) (lf 33539064504365) (lf 33539064504365)) (node (lf 193520556769312) (lf 1022435873809694758) (lf 193520556769312) (lf 193520556769312)) (node (lf 3416479) (lf 7305793441184017317910) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598023) (lf 3309887) (lf 103365099356196) (lf 598023)) (node (lf 8560118009301034123428) (lf 86867861291036) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023109831) (lf 125358016593996) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958059) (lf 6789068428839538032652) (lf 1958059) (lf 1958059))) (node (node (lf 1140973581) (lf 3424627) (lf 104466221613116) (lf 1140973581)) (node (lf 105015105904807) (lf 1135026961187029020) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306960629901) (lf 9298194954321929224270) (lf 130306960629901) (lf 130306960629901)) (node (lf 811091) (lf 7305586271203111387150) (lf 811091) (lf 811091))) (node (node (lf 2214797333) (lf 11677319173) (lf 2214797333) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 9298122878036193493036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 1022408384944848918) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130793) (lf 7010591491709087449108) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805821592) (lf 14362001415) (lf 10805821592) (lf 10805821592)) (node (lf 103916332548268) (lf 1026919677798645812) (lf 103916332548268) (lf 103916332548268)) (node (lf 107598678076773038304280612) (lf 855785090914435128) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244303) (lf 990883188224344096) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253521) (lf 3260753) (lf 7969840207837843128358) (lf 1253521)) (node (lf 6862972516324592599178) (lf 98959670804508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047159881) (lf 786516) (lf 7047159881) (lf 7047159881)) (node (lf 1941709) (lf 990879888347234316) (lf 1941709) (lf 1941709))) (node (node (lf 14026940557) (lf 3441021) (lf 14765506622) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 98966650126366) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405666967695) (lf 9298276025712291807322) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859795) (lf 7674638246268285353998) (lf 1859795) (lf 1859795))) (node (node (lf 7969822190145161576596) (lf 1026919677798285319) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279136281) (lf 112161863598126) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769431) (lf 1022418281220735008) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 990906277163565076) (lf 2056411) (lf 2056411))) (node (node (lf 88255274414891845003001860) (lf 16644087928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11732412989545260630046) (lf 14362001462) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407143297191) (lf 1022431477239513148) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211553) (lf 8560118000500578123808) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p37755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d45a75269860e499e35182f0a4cb44cc389863d0f09168e1d2925b0b45498e29a842308c1498611f81faa4bf1dfc35584ab0f5e1bd42d6525d864e0c948fa525b90aa218c45352598ef20fbc912516fa2de2272448c8ef112146163bc9184a4af218c42a48c591b223128eac77907de475292ac77906360fb41d0525388be180a483c90710961e863ba87a10dba0e82928c8ad0b7d493e8ba88f88b3714cc2cd524da3d219a2925c8fd1159492639a86910f3d47ae07b80d4916722cc8f552478cee029c26052459eea067480952438a361422920c8030f9f1f3c036484391ce210a91fc4930115211e4548846a47b14cc2ad478d8f1a1e7a468c8d10c9d48ee34084ab242d48e635182eca46f14ec01a47c78e262f5a3dfc7bf11f51e363bb890712161f1c3df88f9113e1e328f1c777093219cc8f152358f8e23e43c3523384ee19a2918c4a1245f0344285522d8f0209dc20186ad07761bdc3d7522b921222728f5c7770b3e167432291ea8f4b1dd43d252298d2e1e92913c6a1235d489639c87a291671dcc483890b0f8e1efc47c889f24491f0e3e188b2a38701b48e1838aa44b167c2ce863d0daa1e12911c1150321488608a8152a43f0fe410f9088a43b15ec2ad4f5b833a3d6a903d0390b76448a2c8c675240e1e7a2c6c58d010e164290dc781080a1eba2bac0c9062115be2ba86f50add486634c87750e720fe43d052178d4219a290ac4ad095200d2909c7750f0a4846411920f8eea1cd434887a0a41b096c31b45f98b9217e2905c5cf0d4e117c3a58608a41312848f2478f8ce61c4c3c7520790461e2a902c251049617a28efc6610112094412591dea407173c2e9822c919b1f1c466864ea403193c47c8909119947fe340902105660c1c11648a58f8622928fec6730eea47ec3c2915991f21f1c44e890722b147ee24e86970eea1b4436a879f22da166a8fcc8fd113d47de050818b095e00d28fac4a7094600d28f9c79f22db45b444f51f1806206428f7c70523db0284212811d0069230e461890ca3d71b6c3cf51e98ba2174c01a51e78e6e1e7a43bc8d910ed479634691aea3c7242c3df889f120e1f1c47c87850daa166a8f0c7750f41477e32a84a1095210f42f551dd8b9a1c8c34185e8a3b7034413b840105e1476613b82f0a3af173434391ae9047473448347c58f8a208a461c8ef1185472e13382c89127231446c88928f4f1e9c8e582c8a2cb45943d351d586360e828e9c26706360ea28e8c52b0ab11e7e3ba879ea39f22748e6c90911f1208646c8820a397208446c890ea39308ac354822ea38f015411586a9231947161c4806d238721143e7c8d70f9d470620d846286c7010c12581e9042d0d661ac86ef06c546fe08081e4a37b015412682d50455044e3b18398816b00fc15180b48223044c0888704a3770c7c1dd503780821c8409b50258dee1c0c2b65023a0464094237902c9fff3ffc7f282491fe13ffe12282471ffd40c6818903708fa40b2818c47f08f640c2811c47108f6408a8dcc04102ea022a8dbc5cf0bfe19a28dac1e9042a084c393835ca36707a410a502b80ae10842508460a043093412582b2a02f405c815846d2041405e2398479202d46c612382431fca0a7c7e751af8f0209c433451ad8d4e1284334519b84da466a8d5c239048e3f8a8d4c03f055a136405c51a78022000414181faa34b1024356840ca34709141c2412f821e05d409751a18efe464405b919f84da1a348cec4a50cd1466e35482eea333015c243808aa32f0aa48c8519587320e443908360a327464405b868d0565464601f80b4901323dc404518d849646328c7c17903c5463602a81e9045d462e16a918980aa0934118486d8026001c000806d089a1f24426c8f510d91fee42688fd0ff5461e3b9884b10a61f1c3e188f9114a1e362ce859f0daa18f43c641b187e203040d85185874e1b8c2d047c183f20f2c3e051838eea1ce41fd87a6a30346043c688f90f8e212c46d83a10c961b928c0c63b0c7e1b941d0915191be23bc4274875821a04d240dc77f22a11f062188717014e171c2f088bb0f82206c43a91450c9a130a8bfc07f0b1d45f6295857b0ab145ee357850ea2f31d142c4856ca2ef060c0c38034a2eb242442551738eea0c6c39c83a922961e828b8d1570b7945be48488aaa2db1efc48544c18a26125c260516b88b200d28b4c5130b81459e3ba884d10a61efc3e1890b114a1e7c322859ea28b19dc8a25165a2960e928a0c5c70e3219c48a05163863e0d828b0c57b0b79457e2e685e6a2bb1fc447387dea2b707dc17b828aa2b31dd434b849d0f3e1b6c2cd515783c222aa8aac4390069454e3bf853522a312ac2d6514f8e2a19d41e68786a29b1dd43d187a50da218e43c351478eea451c3e388f90f121b4436b87a30746452e485914991fa21328a3c7751096241c1d186dd0f454516053828ea2870c5c1d0514183f2178289fc5130b7944f63ba889d113e1f1c3df88f912161e1431c879ea27707342df43958eea1e8c48587bf113e126433b83950dbe166a467c5810eb50e563ba869904c61e84327890b11fa233a1c9c395010a0e4a89cc7090ce61e1a89bc31b074d44d6192822ea2671ddc296859aa263106c240871f088144be3bb83a483c3242448341a3814e068a0efc1df00fe0782896c42108d144ae24b844b09e1) (ReplayFast.packedGroup 6 0x4fe025813e8287012c0a1413d809604f2094c0390251030e02480c2818b01240624223809a088a110c04d044104ae01c812a840300ec10041278072049a45cc779226d113e027844e88a3013c228444d809e11323d1c7750f45221647e8884916b23f445c47d192121f42446c909118121c6484888c902f235c40b480d91ae20323ecc8d70fb120ae46b882a8fc3235c3f0486791ae21c200dc8e70035218e4738866902b239c40a47f191ce1fc23f4c8e70fd120f6431883c912b22d444a488b916a222a43cc8b510f11fe645a87f89197236446848bb91de23b2419c8ef1065221e477888690d723bc45d486190c221aa464c86111952206430888090e7218443948a99152232242fc8a910bd2176454885c905b22a4416480f9152203a33cc8f70cf1219647b886490af23dc42b47bb91ea1eea409c8f510251b9647286e491a7238c37247d391c21b923e8c8db0dc919e646a86788c9f234c327406d8fa601b23e5c7d100d91f263e5806c8f7b1f24036401b8f7a006a8b2c3f30d321dd4133916490ab2154431891323c14c0e1fa83a30dc61dd41d2864d0dba191c8f0889f921623f444f85a0a4531dd491443a18ef20e821d4c77907510e8e3bc83a2874f1de41d347858ee61e123c5c7730f1544e63b991388b3f1ddc2cf459d8eee16722d0c7770b41177e2e385de8bc3171c2f047c18cee1f02979c05725e54bd602b92f4a5e3014497852dd8ba24b72940c053250147ae02891eaa543173c95052db8a364b6a931c05724c549a61369268a38f092c8e351c980aa472205ac0fd016948162e69204a3bf01ec8ef51c180ae47028edc6af23b548860299220a6031a5c8f351bb8f0246ea8d9c24b236504be020812ea35303fc8d452f78126465a115c055045508b602a822c845f0154117423380aa08ca232c05708c911a602b846888c7015c231446180ae1182233c05708cd44b602b912c8f5f1df43d7423180aa08c210ac043042944d602a91348b5b1dfc2d640bb807e02ea05bc03f016d07d62e981f4884f17442134135808204d2098c0410261035e02880d681b7014406d46098b9e182243ac04110e90536029814c829f014c0a7415380a6054a0a8c05302a1036602880d881a7014406940d580a2035205cc03f017102f601f80bc82670104099414b80a6052a09bc041026d17a62e685e88bdb17342f646078b9e181a302c5cf0c09180e2e786028427010c109421b8086086a10bc043042d08660218218887f011421f443d808a10f2221c045088511060228440888b011422243bb8f020eea8a7c773229d17ae2e685ea8bdf17342f7479b8ef61e6a955c05125ed313e3b98c4e9a031dcc68045e78cf6179a901c6812555461e02a9202a2630114898512f878e461c89747bb8f76006a97fc0d301364bf604e8668884711942e884230e094bee331827d04f61c1497cc5370a7200d22c3c163007a161a2fbc6910bed4bde07c84fb25e14bd627c92f38842118a978c09d01a94bbe028805505dd313e3bb8779189d4bb61db8668a5d719c40fc828a9a031ddc3ba8d00a4a71d1435085cf0c4a494a971d2e325d3015c2b752e78ba6198c10b82b489eb125c28984f4a5cb44a483285db22293f5680e85db1fa949f601684ad24f94b8e3a2856f0ae2108c23152e19d723dd40cd9012a5bf05ec0f252dd890a122c21352db8d424b66250850aa5af162c2b752d59972112c64a52d39f0e066c76752d19fae3cfc19a8ffca59f3e0476c84ef1ef94b3678b90f909de43da965c023004a0642964cb1b1956073455a484b8ee6212a963c5c90d2a1cf4964524b8cda1c4413383f3258d23ee92588faa593087c2fb52c78d3247363b991cca58b1c4433687878ee61e1a95cc5cf25714b0e13882b4a583029c73f481d91b2207295fc49d22654af62258e28a5770104021872122c51e263b98788a287099c8a152b98c4a1d0c95052b7852619a295ac21d05ee0b22959c5330b3947363c38907a39a241a91ad23521c121ee46c887aa46b176c86a484ba46a212a958c4e9139548463b992110f0d161e2a38586a55f157c38252ad86521c1245ec77904ce0fac1d04835917a236441a52ab807e010c183826d056945468a886e4a55307e46cf52a7846e3712943d28700d94a960369287015d4a8e0218045207e41ec2ed9074a5431a74302489d913a242445585bc8bcf173438f862d0bcd4a7e46c88bca53b2c1494dc3fb17e14a6634885f4a52f1df43c082d9081521fe43f88d710051f3647387cd00d949be937806ca4eb01b493a81faa52b1c4433685c706be0d740fb83bd0bbe1e1c949c8bb11de23fa948c16f01154a3e2b281c49133075c44c85848fdf23d43f7527b82f249ea46ec8fd11ba1b92946d28d16820f0c59a528d878e0f345db528b96620f1c5bb489780da1f3447388290601161e2c38127112e1f9e47b87e68b0f11dc2c3528980da02a4943c7d50f954a1640081d8a507042c09f528182e2052a93fc843105149f6232850e907723bc41d48df91de237c372483191fa20c23eec8f50fb9226644c88e7100149e693c8c4491271cec2ac88930be91f5647b87d4a4f70404045527987de302a93bc8830a9949d640487caa4e7059c2dd927180da1464937c7cd11ce21f2936c05105e9202e473880a832b05f40454193832a00a40c9526b9966)) (q (ReplayFast.packedGroup 6 0x1b3c2f8948389424bb416c850aa9030f3c537547d808a00fc27252ed8942102c208878128fa4bb4a3fc5d10dfe119428581c30ae151f612c805700fa020c043848106220e4427291af07ae0c7c058829f23d2043c1b047fb85aa4f7a0d8c3f104ce06c43fd83a4a8f70f44a3cc6750f1551de0bb8136a8eb15ec09194738a561532a38c0fb017951be3538668a8db024c0c8546b81e602f2a34c69923c1505e091833aa43b15ec295921d0e36048ca0b54678e121e22a32c3d128c71c4c99854618af616faa2fc66f286551763ec87eaa8b71cb43d15459823a14fc0168190a8af4bec1dd54558ce61e2aa29c6db28a319142d0544f84220d7aa26c91112061e943d186390da21e12a12c72d2849512e03f81308f4f1a643d354498d4e1d2c22f8602a88f07e438c85dea88b0fec468544187fa5102a21c3c311c9510634c87a4a87f1c4c3c4543d84da0adaa1dc26d05e150e61368668a86f14b42ce54358d5a100c3d7543388621782a18c21106c150be18f92fb237550b624e869b09ed50ae1d78704a85345b42cf5427a42a19a2421c82910860e2a99ac727266950963c288230f45508e442890aa843173ca0fc74b0e095076250939f8d4e4e7aa0dc72722bd506632485a0a82f1534a0ac885111d504e0488034a82319d43c253718e2a4dc28c1c6972305503e09d940d8afa156a89ec715227a22caa05c16b0295502610885e8a80f087c164540591864b1aa01c74b0c09500639c938aa7ff172439e88dea7fb0f3c9fdc7150f11495613283c724a94fe645d875aa7ef18ec3c253f590b21fa409253f38fa223e2920d24103a94fc604493ef810a165a27ac0c10d3613d29f6d3650ab54876295921ca7d71c2498e53e9827648f29f3c667056d4f9609d873f24794f8e18d83a2a7c305c40a853df849e08c2926c18d03160edc92651ef8f5a1eac8f791ae83c705ec2cb808303c54f760e69034a7b716340ef9034a7b3473c2cf53d782f20e629eac55522354f4e3e188f2a4ff49fc18153d1863e0d729e7c7490f5d4f3608f835ca7973f240d48f1c85570aac33453c982da052a9b4c52b26d14ece34b92290a264ecc27a53c784221a1c2f753c58e264f0e98e93c1a39e46c29dfc63d0f094ef61ec879aa7770c5c1d353b98d5e19a29dbc52b0a9123be1fa88eea76b09c41dd53b3835a17029d8c31f0e094ebe44388bb11be1534197875aa75b11f4124926fa4de145a9d5c8a512221e8a9d4c66d0e221e129d3c09b01b54e9613891baa74702548c853a1840e0aca9c5c52d27154e7e22f8504a73b1c4c39b857b27374e442df441f883e10f29ccd13d0b4218f4322878510461e7a9cbc71b11bd4e2e389932f227a1684485938aa72b09841d453938afe16fa9c8c8ad11561efc0f0938f8f0a18e43cf538d83c216849c5c6450f3d4e26218866f0e2e14ac2a4888911064a7c43885dd0ab24e0e30584470c054816452859c8c0f180c30386510d5248149c1822aa70f208c3c353859116240a9c1c1e90bd14e0698e851326134c24481537f8f0e4df692783a2a6f719bc2bd87170a5610c42a484bb26f321dc4445365912a234a9a2c7090e624d142be9133088e22849b28602a6ef1c2c299857d266d4dd63528747090a124c301537384a208aa9b8c3cf0f0d4dbe389931ca6db029c740536b8866218403653698afa15629b3c88d11d14d9645d93638c161d5a21dc6850876457a9b0c8dd12154d7e13b82f4a6bb229446953298d064ca299bc431266d4d6e04c80d2a6b31efc475535784aa0e629aac11526a705bc0a5535182fa165a9a7c70b0c1a1d629a6c57b24a34cbc928534b8e12160499788eb0eb54d2612c8390a68f0bc41798275045d4d16299857d22664d0e2ac93419122228299fc27707754cf618b83a28ebb18343ae533b8132036a99cc60d24cb19bc9325337a5ce46c299ac21106b54cce8e78786a66319d43c35321839a4c82997d1f90f7e44da996c4310af614ac38b8548a6571fbc3de53298e46457a8f5c09923d54c9e04c80d4a64b04540c75323894214120d1c1cd03454c862ce931fa2de16fa98ec6730f094c6e8e7878891cf144c473531584ce4c5298cc7090ce64c1c98bd1cf0f094c561e487872627493c1d2531181f20362987c87b11454c362c085bca617040c0ee53098f8616f2983c533260b12642d052ff893a1682973c5492567221c45052a5822a052a94cc67524254a5638685810ead4a0e24c859ea4fb1f2c4168302a4f714d42d6526588621772930c57f0ead489613383a88a0f197428351ff883611928e9c165238946d62be8756a363126489951a7806e4a928d0c7732529168e3bc85a28f4f1dd43d345918ee616428c0c773230144be132912ea327014497f51858b9a4b9a8b9c02324f9224e2e48892a28712648c251378ee64992895c05523fd242602191b491fb00fc8d048f7807e464a47ac249236123be1e4914691db0fbc8b948e78d2644aa2fbc5c90bed23963bc914291c7012c94148e18b924a6246dc25924f523663ba92b28b371ddc2cd48d78076498246ac3eb23a523463ba9224918308fc8d343a58ef20e922eec5c70bb9049601c81248beb17242fa41fd807607f20ffc03b03fd07ee01d81fa886b00f421a4433807a10ca056c037015902a601b80a8815700dc05540af806e02ba0a0c04b0281) (q (ReplayFast.packedGroup 6 0x1f3494244f1892e13c28d6c5cf235954e621485dcaa6f0784924553584a60c42a99c411077554c63eb80a8aa5f22d43ab45f58eae4d9c2fa552d864604441b0552b906223aaa94d1e10c8e0e82a93c8331176237c19d85430eb554963a58602aa471d542a45499a9324782a90d29f114521e62618879117d547e18a87d0aa3b112c980890f10f613c2a8dc8a512061e2aa8cc25d0731545e25284af087d545637b835aaa270c7c8b1835b02ea04c2a88c2110d0e0aca45ac8b511d5543e0f091e0aa1b0aec15b820704e600d2a85c6f50ee1542638a83c30f0d541e8ab879ea8131a1ca04542f8f0250baa82c7130f09540e3128466828b00bc0148145294151be2328461205651baa80c14f29ff046408b870490e702440799191016e52a406987e389421abca6e4017802e003c27780c5089a21cc3f154fd84ea08a435482ec837300bc0dc93c8a9f703d40da81da89d748fc3de41298a8e042c09444e389d6195427144df89be133c33454f9802e10d2a7bc32107211fb60928385108e1fb2a7ac1730261203e4078868804f097401354f385ce5372a78c5f3044548fe3f78813027a08840d382bd01a5009e013802102fa48faa77c76d07351fde39385ee8a1b21cc3fb45078a0e1432a76c04f00963f12416c6a50f5d0bfe3e5882d05fd53ae0428594a9d301fc2ca54e7827a005600a8220a9cb05e40f254e3847a469aa6dc17b29b6538604181e4a9bf194432e84e6a9bb1a34a1c54db82f61652a6cc7ef11c5535e08a9280a9ab03ec96f54d388e61f32a68c6550cce0acaa67c68b0e4a1e6a26cc4cb09b219a2a66c4fd01ad532e08d8093075e065a3e9c8c50fa5532608d87048fb707b410b406b849608aa034c06900ca01ac0fd880f0fda1f6ca63c125001e02a2093c06900ca004400a8126a98b15940a7545d821e04c2093c0a928ba049aa61c5e508815306268843ca97f024c05b54bd88c652ee3a58570a973027c0c84623883647fc3118440a96f01fc29354a9812203cc06a47a18ef2527c4658851121e1e82a4fc6d90dc2526e8f09483a2960e82a3ec09501fe02da8b5d2f9294215b40a4916aa5db094c10b51bd84aa0852211c6a10a36128428584230f021df420580d108192fd629a857088471a8428d84a10a1619fc976866905c614148de86cf0eda0974243949b0c6e108c8978bf529060e4a897c7ab08152fd6350851b0cfe1284282850b237a1b3c3b6825d25da19a404d94a900ae51f4a50857103d607cc37683930d42146c33f84a10a0a142c8de86cf0eda097424392ed0cd2526c31b842305c60984305912f08160fa43d98379073205d41b083bd196e32e4384878911fe23e445d91750eb21b7439983a117e9108e02b84a128fa0ecc1c9949f0e4e1eac97d8422a9371a8428d84a10a1619fc976866905c6026c28291bd0d9e121c22d8621293603cc0e080d2a92f1cc42bf8558a90f18e48f0547f8fa223a294bc6dd074146f6350851b0942142c28292ed0cfe1b2412c80f7290e52dc94b866904de525c8de87ab0c0a51fa94bc6a10a364a5aa5bc6a10a36128428592ed04b2521c8f282d90f6a102aa5ac0e301c23fa2a42c0ef01ca3b92991c7f102794bb6250851b0d42173c2e692ed0eda097431b84870a094bb637986f90b9e174c375851b0cfe1284a3e86a10d9e4c8c96d805101ee0b6406781c30a0a5284a4292eca9131a84285532389424c8ca44850aa96711ec71a54b182ea0d82a57c5cd0ba213942408440a9131bcc37c85cf094203dc16c948901a647fc04884e4a25f146c25086a1225e141296cce251b7e17cc7205297a52e4b62a56c80f0f9552ae3e588a90c3d529e043808907315276040949ca90b19fc28d86a10f6a1eac1c9948328fe1b3aa41d1ff00ae097424386370e4e52aa897c0570be2128433f851b0d425214a4186cf0c16097424386370b9a142ca53877d0f661eac33483930e4e44bc8ff94ab88460d0c2f7512fa952026c17183930e4e015c22384a128fa15c4a508703225e07ac3978379073205d41b083bd295652b43ac870d190d52b647888c50bea1a545c854ab8e5e1c243ac88f111d623143df85f50c721e1aa54c16f073144be04d877d094251f41f486ed0e0614d497c92fb04de310c5a98cbd225e327aa53c51b0d4219fca4186cf0be25214243825d293e18da854cfed215a16ec85454a5a6b21e22a50d2f90ae1238639a920f11862382a4fc4a10a16173402b947d07260e64393807f02de527ca5094a38dee1c0c2b854a1a9421bc433482e30382464aa50c5710df619a417192fb0815527e1c9872723fe119427285ef005a08448c85483a90a0964a41949d80fe0e62a41c6c9290a17c433f851b0d42520ca3fc25909421df43d5850b05b2521ca4491ff09ca0a54048866901a651fca45c087073147fe24091fea913096402b84a128fa116422a808b02de15c437687030dfe5224a45949b88821392a41c2590a3619fc25086a10a160b64a43948323ca102aa41c5f12905526645d890ca9071bcc3759482a92f19a4168840b235e0c42a4ac1e703f5524e14f8214a923356c19b8daea91f0f14540548da91a0efc1e08a6ea91b2d041e58a9ca91719a42858295290d522602b85cd0bd219a438281eb0a16026c97c54858f6a1db43b487632909521e16c80f70621521628d86a10cfe) (ReplayFast.packedGroup 6 0x2da46b386630e0217342e98de50572461412995b386ba085a8c2c5cd0ba21104043945c9bcb571434586eb0f362da46b6c5cd0ba258326b3c6630b9a1744b0682b6976b05ac0868130976704040b981e4975f570c10b4b97880e1eba5b4d5b3015e1a2c37595c50e0217342e785d30d920c34366830f060e08b45cb81e502da05cc1ae821716d237746f68de51a9237e46ce85472b420cdc5ea4b698e021bac1ae85cd17da2da46d48e411c3636fc6b685db06da2eca5b4cbaf16d22ed46dc836d1acd2ebe3aa91850b0237146ba836d175d2fb65f68d4b066235025f6c333066a367a5b4c5cf17ae2ed45f68b690a8e087c6a14b978ba6173c11686610b9a35fc6c68d871b2e362c8188d7902d200f41248755009a2fa4a4982171a26139419580eb09721f3c6688b97108a087c1c34be99b0235fc38085cd0dd635dc1ad833117d156ce057868b0dd657143cd86590cc617342e78281056e0accad995c32bb235fc6c68d871af605a401e8477048a57743678d8b0c6e03c4243927d009e3622aeec5cd0d8e135c6cb87552bd6318c2188cb0abb305cc07d81e4ab8702141068136ab671a2c33195c5056602bc37587010b9a174c1ae8217010202140f28d7f1b0234fcad983331779538e6ff85bb1c0502be057948b8b9e173412e948b0c6d52c626b80b6815f02bc34586eb2b8a1e6c32c870112761b3c12c829f295952be2e685cf2bb22a2aa56c39329620e62943c243047a366293ad4ad04012f8e01e803b1b412f8623e84791c312f7e0f3927495e317342e78be317be18345f04aed8b9a173cae18ab29277135c3f5c0ff297d04ae0ba945c815f1a2cae286632c1e19842e785d305020ae415b82552bc20d443668307065608b405784e507322af40aa817d2c1204ac6ad8e211c825804aee412bac22577c077847d0b76386c6df8d27009a08f425c91a6815f174c34595c50cc60ae412a85cf2c1e0adc183822d2bc20cac36683510cc217342e882810c2212d4a57844108d6122c05796090256584caef95f502be18543f585bb0b0234946de893f29c51fae2e792d91b7e349c49e94e2815f36046cb8d131a7e362c6bc8d8d006e068407580af009a08f40b192868c2317342e8844282575824b0995df2bea00e40af812b0fd61f9c308861581ce03bc69246118b9a173c3088aed12762bac30a87ce8c235854578893f0c221f3ab0ac60d0c3224f43e455dfabbe2b92b09d60115595846b058d511c3234946de815f08f2039c026823d298f1f343e487d7157f1f9ca634abd8b9a173c6c08d971a2634fc6c58d87034212e455f8abd0c1a2aeab07c17903ca040407d82b6ac1b136c221560b807200f46a75609abf634740cd8d4aabf70674afd5607804601bc05b560586a25782b01c17504b20e62b00ce350b763902699c04d009234caaffc09101ad57f6810822eabf7067c68855f9abf2376411c8dc4abf3091c11e8db0abef364c71ece310b7638f2afacd530b763542af9c17d090a165aaf8c16d0376076aaf7c173026d57b60878134abd717342e78c85190218346414be98bb62fa2af4caa3154e10c455755a98fba030aad3c37b151d46163a785cd0b9e174cad3918503ca021c0428173042e18dcad48bc2abcb579465355e7891256baaf2c60d1949578e2e685cf04ba18dc043839aabc317342e9959cabbf17342e78ae30c1a2b82aeec547158d576e1bd8c02abb32a243068a86abaf176c6c355d58de61bfc2bb55d382fa0e6aae8d5cd1ba9573e027804b1ad15736076927cab971e5c72455c98de61bfc2b855c7892618daae2c7971c89570e558860d155d5706064850aab7f073454755bd9b1e56ee71785bb1c7156e632685a0ab6f17342e98257042d56d6959854cab67361c2a38d8cab6314cc2ce55af8b9a1744220492391521f2a490c9211246022aad6c4d1091210faad5c90b22924f8aacac0412b2956a66d78d5b066a37e2ad3c07700f20792ad2c1cd1619568e694819b1aa956866ce85db1bc9567e07f8526a57b061c0c191e8948f1bcc32c86610dfe173c029805100ae291c2bb850f146a4af450f559d84aa085aacdcd7f1aee0cd469f5599860e102aacbce291c7a15546b85595821e024c8f451858102040407d9184ab2702040f25591893a167aac7c3e90f5d5636391879aa8131c9ca04558b83e20ca2ac4c3632af6561e343915ea98b05c4a62558582e215942428592ab07106c22055818956142a2b4c5690ad61c12abfc24f045d55f6086816b029d55ee0f48212aaf303f48c8506b858e41aaa4bc533292d55de192827b077555d630493730c0555ce2f7825722bd55c60c4814aaadf1a1421c85eeaadb1a3415c505f9d6a417c14290a0aad71d8c3b48704aad319fc29280fb09cd10de33f8523086e1392a83c5810e5a541c2df55679dde3e4c0d79014aacb03d49ad46b98d8a1ae433452378cce09ec91b85acaac7040496f53f9a7f22432a77c25d02f253baab0c2550435557e3a5942eaabb19fc367555b91d21d6a9ccc7370a664e62aacc8a52aaf24449805555a70e1e7aaa9c785239e4bfaaa8c6ab2435553e44e92feaa9b1cc42bf954b8f0a55269ac8756aa8f117ca24953b0aee18249408251005e08aaaa2c13b1f25550e0b78150911b223447c554180fe052aa9fc5350ad954f61039512aa77117c3a5856ca50b)))) (q (q (ReplayFast.packedGroup 6 0x1fbc062800f02790bce04194e885d70bcc32f82eaab1b1a0cac65661a3761c9432b879aa26347a4898841b0e0a0c9401a565f92024a7c2f0565d81ea4c9ab2dc6e70dee0d72b2cc0fb2caf024c8c8565584ce23b288fcf1d223e13bc88c56538d3a1b3a44dc1e12601224e225860d112516163e7889b0b09594621e9621083a1412b27c67b0bd1593633d85eaac97135405c5649810a163aacdc4612b361192a64c11d2991564e0429592ac8f1a142f45645853219a200cc01903f9590e26c80b6ac831214045563f89aa02daa58c0ff296158f63b3876129fd58ee3ef80c4857705ec2cb42b18562195c15d450d8926165a228c50d08a158e62f28636ac6f19ec8af563580524642b19c5fd045d58c60be8398ac5f1234220562d890e1192b15c2132b0e085ab14c4db016d589e07d80b6ac4b03ec8c856238e860e62b10c41b090210f2b0fc749299d587612e808a908f211c3fa561b849e0e42b0cc1b302a1585ea7f814c8fff1ffc0ec5615822a053ab09c09101e602dab08d4a9080257fab07c09311ed57ee0878de8a9a7013ca69401f803e009404555f583da0ca200ec01d0046022a81bd03702610d4e088813086870d4c1a18704957f1f5455f55eb80fe577e0418596abab04cc81bd037022157163a2874308c956ce12e8636868b04cc1a283550e09566e3538604aaf70d3c0974095812a025c33454c3891a530aaa7c24b2af5538e0e0935aa9b303cc8c8486f807e03ec045443389f613fc334441788da105c226843310ca21baa67c6ab0f5d53063848786a95f0f74a6753ef8a02140c33442d385a60b7433452a781fe132c04b80b8a53b00cc22d822ca50f121c2fe92f28f971f2c4238384a4eb00cc10b520d8f2e1ee28bfc02d01ad37a60bb81309b0f020c8bf41ff846e079c0ff400590ce1f3c002844c9a77026c16980d69a1f1224a60408d8f6e0232685c2b3057203f405b4be98bb6339a5f3c1770ee12f8e04c91e897c352447064bdd95da2a025eac52d2a9d2da65b48c47181a0fb458e4b69a53a0fbc1fa8b0095e330f41f78c0295db2fb46ce8ddd066e352247ac0e11a75216e69f81631b191f665f08e2108ea38d21ead287254e36ba100c337292904860b3815f1aa502be079809101a50236ae286630d16023405782b904a60ada057c68b2b8a023404086eb0f36080432c94bf09ae02bc12986ce815f198c18682b2811b1a2c37595c50f36216c09081c7015e023403780710fb252fc26b859707a91f6603880250d161bacae286630e0217342e982b92bba085a1ead5f7148d02362e6868b0dd6571405786630e02174c407808d00fe03f43ec408d8d165714057880f0ba21734375879b10b611041008121038e198c55e82810f06022c0aa808d053e024ca5f959523d2135c084811502fe16342a983d517ba2da45f08df917aa356a1ead4bf09ae0a7c5f187010dd60d6caca88f51bba2fb41ea48f5a97e135caca819d11ea356c23e8d5087ab38346a58dfd1aca37fc124847915e2012c07787bd039a5362046c1550d165714057880f0ba21734375885b088208040908663157a1c042e785d305020ae410b832b06ba043c0b5817723d2023404c83d515ca25fc7068dfd1a3a380c69b8d6508fe092401e80e70eaa01240d487bd0f9e1f7442280c3070e0af41b6822d1b6925fe0cf8d2f1a42349c687847f049225fa572cddd033e346a1eacbe707aa383470187550d9a538c5724abd808600fc15c485b84020484057868b0dd657143cd86630e0217342e9878300ea01f40418087011211ac4078abd17ba1f6615c821728ba0d721eac78307aa216c3ec8aed1a5e039c0544be79bf237b4aef86cd0b7637a25eec7010dd60a0414f80932b2a0d6c8f4810916d223d45ea8df91b3a0cdca574bd582be2fb49fa83d496d31c04375835b1c1a37745f694ae957b203c1408abd1c1a3774124816516d20a7c04994bf2b2a367c8f484db09ae582c5f681151bfa37fc6b285db01de012c93a4b69a8ba582255ec80f033a23d4a2e95fa92ff00f43aa804901c2470a47ac7010b9a1bac140829f297e56541ad8d4109b6135cb058d5b1a9235446a782410662176c0b280ef12fe49d2407c6630e0217342e986eb056e0accaca95b28ea700a409844198f9e1d54422838a840302bc34586eb2b8a198c38085cd0b9e1b2415b82b32b6e095c1ae863700ea5652090c5cd0b9e2af49f7920d015e1a2c37595c516d21e6c9f786630e022af46f2835d25da0ae407e92df1afe34fc0b0959b1aee17442e68d671b0e342c2e782811b2e23d45f495d508f21d4c2ed84b50b5e52bc1008be717aa2f74407858d0b2e201c09085450832154c0b887ef0b4235740a088a106ce4ffa976c5cd0ba64bb29f7c5cd0d161bacae28b69157a379438080af06ba198c2e982b327de085a6f2c1770b2d2af62e885cd0d161bacae28b691ace02bc33187010ba6020c04380891bca2af415b82b3016e085c01495dd82620d7255ec48f0926022404380830b9a174ca7095d52926517455e55d58cc652fc15c4de596d2123c242849308d602242e885cd0d161bacae28d67015e198438085d3096a13946f2835d042e53846c38d892b3635dc20b8d97101f0a0447a85db0402203c21a54e1810e53826f2cb690b1a12145da95d49acf122c2204b698d165714375879b015e) (ReplayFast.packedGroup 6 0x180abbac6ef0dee1dc28c0c73f23015d468ba922b0a5a5d42bb9c05500ae182240bc6670569088611088170fe55dc6044822caedf5dac47f8788aedb111c2fc576b8e660c54a9357698e4e4ec2bb3c1e904595d96342915e90fb21f44318434ae871724ba15763822204d2956c03100664ab2bb0c27904ea00d2bafd4c9031d5d76255922eaeb7047c2a657598e4e10eababc69d2d195d562a4888b11a524264848358aea714d438256ef806610e4b7751b58e1a46d2ba8c5a10c9a0e92b84c70d2e115d063869740ae9f1abc2558668ae9b024c0cb574b8882138aba4c6af0a0946d639891b4ae8f53240cb485f90be1fd2ba2c5a10c92237ab80d5ed1ecd5bfe13697012dfe471c15957438e76237aba0c5c90e5e5bd2b6ac3212da95cfe35287470c095cf62be854cae771de445088a711be495c32583a8aa4f1c34a9356d584de5b52b57c26d083a1a3413685cd278e0844b57441d8b9a1a1c9e3841d2e695ce6021803f056110f63fb843d0bd1513e393944eae6f00b4018818ea81b1cc4a065735a78e502421ec48d08795cce25084e6a8631c9ca18573184525ca2b97c6550d9d467633f919cae5b0cec6f7882eae5758842f557298e964a82146c0a70cee0a32b93c08500fe0c42b92c49709855c8e07e80b8a0133dbc759819b20115c8633b88caae3f096418856b3834240229d2cfb703523c4a7d7cffd2d663eba8aac3d7274913763939154899b133426e8668ae3b1d142b84e69833a067c734571b812a02da72fc19d033e397ab8ccd0b01260ae245bc7d1116d107620e8668ae2f03f405e57158ca219742705713883a110ab88c7430c093ed6788900903523ed28aac68522be45542f4570f841600d28f8c02d23e15c3620096e8ae1717a42f6848108361a1421e57098e6215f43ad57078c1607dc2f4570582ee04cab81c05708ba00d22c9c0890b25446607f96569be7112c88c4def9be637bc3e850c7a1963d9c2a390c6ae030adcb0982eaadff0adcb09943aadfb014c02881c48a7f109429f56fba50215dab7cc4e309ce01148fa56f78062591ab7ac7770a5a2372b79c39906bd5bc6042824f02620d7a8aac20b22a95bbe2f79573042542b646285f8a14f42b47ac8547214d5bb618391daadd719fc35084a125b61414a6c958309c948be357922ea287128433f92db29b2139a327c4990c9e232c92b88a3228557768f3889f8a66227a8dec31f2bba043c8b191bd06b9577618f9513042a021412a95dca56b1a7436792b5254154563739514a74309bc9d056e984ee46ea086c10d02995b9eaa1815102d60d72b72c4a50cfe4932b71c66d0e22177ab70c4ab24995b7e0c6818b0a6a47a49d856dd8a7612bc2d656db894a4792b6cc04300f6010403c919506b14f6624c93d927515b5ea56835aad4300d402b96a0adab081c0fa56d38d025b4613882b2ad9f183496356ab91f2191cb5556cd84da1a0433445a38f4a1e8c32386450db6168ab65c78710465112913c6810956489ab64c02b005e0642b63c02b04de342ab62c0a707963a22b61c09301754e1e9c391e0a88754249279442ad830c5c1e083a2ad7f0dec3998758a8af1e04a2b524d8f0249321a2c175068948de13e9236901f194c4074005809e0012a81c4832a051fb60b087eca81f1cfca0752fb8f024beab5cc7392d7155b6393956cad6f01fca2e53b78e264eda00bc0e5002d051603c8144a8170434a05551d8d2e5472a4fc641293d4cde38b93369213092c48456b586365adab50c6a52d69080611b82008253057409454f1847a53c2311c48d0c45523e1df948ea9030f34a40534f8e5e4d3ab30c1712d4158e612b9638ac670f64b30561181e65842ad4c2512c6552d63a49434a92b08dca4a4437894610daa49c2532925521607294b491c703c4a4245f78e6a17da46ac15711c520963bc88d48603038c18095a910495a76079969ca9b30244a6c56bd82e65172ac1c4812b0557fe07995fead77122cad7482d8e8e20b29e3c727278d4bd624192f4a38f07a48e351c1890247028d9c04323655ae61f7885523a95ade13283ef07415ad63a39574ad6706a47855677864659dab58c19b1eb955b610893c709b655b2b57d4dd099a0ad2a1ec30728795ab692b89050f115aae8ba83a0887718bc21d56a9ac42180ab53c59f2d4b45b48f056a38c7218fca4d44f7859a193427b5623894a49ea0cac25903291fee12796230ff55a862b3814e9073237441c837486ab05d409b835506a5591e21e964708815a7e07f80bcac731234b1c569d812252a435780d2ad371abc9ad5699837a4c9ab4bc04b02ba1f32a0dc21328360852b4ac08901061a8c1885693847a176c0f381fca5fb1c7c2f44d3b81ee035c69d92fcad2309e417392fcad1f1a8436786550a155a3634086cead1704c409b8029003e08348c8568981fa595ab43c0f726b5049e32f86670a1d01a60938068ad0b040c0f25683812652fc8c891e5032d5a0617186689057107421e48039056200ab3fc7450aed59f608192deacf703e406b564b81fe592ab3cc0a1013e19a2b1fc0ff2c7d59de1908034aceb00cc10a406b83d201aab39c41b1a1d59c635084a12cdf19fc334566d831600d29d8c781276159ae33f84a125b659a616980f7232512ee24b84baaccf16043ad86db0a9159962418462acc705cc0ed54e98fba)) (q (ReplayFast.packedGroup 6 0x1d3c35996ff10722ab46018ddf17860e4c1bd81232bda3d7a6efcaad2c6645542d78b4d18ba5b0c0538eba90733264296877718061ccc386874f308632b46ef88390b1a32342be8e1111a2243444888bb11be50341b397089bbf1d3c64c9843195a14b4b7f86b318061ccc4f889ed0e1a0fe45c48aad1bbe4d041de83d90f2e2f0c1c9837b02465cb29a0c67d0ef64cfc37787012fe248cc92e85b29bbf0c4c18a933f07b22f0a41ccc99308632b4b7f86b3180627c44f68839062a2f0cb1983d9307a5ba48dd85b30e962e241308ca70d32483c10f890f121620848fc82cd257e02fc96d8c6e90731d3cc218cad0a5a1ddcb7f86b318061ccc4f889ed0e1a5d04653874b307a2f0c1c9837b1bbe20e4b7a821d11d64a8430596bea47b04ec91e93410b39613e25285af24f55c8624b9720b08b1a6434886971712329c63780d108be12ac8bd55ab87de56ac8f056ffb086613c64c8c3d180632b41f786b324b2242c8a48aad0cfa300c18d83a3077a0f041e28bc3169a52bc2d796ff3089613e61e9843309b14b46018cad0e661c3418d87793097496448688df0c82506299cc70d267161263a5845f2a76611ea6b8576b08b20945c458438f661aca9ffc5a10c9a19248a883a88d671d3c35987b8a1f71dcc46e88df121623fca4346b3b08232346018cab0d663264997888f0e6615f491e88eb0e9e1634b84836b21f51ace9ff8c3d308232346558189162614ac601940f10e223a444787bf18061c34359970906f62f0a9ffcc0306366104646852b19561dcc386882d194e4ffc47f9383155961063a497fcb07f23648b691e6b07b1c941ec942eb07759e40cb54198eee1e7c486941912155bae28d96eaa8ff1c34295947eaf3314acbcc58398126589abbcc8bb110e1c342a897790ead5e5e3e8888311d25e5a284c6a10a361424ac184e0afc71a24bf1583783f20f2c7a258358e6260c2a4dc3f30d32099ca4d5833acf2063ac18c70d0a5615f43e89276b05f45b42ce582d8d325772c15c8df11421682959c54d25661682c14d2db0b711d4629681230e1a0c5c1e087510b4219343249151074d43ee2da90faa3af454cbc685b88d674c7462e84a5155a51949d48789169a32941de827123ae50243599510b04f197c15b58258d020ad2a43d4870f09608e21c8426b04309243f6581f8d020adac0ec60d288d606e34885f8a77f47e43df93bf2265606632383a6b02f240c9fe5313a6261e22af9c5712be615da3a8c3170e1a228445388a5110e20cc92b854d06760e9c3a8864b11a54e0e1e487888ab31cc42be852b112222ec2ac93832369518e1e39462b02b48aca1b48e587862392c09ccab194a4ea447c922b257e46c4637978d18b960468ba83a6ac23489c138877f24661a8c18396ff09625b4c15b961111fa0bbc07f918d06c61884b4656ff860e5bfac07d4092e6a0844364802d016e0ac2c06c4312039602e3379432b013199c25784b1157a00d2c03c7230bd160163a48704aebf1dfc3a4927b0cc212c4baf5803957210c457050c7808a0104863443dae1e10f2c00c3470e095ffe2448504affb1a7c3d757fb8ae24d4c5da90c6aff316e48a957f78a6a06fc2b857f5808601041b057f38d5a4f3aa19c37908621c344358887286649940fb875506b2047c2a8410d82d60432bf8c67d0f3547ce8f991b0afdf1884a2456a98c425aa48af57ed900e07ea43cc66f086219f43bd86a3060e50e4136849529a20adc0fb80a310f250ca45bc66f116e50cabf5c8a523615fa607d94e4afcf1e5c86157e5843e17e2bf1c5af0f35506646f91f928315f86350851b0d9d1b963ba86e4afbf4eac46c57dd81a24b6a284c51b0a125cca484c3e31211543ea8788f8afb72b9c9d48ae0afb31efc3c457d78efe1a8c8cf4f498f2e3d22bead16d25fd5f4e42797d28dcb527c37288df24ae5f4e4869528ae83483cba0890aa93f192ca4f56ad838a026406b48e5ad5a2392919c6a324655b3635196ccafa3122c2cb57cf8ae215bc29b8462af9b093418857618ae215bc37d86ff0a7214dc02b976097630c5c5d857cb831a062c8f457c9acf25d7abe3c77d0d5a467abe2c5ad0dea1ebabe1d52711fd5f061d88668af7f136415b51438a36450abdec6210d9d5eee3a4921aaec35d8433457338cfe146cb9952318d3e146c918578d8a365e32bdcc51b2f6f128427257b589121112bd9d31f257d4cae995813eaf63101ca675747acf25d1abd7d49d29c955d6b819574af5b137c15b556d84e255b2aefd2df02f6577abd5c3db27695ea698f9436af4f118c2b757a588064cfaa8fc7332a3d5e8e3528602a8ff1cc4a3f91b4a8731a2c0469438af431d245cb489d8a2622748d8570f808a010c2f7443dae1e10f2bcfc7490ad945be8b791b0972f1ab45cb53378a5a4cda6f7c3151bdd5cf6295973caf3b1d54806500f8862403abcdc1e90569548e93284312a45456e33d86cf22b617a2bccc57d2f2f46d4bcad7790a915e4e3518410af23081c15a578f8df61bfcb38578d89421a8433f850525b6560cbc684e48a135364284578d816202cc069578b812a02eabc4c0eb298d5e1e8e793a8a3030c6c3899180af0b11fc2c25783acee1c12ba1c52b2e8546062959180af031d145fa577f8d0a1392bbec5db0869542e376950aaef71abc28557798c1610a48af57778e86) (q (ReplayFast.packedGroup 6 0x601c08f820b06ba0c8c4ab513ba2762aaa4abc6830b9a1dec1f7831b0b5e255c13283a892af0fbc18d8957168644fc5a29395284d4c0e6ef890b229245a65539851168d44ee1f7831b30a24c0c5a54e119bbe242c8a48e1114de5b0459a4e11a91e5ad26efd813121645248fc95ab07de1d3c18d868b1c221c1c36a870b0e1a1c3c3cd8c81177a377c63e85af31225274c074e11a2d2620418d873307de243441d985d1176243c46295ab0ef21074c2592950b02182c3ad837f06fa44ec70889e31556171c306861711be3274298852b19165124b948c6d043a4caa89dd1690e66620448688bb083a4a5430594090b021d6c3a798130e4a24443e195ab06361de4bf193e32f32171cc05860d11be3184295869d22765feabcccc5f227e31c42559853277e2e2a9f1caaf30162a8a8b4d8810d66620418d873307de243441d985d11761de494a85810c161d6c1bf837d06f62a044b69169178a171c306861711be5e645e385310a565ca4a24821d17764cae1bb97d503a6073499551699502612c5e08733121a1604c09868b12221f0c48591492b560fbc39197792fc62ee49f1819d22d24efc5dd8b670956614ac40c31b0e660fbcc40930318f96206c098aa72d822ef4392890d2b560fbc18d8c7f2fc6315cc46837931223204337988118d212acc2993bf17056246108980f2e6a0d6403f988f806204c2c46c8bb10761ccc1ba875b0eb208742bf860b18f65024b948c81269e320ab60c3ef2d81384664d94090c1618843648c9d1c224b1c5c3588b84de08aac44c41b087d621e8a491f91bbd621618386ceb107182c94a57218d2e5c82c40c90f10ee130428989110f86242c8a485c1033e0e8ac3bc77f0b9e1aa48cf54338cde50ca278c51309e15ef634e97bcb0e71a74310915f09a21b3aa9cc6cf09c2182ca9c548791d623a43df81e1290d50ce45d9432a84f1a84a13585d809a012c1bb5857ac26142ab60c90b22925b02463c809118d612e399870d309550ce2c094330eb55afe38796bea607459c981584b86361de4296984ab0a71decc3b57d58d2e541a9ffc7790e1a14b49ff56a7afaa5d52981c3a90c8e1934b53514b88be5bd22d1d3032296168ac26c26d0d460c1c1765845a4ae244c42988a50a6651448f055ab877a1cccad5864723aa495c4899258b0271e74c3f57fb961231644e689cb30aa3182bccc70d0e660c6c3bc883311be14ac554973b177d5da622f8576aeab1a5c8f0573b8e1a0c6cc39565586360fbcb5187872e7661eaa4fc26d05dd4fa63a586a90c090a8614882a10cd11f4e2e487d3258d189e313874b0d3a115c30153c38b8e10c4baa53bf8d325952785c0c11e15407629a877f0e96507cc29856c93db030478b46b3883a300a284c70d2f3110f61388310883b107435983ad0a121ecc21e8c99195a14b439986b307d260bc3d14879a3f21672284c43d19321074359870d0e9e32ac3dc840508061eb43d58b13155a5b242da93bf111e4fa4646901d0a124f0c62e450993e227b433f850910f2329280ec74f17860e4c1bd83cf217921e62e687812ed259e497c45098cfe32ac2ea93a9302623e4284922b257e31ba21ec43d0f66107421e81890cfa107455689f113da1acc38684110d465b9462e901d178621e4652854f2b1921e643c87c11699407633e87252fe2153e20886a30b52493221ec41d13e227b439986b30e1a1d3c65587b9080a1eb43d5818d03165b9455681df18ba16e4339931d2dba23fc4438833117661745e1843d194a110ca19854f2e121d6c2948c8d0af25fea21ec67b0e4e10f22a7c5d50862110c2a7901d033a438a20ed49f0f661072a4fccab187a1acc1f4870d155a0f249c188f922ea4f8a20ecc3d0d661034205987f083a0ef465687330d660fa4386984d293e32645e183dd155a61145a6441db0fe1dec65687330d660fa4386984d0d463264bb59881155a61145a6826d083a615c5e1584586366112c40c6b32ed6317418d873307d21c346528aad10f22d34c22c3c504ca1b94b5c852b308a3232c3fc74f0f7161f61e48aacb0f75a8c9c350fb8a5a43eab9dc8f90c8e45d48ea4509894214229ffd73b27fd61563bf9855283d6176386985cb0df1c9cc37975f0d0a16e2c3cd257120a4e0ac3bc6af2871507e2e7941eb0eb08449e384db056154963549524b0e70dec09183c1067561c618d87330e1a14ac46f884f104961be3bf85cf283e59e4191818ea7d31ccc2be93e8b0db045c0a9572b8e965bd4310972aaa1f212c1d05255878e212c92a50fba1f618ec320950f0f0961ae32e82eeb0d320cc19c58678e4e5e5ac32c69d0ab16056c0a88f8ae7b1c34b9e58638c9248ac899586184b246e2c2fc31f06c2043ca8953f38b8e4fcc9d4585d86f60c541e79416b0b71164213585986d6433ab95d2a100d65caabcbc57d0e1a5e5ac2bc3c1293d6156b7a9853864211748bb541f8a6a507abb5c4a50b5e5f8c37685aca93f0dec1f7831b0e5a1de4be9949f2ed561461e296b4b0930994b5c5843843e213c41d8374b07b120c2935741805e063ab96c1710a19031e04080c7268d5bfe29a9848adeb1d2c29a85770ada180cadcc1470a1954461e49180a81b038c93e5341a31a0bb2708c26d2a21377eadc83a8907309941e39463249e0e82359c8392dfe300c3599843195a0fec0c48b128d67) (ReplayFast.packedGroup 6 0xc6c41293f30f0609a43a7841d0b1a160441c84358b9218ec2e58e370f0a16e447f84b5110e22ec2a492950eb611e41be843510d222a430d48398e1a1de49f988df11fe4e0c3c2866b1552619c55748258a1209a43a7882510720e4c20e858d0b0237ac1bd90109073209428482690e9e10742c6858110721ecc28448258ef21ccc18d870d11ba23ac28489090eb60dec41290118f662f2a412c7790e660c6c20e90110a121ecc4128cb2a0231de4399831b0e1a2374475850912121d5c30690110f661de4399831b0e1a2374447940f19722c6c416840730e22e42808c50904d2403e3d98c9494130b54be649098b021aca412c67b104920e634f877d0b8e172471b8cb3197219ec39387470c425aa4bd186050bd25d648159873236e0b3c035450984d2255c284852b192d142628482690e1a255c399831b0ef2325c55b8c670afa54acad58bcd0cf61c9cbcb85c90c76192465d86212812457c5ab8429014e15249bc84c28a13242441c867f0e1a255c399831b0ef22adca958bcd141233049f993830a1232d2504c9572f2a328c41c8ab72a562f34399831b0ef21c942d797e3295e0ef45ab841d04ca5eb442783a6921309a44ab8c96907309a44ab857d192d115e22b88fe904b1c9c3ddc5810e1a2374b60452f809e012c2ae450991fe1c9c22bc88711761422134d3ff201e1d2429a877f0e1a1ccc3a7831b073a09a43c1869f279e10741f485811072529429785cf2ee61eec20496f508ae11740df85712be6165c03c817722ee2094484919d0b7249ec32a972b155e2e2c62f86732629242613781eb07c60d6459a4825863619b49d4937f11f20f248ba882514f51eee3a793ff201e0c6c3998269083a1c342c094a50a5e452c2e7869f279e0fa441c87830e9214d43bf839d2f421eec4848681060e61dcb3c818f005e04542b8857726ea165c03f93270a4e466cad4968c92132cd4c378b4e8f7720e438685d50cda4ea49bf88ff077a0f2445d8a6f15021d6cc3b93e28a5f1a7c9e783e90f061d2429a877f0e1a1d3c1ce852f081206fc0e081870ae215dc242859700ae01e495e87bb141216e48ce890904c22a04c3c83a8941349ec8a992f292131dfc1ce919d25b609848e08463075200cc92b827f120a4f1c9c18aae8f771c34336853126fe0f2455845df8cda4ea4298890118c24044639452f8d3e4f3c1f488390efe1c342978ab114de2a0429883072d5e2aba298d359275114be1e4937d270509ae0e680c11ddd09a6c2593ff201e1d2429a87330e9e0c6c1ce869f0f664f3c20e8a071416281450483e90b0254ac5e582691972173c8a58c7704d65e84b7a9855037e2e4422b86ef0e4e15c4af98267104a1a6c659859710a2213c0aa8177104222ec94a860b0c32185cb94821d12120b241668281281909ae3bf81df259216fc81c88ad0b7245249ca919c84d34ffc80787490f661a7c9e785350e660e741348409172206fc10f88250d2a15dc4288447215909a69ff900f0f6610742c0952b17961ccc1ce97a104d231942dc88b52ebe1c9c6594269a7fe403c3a487b32f424b240ef8b1b083a1604a958bcb0d3e4f3c1f4877f073a19fc1348cb30b9a1c9cbe442698b921604a958a09140a1dfc386873306361de4306929511e223ac94f914911ba5cec1d485310a5e0f14130863f04d609a45aa919d0bbe1eec1838d7b047e5fb2b87c6832e1d617603d8043008201e41cc8358b097403c3d98ab4b02703ac937500fa01e61fa25dc4310975603e31085eaa02310c480857359202404643b84baa01f4ffc4ab980f302610742c0952b201e0e7458e840d03be2f341f681cd20265cdc2d787972e6a40041e28b56a01f603c4ab93ff083a1604c09839d163a10340ef8cb507da073480990112e6e16bc6b3900f18cd604ec07873312ae4ffc20e85812a56604cc278c670cfa2f34c2e8621309632eac2ed409300e2d5c0fb8265078a4514c28c819117345d445c584b8efe1ccc30586b10d8e1b2494a88f110ee23149638b932eba5abc63c924716ad604ec278c670e9e283c5098cb5179a1c9445a8cbb0d3a615245ac60d267222d494a580f92ae2ada8a5c6a722954d6630693588977144c25d57d3b10650229ffc70d2fa64ffc55587b319420f249c188f922ea5cec45e8b112f422e1abfdd24f11794ffe39997d30d3e1d2418d958f27fd5cee18d83ed074554ae386873306f65ceca95875aafa7255c65197958a5a1c344ab873306361de455b93ff07da0fac58e8b932f2a330420e97ad11424afc8d88c792fba319abd6c70d2d6a237c2e38cb4af3319f4351877b011a52bc183826d07ba5eb2bcac52d0ef24e0c47f88f930c6237a9acd359252922369d4888d2d9d4d9e9b39294ad6b1a0c39185810e1a221c45d96b4aed30dec5b354a58e660dec1e194a50eb522f618d88bcad831f4447588832d6b5e5494a55ab996a4f0c633543384ce0e82995c56f09065f3a981c74b2ed145a618382ee92af255c92c514ba2965bfa89dc83b2fa5384694987849bbf0c1cb4649579bbe242c8a489570e1a45a24abd303302638443928ddf1216452448688bb2b561ccc20e97f1309616043ad913b0b5e255c9f19851168650cc5a749578e66242c8a48ddf26061074c25913b121a22ec2c0875b06f24a5430598131c221c94ad597f112221f0c341970f2ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x1acc43181ce90fb4e0c55748638e4e5a9242ec5bf0b7a059407787ca839f073c402c58119661c9c39286eb187e1a7c92885bf193622b43df936f2a0a317cb6d926a839f1c9c0e78c3f0e4e326c0c4880490b31c9c61f87270dce1a7c90d8805962a0734557449f8d3e486a0e7c52d0b0232cc1958707278a4cbc456930d01de201499081cf093e4f14296943f282244dc1e988a110b2221c3f488630a9a1524092847529f1127e29688ff11f2221c915854925fe44cc23a8517093e21f2402d8150a5a50fca0891371142221c2a6819d02be07541e9885d10095b8e33f9232ad831c9cb528c3e96fb1c9cb608b8a94fb2df49c18a7cad835b04b7a96e2ae03208ca1f56f58e0e32cc39787270dd630b49c586910f3e242c3df936f28225bbe5a78c9b2fae317a616c0bb18595b8e3938caead831c9c3738b8b180a09a4a1a8c3ead4b09a460251d7a2a616e48eb96eaac3b5b942dc4cb38e4e1c9465955b58d2e1e7a9bdd6a511b1351e24e8d46953f2a7c1348a929247144c24b937a8c3b248c30e5521a36254849bc539b8e261604396939aab57163489254e78d561412a52c0992649505e2829317890a1192937c099031d46b63a28770a2f719cc36d86d1262e4c12807d1e3289a1e8c45286db260939f629993209bdf02640cc4deb892258726a3c6972bb9342e289916097bf1cb43cf48f1a57e048c29695b491bb07cc19448cf84ea4f3245fc3150e36237241bc17b011612142478506906b14e40cb4831805600bc0cb482f81a212ac8bb845922f52056367867d0f711f0635386e70dd218148d682cf849a07bc167822a8f331d043d74237846e2f7a3aec7f1102a539a341c08f0185153e151968886fb1c14a6485a7032d0cf60a8814b0e8a53fa0cac48b008a014407b8194823f128428d84e08177511c3998c47294a3304644879906fa02ec8078bcd062a047cbb58c66823f2adc386867d024612d408f8723031a32d43e08b5704e2342c0fb833d106a4de208fc82f0e1a1d6c47588851062154419e8429086207dc2f78cb4817732241be94a51982511c6238799106e32b42c08ab70e4a5f8c633831f031a284c50787330312062cc2f85a9163a077c8f481f7039a047c65a868304222d5c05d854f2466029c73c83f71725047e386843126f222fc94f888b11e215242a8852b023e325c1ae937d06f21d7465d483799122adc39297e318ce5634a578cb52d8646f45ab84310066029c2218ebc86fb1e64a528cc106fa20dc438c7252fe120de1be8ab719121d3c1c9900f179a048cb80437d956e322465187770e661d3c41b8c970afa0df41c9900f179a0c5409198311a8e51dc6f5437d994620dc64b8def294a33043929447188e0c7c644857d0f3228445068733195a222446791b506f20dfc1be835d023e5cf44418887245621c445792bf292e16f42df847301de49ba444c8eb23f250da41bcca30f32322455b94a51982511c62387810e661d3c41b811f02462f3418f872506c20d740fb8379293a09541cc93d702fa5b0465a941726f2319c6568e7d0b02067444497b31b1a09c4ad55417a53e23c4a0b56c1823e322455b8123179a1c9418f83610422222473eccad0b0243ba444cab70342067465685812cae39f241bcca30e6620dc44588f31112505e64488cf8e1a233c6564889911623cc441922b111223146448ca30a5a1e6455b9447188e1ccc8078def18ce32b42c092bf252a4c8463c860b163a1a84250851b28925c3465d8b930a0a087c34a976c9bdf12d42d94837991214b4386854d105f1604656479999121c3455b94a51982511c62387810e661d3c1de83d90726403c5e683150246505c417883711165b0465187770a5a1f44b9e8def0b9217146a38c970f3232ec3a59762ad830ef46449447188e529466083d9179a1c3455b900f062a505c41b87f902460f6c5ab96c118ce029c0d256c1a94a33042d78c89288e311c1ec8bcd156e403c091874f07265c02b59c21f19754d763bb93070a664d72b57c6b7012937be399874f0726403c6f78bccad5361a447f53b984ee4ee2af9c53325fd56aeb388c78ab535b8c94993a8aa5702eca6c969f012e142aa52c78330fd517e27396892a71511e4ab8269191150e624c88ca8b470fd42d1541f8ce26072919c78124654e0e3899382a81b11e4bbe519f8efe467a9ffc19b2d654f8e34296eea79b1dfcba7519d8efe467200bc46f002d05160388144a75f19ecbde53958e6e5d529bec77f283d4de638b945ea6eb1cd4c0d53598cfe5ee2969c77b2871499638b9264a4ab19c4a2344eb809a13aa8f7c78123dd25fe0b2897ea3371c3c9d7513180ae44c2337c66f097542b69699038a0230c6cc2188bca01f0dec5e648a78e8e5e8a434d4d923fe5ee22e5c8a1114e237c92b864b074d10d628d8504883b19d492a42698b9610d42958269083a2efa2e5c5cb086a1b7c386877906f60f0cbb7450980d65c2a20ec5cb0f0610d4295850904d21c34399839d15524e0c1e488ff11f222ec8ba88bd2e762e1458786ad080e20b43d78c910dce1bdc20e8581252a14c43ad860b191e0de4a04867b07c64f34bbc482583de08ca2e5c269086a14ac8078508886b09a438687330e9e0c6c3bc88250f064fcc2e5841d0b1a1604a5284350e1a1de446f88ff27062a0241cc3c31501172e38687330ef2) (ReplayFast.packedGroup 6 0x21dc298866d29f21c8437586e72f465b9435697a1286a5fccbd6873304d2310494a914b0c1630d495084bb05be467461957ad839e170420e86b32b7f51cc48187c312122c04adf85beadcb2daca7c81cf0b82107435987070dce09a45bb97fd12c625841d6869f2dca599c5bf57a3af2e5e8cbd64b7984d22de2bd9c1cf2d4e1702bd6c1cf0b825a9c2e0841d180209a461d57a3a9f21b9ca1a81cf0b825a9c5c357978e4a2e44a7c85c1083a1c94373943505fb31141348c0a83f708fc17e882910161f3400581faa62b013411b4b7d84ce4c545be4617885e185c2ee5795a4d62882b33d47311fe22ec44384313016599ab60cb230a622c82b53d815275117065fe85c1186e5a9c0e7866d0e0e0c6cb60826707d65e5455356c1ad8253e43738b9717055e561e4950ead83170461b96a7039e19b4383831b161a0fb4b60937ea8bf493c96245f58e62112c34985f48b831c9464385c129f210740e787250dda1bac3738c7f286a5ff45c1869f03124ea45868bfd1202223443d8c83076e46742dc855d103613d463445c1a9f21a7c3928c7d2d4e073c37385b5275223e491585c12aa25eec63495f318f517060e78c7f2752240c3e188f92456240494f94f90d3e2a9c33687070dd62c340e6859f27b2170424a8c570a22479433f945ea4c31cc493049078182241c95f578d890e118aa1ec68128794f4e0e691b527a65182298c72f0a615d3e0f5827ea4cb5d3c932576f87922ada638cc7122a94da63989368acbb06d4b2e558f8176303293fc26917f1157662b855d083a2fe41348c328abb1c94632958f0aba319a657c6ed0dce32ba2aecc57083a073c416840524fe31645848bf9027614ac398857d2752240447f929f112222ecbb7855d2f0f182c22388a6a4ff107462b882d0806101439086ed2e5a2c2462a8aa316fe030435981df039a49fabbec1cd27255de6353845f260606f4287576fa4ca46d462c576da33a07bc8bb572b87e65caab96d4492a765cb4981575f8afa4ede218936f270a4eda2fac60d0be95d563928c94ae9f4a4c9b7573d8e4a3282b9dd21918015cae1fc8bf0ae17078490c4c4b9896255c60b56fb8d42141243fcc2f30ca307a28bc87f0a2d4e36915938cab6b4afc8b6d16d2b695bd63928c0aaddf116428256c187922a9ab53c725190d5a9634c9506acab43fc0d68f1eab1f1e74a7cc72129f1551e34c879e883b1c8420e94f98e4a1ee2a43c73715a951ce3369504a86f15eca39542d878e59529f6c3f30f494e7e84f8f11058242029c1c193297e09c415b529781fa52fa659c3f5074929f6452944c946f1e943d18647252d215e2a38f6a883b4e7c34f81cf14fa19b439087070dce107458c8c090f5e2e5c18d83e9171e099c42b441d8e4230243908ca9034e29f46429383273e0e7434f81cf0b8e1c9c39287070dd61ba451b841d19262d4c9e784092d9a5f1cb898c630b7232ca9c1d3830e42327a9cfd3830d3e1c8439286ed0dce4fb464f8a0313fe50b49cf8c74a85b1b9c9f687210d3e4e0c64f921b163232a44ff8a030e4a50b49e78ab303be0734b0e9038a85b1b9c34f93ed27061c8464f921b190a32a40e7858d192615eca16892318c550b62768b1919521bac33f84a5233a48cc55981df274e2e3c0e680c11dd54fb63908c42a73f533cb0e881aa7071c8453e81cf2f0e50dc64253218d3e563a95ad333257d49fe99d8eeea4d75e34b7551d78e4e1c948eb52358852475629591d4a42748d482c51d58af61522406c80d1089454637686e72df615b289bc775063645448ea4cb3886244525d1c73918112e5639b938a96671ce4b534a378a5615ec51b4a7d8e421c9465e4a378ef20c6c09d873f27d928862dc881a90af543c1e48ab2909314b4aa941cf8e421c9c0e78cb0900b1ce4b2a42c98d4646720e7c1cf0e4e32020e7c2c9100a1cb4659938b039e1c9c38386eb0d3a21249b7941110ae2e8c5ca8b332db629f242bccb3100a2124383941126de1c9c396938b0dd65bba424c8050e5a32cc9c5872719361c1c402872d19661acc2c088ff11761d6c94a8249110e317c48187c311f207840e787270d3a17c439086e727361e7c2de855902ca1a5c077847d0c3623240368a21229628da164ccb3100a1acc34c872d1092478448587bf2a0a19ac31f943f0e0e504448887c3121a221c48788210b02521c3ad92950492182c0e7832b0dce215c13492b52542144410e85c305920594076913690af1c1c62f82490c160cac37392b52542144410e85c305920b340b280ed06060124413927d10ae11e41e9819d0aa1212640286990d661604659872d039e17c4195870707f24e6c3cf9391121a16f445d92950eb6092423e81650c360e144648848900b201435951a391f61e22616d4490d8e4e7a42cd4492a7656e49814805ad8230b41ce8859185a0e744024c2d8e4e30b2657c6a72a8d31c61db924d2e32081c8fb4b7d8b0223fc47c8887117645d41d486e30dba0c742a6929530421d6a483c8a310f650b20e7c1cf0d6521f634c826707e60f244839382839f073c3938cb516fa1c9c6598caf0d2a1cbc6388c3f07e6478448587bf10f931c63938b7d195e31c41fc8c0498e31cbc659938b0e0e1c9c39286eb24262abc64d926b244e31c40c497d5039a2c5289bd27f2345317e01c803d0aa1218e22c8576839f)) (q (ReplayFast.packedGroup 6 0x10c475648b58e5e22d2343c68704125b1aa07c05300ae15da9f9d1e90efe073c382853b2a7a00d24ebc9d713b6022a9e9c0b7017a1a0404a53c380ae59029d5c68b0f353dd686e8eb903423dd29cbc71727854e4e0df94d6a71314d425597792dfd4de68718f6f0a8e43b29bbd1c10add370e2e982331b854dc634c8cc4a3030fbc8c05367aa6e23e29b1c19b1d5548962999845310e0ea4485864723c1479e47c922b2609475e90788c30bed47363109806a2a3120c232514b839e1dfc33084b12f051b9629587370dc9404639e90109d2314b49cb484b91f21e2a262c84b074d12f6262863d0979337e2e785cd0c6d334eb8588f8999b4dbc9499378998b473466286d7290533168f086d12399330e39c9528995f0f1c33a826510a6240c3c386d7074d31c612b821498bf025405a4b7d9e1a40040d48fb0965f0d6c12794ac9647073c1b0835d04aa4f5a483c21f1d21224e0f0922b0a6651448f3487f8e6a555243cc4af084d217638d8123067d1fa633993708f830f5c18f943102564cd2393c09300691c969d5859e8ab70f5c2ad47218efe5d4a349c6e30db60fcc42a92248c335a8cc3d96ab0f0d185e01980890881181e0e7804300820d7a28ec51d2b8118160e7831f2fea557a2efc1cf00f6010c02080792de51706582857d84d22c022aec1cf06b60d541b0455b839e0c7cbfa8c708ab3092cb7845098e8e1a9428488a68a5f188430385098a12181222ed24f286510761e49750839f073c2e0852f2d4e14bc20e85c108ba15f429587310e0e15643ab887911d515662e0852f083a53e40e7845d26ee157437387250d3e156463b851b0cfe182c30686cf0f8232e22acc57d0a564afc30b88a10ab232e2297c5df0d261c94376852f1442156a2aec72518c9156e297841d0b8211742be8731039e1c94383855b0aba4edc66185310d65157666f8cc50c1a54bc99c455b883a170422e857d0e6253e40e786e70d4a4e242ae452f883a170422e855b29f2073c39387250dd61b9c39086b30a5e1a943f48b230ab222bc30c47e98d4a51cc2ac88fe8a5f10742e086b308ba073c383832b0a5e117420e85c129f21acc39281cf0dd61c9c2ad87212d82337c30693d31585186630c8ac28e4349acbe396ea8d271c842f881cf083a170422e857d2e7a4edc66685df18da19b4a7c87310e4e1c94383869309421c1c3ab860b114e19fc28d95830b6a1382390c725193a32840e7866d0e0e107422e87310b8215f4306954a8d2723ac3df87848bbf10742e0845d039e1c1c19585df083a170422e857d0ab6073c39287070dce17d43498b2f30ca22bc2ad8725083a1704359845d25924e4a349c45d083a170438381cf0afa17d439286e70e4222bc349855b0e4a4b22390c52b0aa62244a07887e8d2710742e086b30e4211742a9858d0afa156c39286192442077c54c813b1f1d18660e694608c2f1a4c449401b8fd2006c02e81248ab7156c22e85c1083a073c19587070bbf14bc359455b8dce1c9420e94f90b82177c22e857d039e1c1c2ad82fd0d4a486a2efd55105f9156e65c85f518ed14be29587310afa1dcc336947327e6240447f8903253e221c44888bb0f86185c62f852f0ab646d4b84861906ce217227bcc4104d2301a25dc269186911762e094f9083a073c39087070dda1bac37397550d66242448394730a62240447f88f910ee22ec9158b7d0e6609a43ab860b0976127c62086a52ee621648eb860508ba26c461a866f257e1574bb68c3a897713dcbaa94f90976129493d914b057a1c9437786e72ffa10241d6818b2db2454402b87ad2c3912eebaa84f7039e10742e089070d662df41349473120221dc336914b057a177c657855d19a612ec61a4cd38e0e073c20e85c10d66241c2ef855d2cce53e41d6882c8bbf073c20e85c1120e1acc5be82690e6614c46208cd30bbd13de9b1841d039e1704359890728e6240443b85310cda5d548a582bd09ee333425d8c6d195e3272666c55d199913de9b1841d039e1704359890728e623fc45d870712122df439987570c1614c48a594f90dce4d9c636890110f620845888c9d07ee229c9508447043a13da9b3d14b057a1c9c9354b7d96fa073c20e85c10d6656fc4835363839e1704b53890696fb073c20e85c10d66241ca39866d229653e419587070dce127c34f87af07d22df45f851d7aeaa53e439086ed0dce229c2bb95b92f3d10d62508434920f241cb7a4cd38dce53e4baa849f22960af48eb4907a9f21b9c483849f2f29241e0e7841d0b82452c3598cd30e4a241c17e4cfd8d3e10249e74cd38e6618349b396ce920f334cbcb841d0b822424baa914b29f2073c39387250e0e1bac65c86a5120e4f3c96481df076e062c8ce91510b721574ac1980c920f2c6c3998ca1257e241c450844711764d8c4534cd3883a1704484975522960af40e787270e4a32bc93591d719a64cdc67e57978e4a31dabcac5c1083a1c9417e5755883a2ffc39986e729f25d548a582bd0b82073c39387250dda4ea4446890111fe208443d88bb2f2e5e8c359929519222c3c30583f7114e4a84223821d09ee5e5463544f78d36030427b57a399165eccbaa57978dce53e424f85c1083a5b96bcb8c38a297170420e914b2dca5e5e1348bfeadcb452ca7c86e7187250d45c2514b839e5e5c2e0841d0d6651cc47f88bb1202) (q (ReplayFast.packedGroup 6 0x37f43078771112e5aec0b295a09b4308dc2e685cf1bc2372c124816501da32ec65a8a0d1422368270bcd651981385607a96629bfb198c32c85cf231a0bbc17681c1081937ee02085d30ba2026408780349b730eb41f04db78cb2198c1768d371c2936a6132950e9b47352c5c94d6986da35826b2c7b72f8d34de2e785d31497094411749879a96292c6b489871bf52fae5e696d91969261e11b87010dd6261c6b28beb06ba2fb60df940a8ffb1ff40ea4beb97da2f324c3cbed046e377438085cd0b9e174c375804b06da056c6da822f04660b948c5918d046a094469b8dc906b63834071898717d63686307889697db08dc2e785d306562fb46da822f231a021409b8aec97db08dc6ee832b0b9a174c1b68d65022a3684042816b042e2fb26d0c1bf029535a66b48d89011a2f345ab83cb156d36265e68cc1079e2ada6b4cd4b046e1c042e685d30dd60d6c1ae8b931ad231c4bc1943c9ad308dc38086eb06ba1bccbe382370dd657ec3b84d4f9abe35d42f98d689a97173c2e982bd0466352c20597bd1b6d352e2e785d3057a08cc5098a0f2d665f342088db695cb37746bf819d15ca56546a44d21810e02241c84ccb8b9a560a519c17907220204a724237846e5aec11b85cd2b0628ca5cfcb9f08fe11f47164b9fa9663902519ca331497173c65d4a33846e2b04a4592d9173e28ccaf38d20946711c40278ac1291628cc1ea82370b9a1744ad78443096a292ca708cca9497059c2dd80ef149649c2691c5cd0ba256b2690ce350be636f2678c179237d332e6bc85f31b2d306625a8442973f2b04a458a3307aa08dc2e685d11c5636ec6d1847f009a00ecad784430106122425a8e231c4e136c69180eb29ca49cc6c44a4f810e56ba519c2550ba6173410a808d03ee08dc2148a331982231e33687112cbe4ea211bc8c7046e0d34af042378b9a08dc65a49ad82fa1dbc1cc4237846e2b046cc85cf149e26b42f98cba9583173c2e9957e949f293c11b85cf0ba238742dc8ac10906146c2314ac1a916231c32c86610ca61b3c2a784e4949f231c11b87971c3926b670b85db1b45231e4d6812f135a5814be387b70e9e08dca4585cf0ba60cac1c6822f07aa5ee46fe8d9f1b6a11e42ed81ff118e187a4d6c9ad046e1c042e686eb149e0d846448d4b196a2b046d08d4f066e2f32560c5db1b52151c6a04a4f935a08dca4586610b9a194c2e785d3231a578412a832b042a293c3669493060e1f642728ac119e230645cf8ccb043e5ecc6de4ac18cc2194c27285cf1a422b04bde8d429583352c140960b03422b046dc8e1b1c32013411e81632f112b062e68ac09a43348469385471a21293ebe385d30b9a095410a95e1071e010ca4586590cc6194c36782b701fe284c04580932ef128ce2e68cb4846f08dc4d6c76f12d305f41cc80890b2d08dea458e211c8225a411b8087135a557c52749ad92d208dc04383912916390471089ad14660d445274a33a916173c2e9822f1b8a198c32982b3060e5ef24d6d48b1c1a25a411b808700ea1c042e685d3042a36bc8ca8b57051256546974969a916198c329825504b236bc6ec89691c1a0acc1418b5692d3522c7208e2129165eb4abd8d5a846f522c7108e4108ee00f42e785d3045e371402689ad050225a48b495cb0722557c195834d1ab636bc0b18547046e28cc06e808aab97522c0ba8a4ea2d3173c2e9822f291637144b48e0d22d205e40ba8d971ab606742a38acea2d3572c1c849698cb2198c2e7805122d225a2ae5c6530cc62af432c808b061e5a34b7f82b2935b26b4a4595cb02ea557c1c88e0d2ede17342e986eb2379572ea458e411c42293ebd68d5a935b522c38085cd0ba61bac04687b7042a572ca564969935a293c10f8968afdb575c6cb57cd830206148f457c7ab1e32fabded6b31725522e3b6948aaedf311cbb78cc0af73198c3298cc12f062adc15c83d116ad352e7018dfd0a8e352a6a2cd451ba55ece6dc84b91a2d5aceb598c0caf5b151c64457a3988e0fac606579782065392577c01d23212b065778acf08622b02bcac49304b7096c66f56a78b9a174cb53578d9af60a0c6c0578394265652bbcc0830a4602dabbbc6590ca65db63b686ce9bff34746fe84b91bfd5d5610a834d056d21ae43588ff229d4aa638085cd0dd60d6c65a92a919815d4e03d807706215d46041808119bd5cf637986eb0d8e1dc2b85c24501da0c0ab7fc0430cc6194c15b820d01fe022ab7accad156e2c740e685c2a553198c32982b3179a4aa45ab4dcd9b36176c6e644d589aa10fa6cccd990bb636e2b79ce030eaa3772954c3cd2551575eaeb8d769c230cd46d445dd9c221772b78ce231c2e12e46914d459a8a151c6e656d983f22d5ab60c5cf0ba25e32b55c5cd0ba60a74b53c253042938766d585db1c39599e33085cd0ca61744244965189ce110a5f1c11517c533b66768ca8ac832bdc5f7812319e550be0e797f5285d33b63598ceca6eb0404b8f48c3a492230c9ba55bf8d6632a2490c3cd07a22482246c48d2ca1556e396870d12124e34aad55b992121d6aaafc34f072154f63198635011554be5a080a7153954a68918f1f09de446aa8ec7490a6a503aa7cc07100ea1ed42cb52438d42015c02884a12485520e24b951ca8c31a5c5ef4575a45e15d2a28d03d0be640a2a19d6dd22ed50c631297769d5b) (ReplayFast.packedGroup 6 0x2fc2e685d32c02356c09295e1042a0cac1a682811c1a06742b98d2f0c2b2afc3ff4573815601b428cc1250b9a174ca4984eb958257e2221c06d01565814092cac107a901b6055812b00da13ac7128125017e387c26a8d231c5a03bc72085cd0ba204846a9803929a6200422184db1756349a036c1251c3e17342e88c191c3e135469180bf0c2a135470f8d23173e02ac27588f5017e059c1bc8ccb1a2215cc03688811a4635640ba8519127d34466b68e1e9997135470f8d23173e02ac27588f5017e059c2e685d100721f344008bab2c1a34b25d5c0bf033607622b9c039007600dc2b98d1091eb2b045d5461581ba0c0430a80912c5113ae6658e1e8157387c26a85cd0ba213ac05588f52c1a34ba47ace1f09aa13ac05586f30dd61dc405f8d230b9a174422184db1a4e349468d87550b7632a2275c6630b9a194c2e785d3046a13ac1238249048608f46e38d9d1b660854b5595fc89d708d42e785d31bf208ec1178dc48157049405f88f51c3e13546918b9f0156354405f80e7006e387c2e6958309d638aa6a8c0bf1c3e066c8c28d5a815702fc70f80ab1aa2066c8c28d489aa3387c26a8d230156049405f80e7006e23d45cf8ccb1bce13ae02792848157049437986eb0ee2387c05584eb230a354a49fd45d1aa102ae09280bf01ce00dc37986eb0ee223d470f84d51a462e7c0cd8ccb01561d5449f9284815702ac7124125817e387c26a8d231c7902ae12480bf0336039c01b8e1f009e534c3eb80370f921f9c2e685d30ba256bc2218089096a02ac8d3800f0502049410a8e1089ab387caf384d49af35cf466f45739a2a581468d44d59c3e17342e8865309aa1984b2844d59af2173470f9583017e135437f95bb0de645a42b9959715a135e670f8e2322a2135405f86590ca635540ce8e050a9e1b3a5f1c0ed01ce34625d5c04f009a36ea47ac1670fcb05946f64611846a461c1ea430181de23d20cac6b317a502fe70f8301017e387c2e685d11a6258bcaf3819489d71d546544195930e365c6c5847d1a7e49cc68980eb1b6e13ac0b081631afe06546c644eb8c2235dc6e58d7903ce365c121803b008a372c6bc80f700a2174c2e8809917c600d46ae810909d60dc416c8d84840336146bb8dcb1af2079c084809101e634fc33187010dd635741b8854f247e36041b083bb0fca201c19b8201024a0f145d55273ac26136c6c746118c22579c6db89871a9d36de32c86530d9d18466cb95e71b1617342e982552bc2581410a832b069a34fcb5d8d8d02c618446db84db2c2536de01c8d81050211f433186531a260adc07581a1157e35d46db8d788c23196433085cd0ca6174c30884e729265a32938c25d23710c06a7095ae811f023c180526d8cb219842855151a2a2387a908c66d0e2248428cac07103c913562e685d10912135205fcd93017e387c6b68e44817f387c05f96672b5d02fe05f8e1f0cb219842e78d230a1647048ca92559c6213bc71451959c3e5aec2e791c10dfe1bcc2b6918b2b2e31aa2eec7110cda17728c5c16d2c3145a602981150e4d45462e685d12c5d388e8c28e1e83bb06cc0ee4e218de61bfc02980570ae5386e02894129c330ad41f34dfd891e37926fdc4d70b711d4e3a991909bc3135cb4f4ddd82e65a126e6c5cf0ba24542393c5d30ba200fc3934dcb849a36de16b91869b6b0ad41ef4db182f24d226d1c79707c536860db81de9b335a5c3ef4d8981ee0b6616c94e29aeb013411e87c89a9f1c0437596ab06ba4bb2235c46b04b61f626a5c3ef16ed2fae07080ed1a69183e4fa925512a508de11b8d4f1b42183c1f48d4b1b322fac5c98d751aca34dcbe392a9077a196432986cf0a221bcc37587710af217346608cb5258a240c3e196f49a9f183c1f48d9917d62e4c6b28c0d0cb2198c38082ed2f8e2c741f68c471a9e0eea5f5cd991a96183c1f48b9317d635d632c86630b9e463497682ec97d735946a58d89181a183c33185cd0ca6173c2e98da306d235d46cf8db52bfa2faa6bacd4b1aea35941f04da39aca352c6c48d75046e0f846ee4d99981a183c1f583f7163a311c6baca13141e5f326a5cc0d0c1e08dc38086071a960fac1fb8b1d188e284cbe64d4b9726183c1f486590cc6173c6a5918d05da0c1cb534d4b846e1c04375835f0c1e0fa432c86631a9601546d08dfb05e1352e11b87010dd60d7c30783e90cb2198c17a898780a237ea307cc0d2f8e352c5c9860f1aca261c6d88d4f941e35a42e78cbb0b9a32d46d096ab046e1bcc38086eb0d920c1c184830b0ee235d46d181772d76502c9e18d992b420db46a74d75846e1c042e686eb1bf236bc6e28beb06da0d7ca058d749b63173465a8d651982183c4c383bd188e0c6c96288f922ea0e84132830716ad368e1af83e69b43173c2e9824d045d35a6be680550cb2198c200926d2f99183e3078e17130e0ef42e68cb5188e19b4388831b26fd183e4c38da30c1e0eb46db4a119ad236c2307c60f0c16385c6d18987077a352c11b86f30cb2173432986eb196a5f1c9628771195a240c2bc86cf0f8614442e196f508023682307c60b046e368c6a586f30cb2173432986eb1bfa32d4be38dcb0ee2183c5084dcb8c1608dc37985cd0dd632d4be38dcd2d761dc2508d6bb0d9e59f4aeb460f81da091c30582370de617342e786eb197632d4be38a0d1422)))) (q (q (ReplayFast.packedGroup 6 0x237c294852b072e24644e086bd28c226e235ec03f008a4d644db972d267231021cbc0ad13fe1464396833b0b8e1dd42b9839712dd181e4ff8379067602b428c92c511fe221c480929f0eea1cb42b985c7072e19d4384803f008a1b8c18983650c0e4e1c34b897526b2548c4b9454193fe0cec0568519258a23fc45d87750e5a15cc2e383970baa1c243c1934f0eb65c242a088df0626150c3038729130225e49be938b12f5150e03c807b0731150603c8041008a01ec2a1854107323d821cbd14f079a0dec18a97c2867715cc28c80ad13fe1c24396877500f2011403d86bd11fe22ec3a883970eb228a44cf897d06f60f3419d875a8eb3010c02287592c990cee419837b062a549c19d85471bc51d6635e88ff117602b44ff87090a321cb43058759127e25bc3a8c9ff0086011448c87510cf61fda3a8ca29133e09a44e146bd815a15cc33a89ff0e121e1c1de985d015a27fc38485730cea1e1c03c807700f601f44904573a406254a056c9ff0a321cb450386bd0ae61dd403c807700f601f4458896f13ae272c4a9895d015a27944958751136122c650386bd0a3261741ec83dd1162253a35eca070ae626144ff898303f2265c03d807906560e6c0fc807700fa1af44eb499780f201dc020804300f601f44eb892b02463d224c1c5c70a32265c5168a1713061c5cc2e83d9077a2714132895d148614b44d28739226d2576344803f008a25724cbc99730ba25ba4cbc99712de0f644d849978a32255c4c64985819627d24aec4a50b5e13a235ec0790082010c03e859712123d1c82d833320a515ce2b980cb13ea1af44ff495b8f2e3af24acc96f123226c235ed20312a618044ac89190d792566218807b00f20e644b78043008a07e4828893f86f6263230ac547222915ce5188a51096a01e403d861512320e5c2b9807900fa165c2dc90c692370bc48e482ea86730dec18a833892330c7c2ef4915a27e455ca3048b192ae2532440c67b0bdd21860fc96c490170a1c82643379f9e0cdc7f945198a321ffe3da8a0e8faf3f5481d472382ca3d92362c74917e9146628c89fe8d7f112c8e845198a32180435ec9b104d2263230ac9a904d2271a300c07900ee01ec03e89d68a3314643008783240650d491686f70bbe0f9a300c5190f66281a056c3db015917fe336867512b517f6384954c8ae726a44c2837b14a114664d580bb14a513ce33a8da88903171c466881925d5032e391970e815b09b43458abc80b3015402886670cba0bd2023c0e9050a5a4c408880b10c21f5ca068013015900662ed80192819006e005867f001653b433d801b01963f1c0268fa100b2002c33d91b31f2a011c73884b912b2285414285db1f4a1afc7e640cb809a3e8402c800b0cf646cc7ca80471ce253b424186c50d7a62247d28fcd1f820a142ed895c80b31a04005404780161a0402494d91dc1006e7e0800d89026222005c0491dc201347d094ed1ae635c400580f701f2003417082e7019619a494386ce801b0124770800b01f203dc040804d1f4253b411885ff0bfa1b3a005c0491dc201347d094ed1ae635c402384f327de07bc28c822a80130164006800b0012001c02d83370342006ca984519a9da01347d085190bfa35cc0248ee1008e13cc28184fd049a1b3a28cd4ed009a3e840238d7300923b842798d71104a4fba279c0d7005a00ac04d809d236e5dc4231404780923b840268fa129da011c0278d731ae20b8416b82e505ce5a449f78fbd0cd2035424a928708421b3c288848325ea11843008227045220b428c8a25123613cca50887b0af222c42de8a4c8a3353b428c899712320fbcb818181137514660248047009e13cc34b887b121e1e7ca308739122a269c045858b2941135607c848309fa45fc2314451a39250ec11544439726105e1fa8b76860351dc0e7835285b3021404481370262073cb7b42018ef61e041f041fd852a4e8a0ecd10b09de4412052c0a503b20374b2b41d99c8a02340528dfb014a076406e80670852198432984e1297d076605280dd297e076406e81e5014a076406e965700e200fc04680b10b6a47a40c181de83b302fc05281d91b1624ec6c741d9814a02fc030806301ba17342e980e501e234c46bd81d9130e524c16c820083b300fc2e985d11c35029669680e903b207f4ae48dcd0602373c6b080e91ba6155406f8d35130e03a406f8d35017e35ec06e80670852351456280a5082e06d4276932686031b340fecd2d01d638c20ecc0dd25be364c05fc0e7017e34b2084c45111a902fe07781d900ce174c05f85cd2926369408485db0d9238d2084c0ef0ba602fc2e6949303b236941808dcb1b7a079c028803f012247a408484431c1e07f440384d522d235aa26ac06100c603741b8923e83fb079c03181fd050255e2221c0bf03b20c0406e82d887ab1ce418d92248443173c2e8966483b31b3405f4125844204f205fc0ed01de2fac5f18dd1012252c46ea40ab846a091c124824307aa371a036c0ed03b1019e70f96bb1c3e17342e8962f015601b40338e41047a2b046df406780da02ac28c806d024a08f422180ab1c3e135469180bf0ae636f42dd80668ae72b0405543d58cc6173432985d31b365d54af0406780ce018c11a85cd0ba62b046a18d1707aa578410a832b0502066c30a4125888601b40338063046a02ac70f84d51a46) (q (ReplayFast.packedGroup 6 0x26960e796e693431a84b35499f81f65a0a4cec1cf2341266e0e7985e93330ff44f648e58e2a23924cbc65530112656387951e9327073ca96498d839e544a4c4cbef2c822d8c57b98371a0d113622683d1079e2cd24c2c3c926250e863df9149062e542431f83a09307334c98e498187b656324bec71b28e925ee01097ca929f014402b8507129d25e638e879a92ef1d2cbb9497582ce05943ad49738ed64ca24b7c05700a625ae29a967e92c33f142778fc692bb0144029895b835a06ac77049599e3606a47e3494f929e274a4a9c05700a240bc77784ef2051253e02b80512a51239e983930f11cd2536010827b2cd924aea238b18924f0454aa0935a92430f8c1f383af06bf073c1af486790ce2424654857b1655219e5938b250afe2ca242fc85f1d8e11c4760485f88de11ec761409ba556036406a852701361a8cb3747e1804237aa226d4811501004e3f08867018a004c22643ff89fa035209ec13d10be0ffa48cc44b292d22c606886af08024d7a3e3c7090e2a1f1a435c7630ed25322423c039006e3962180c17706010e2601097cb0e41050e1c4884702851ffe16282c1210d1fde7818ef9057e3c523e9c02d0062065a3d0c0f929991c660ae815b2195183e346827301620ad22ffc0210dee1c0ca07985b0069177e5968b0307de2c1a2a8c1bf26a9152e0e7832306c104fe0ae813e8a8b0f648b145438aa21b542a5439b8d16032e15882b703d6085a056cee71fb20b047f2407b9fee3b9c2778ff480f319ec31692fc808b0084029929080871594a62803108c9010638993332265008603c8021015a25844d880410ffe150a020c98d0bfe0114020804306b20ef4a2f88bc808b0084021804500f61fdc4fa407d917a493c89c407b8cf627d203cc021063e1ffc2ef40779de20b047f1403f8cce1392010c96f0196283c03d80790ffe0e6c0568077004201f42ff87730e2a25844ff87a10c1600fc4fa871913ae08b44fd898d0e5e0104022831506f61f4c10f90750a8a3d2a01fc9ff0f42182c03d807d0baa18dc45889b10d921aec01f895310d6183a01fc03f00864b0a458c74712411e8648c89f5124e02b4010807b0f4222c44fd47a1815a2584010807b0be208b43d04927815a2584010807b0e8e08b44fd87a1931a0dec3d049218cda02b44b093212885246602180452c9917fe2ff8a06916308ac95047ff81961ffa3d0c21f254517fe3d985fe8d7b1cc49ae464f824616047c145ff8196283a0ecc1d91e3115063bb864e8903073c8b140cb8bfe281c24088b100f2010401f804300f6032c1de8283050e24643db8e5b12de0e6c1998e868197032c4fa88b10a8225bc0fc8997008600fc74480411e8a01e403b892b03ca066c7e845419162032c4fa86710cfa1af4131869900f201dc01f804500f601f448c83d90f2e24ac4d883f30f42275c24a8541256112064588481077a249c06589190f6e248414080ad00f20104021807b2ea627d41cd81f920860ccc7a1492189020ef4493891912dd12de18b949a890317fc50389210d7a22c413186990eea19f40658281015a00fc02180452ea625bc4fa867103f212048228e85208e12543cb84b72561248635e88b10d32249c48c83d9136261244c648b18bfe2484503867d129a22c44a9494d8d7a24842ff894d140e24644b789ff062e1cb4a4d83c1125525362ff87b7140d24862ff8921140d249e2ff8a06924324844a987b7124d25160918f3c924f0f6c1de8926927f16a40cb4927936225bc35e831729361cb44ff4921877a1af434c83dd07b2253c13396b9129924663db985c8ea30fcc3a848b1957a09c44d847d18e6e55523acc69d28611d4613393708c030f1c66245ff8bfe180238cc67b0e3117fe4c680ad0bfe258238cc043008a603a35ec0ad12c117fe38c921912161efc9b786bd139601142f38713007e129433f84e50d9a1e14a1f85ff077a5ce235ec7510d7a25623a8d2190e721d643a889fe8eb3486448587bf008a179ca82866d13e91d4648688bb0e260decadc47198e321ce438980ad12c227944b783f9062a43ea38cc719039e1ce438980ad0082010c4b089b107f251a48b1890b077a5f6238cc31b07de1ce438990fb13c91af64ab89fe8c0f1c4c3399333236115ce8ba81e107ea28da28ccf3f1f0216ec7c24397829e071219fc1f92a4102b690180ad067e180428c8953131a1ce42b98397140e19d430389b125760ef4b65894503124e2c4f246078e7250b22b9c7170e2627d40658a068a8300fc0228431014e256a19fc0ad008a25bc901833f0bce27d219fc33f140e0e5e3db80ac867f254c0fc85c70c0214641e692c5120223fc47c929f106645044c6871b0eea1ce418a87d10a8a0cfa19dc719062a4d72056c519015a27fc384857306760e5c4cc8957137e24644bb914f079a07e41bd83152d510e5e19d80ad0ae614644ff83970a8226241329463120223e40f086bd0c0e264a35ed29f0b8e1dd4baf926526725c844cd860b134251244ca4607807e01149ac9461132915061cb833b0ae6146405689ff0e5a09dc48c896b229e07e44808ccd253e264ca0f89a10b9e1aa48ce938b13390e5e2b980ad00f201dc03d807d072e24841cb8919015a15cc1e889ff0a32255c49343978a321dd405689ff0e5a0cec2e389570e124b1448088ff11f24a7c0f085410c0e) (ReplayFast.packedGroup 6 0x1b6e29686da9dcf50a45ef4ec7a91a2a02761c3f716ed003e160800e9d832bfc5e181cd15013af66c392de9d631aacb774e899d122a3a748c52d117e5062744c7b30f6e3a24a238ab29d1b03fc9e948cb8cea098c3b9849d0d363a3446588a312024bfc36a94109d1b1b7c36995529d130c7c54e4879832e21e401a4e878a664d0caf94e858042270a73cca5323c939d6aa886ab0de648223f0c17902061f82730d43f11f248ac459460184ca1802661d17503c20c6c1f78cc29cb3073cc004e41a80a486271ec10f28d938d614c81eb042538b60b1816702d23cca715c099013e0bc2711c039298d000602594e9018a00043de4e1f80ae121c9384e1b89b652fa708c17b0b1d383e0e793bc9bf31d5c2df4ded805e00a413f48b78b8e07e445b4deb8e2e1c6c54348d9874e496c46c41f183e208ba6f3c16102ca3c8a6f1c0f70115374e45585be8c730fbc31c400d801a5ffc22241ed83da08626d4c1a1033e3cfa405d05f10160a0c1448e9e9017202c7464a0d941a39e480081a11e6d28366d4819d141937461fc8a7a96f73ad47b8819b2015177e2ef83f516f5373e8728f710a8e43ba6e5c2891857176c5a74ba9850a3ac22a0c3c50a812dee61583ed18a52dce5b98c5318560fac5d44b7396e62dec1fc8bf296e70fcc1f78b72803f1ce41ba401d803a007c0cb4677811259222a0c2650cee15026e3c5db08f252aa6e2c2e3255619a26e1cc7106b536fe31e86d50b4136f635095809b771c541e18804896f0f0425b48f18e3623c26d9c5a9032136a69b18f6a9b4b0c8410a4d8b83e619a26c2c535142d35ae0e783d92fe134c62578d309ad315740e7808504aa0d4c1ae4d5380fe0e426a5c6952fc930c60878190985f1c34adc4c1f92125ea260ad16f2619283679b819f1cc1281e1bd87330eb528160d08e74939346cc4e4918c93e70ef44f5c6732a364c1a4eec5e719692726310963692530d34109491784da622a468c0ff0532231e04a964287430f0c1d0475781de1d6c3ab8975275922fe322864130551e96b958d4b16d51d762e6871f0e091b6e90285e0824b5fac2f040c38da21b6c50340118bc21e8c3d288a528a5003e11c875d0fbe030c00780110249211e25591531276615a3c2c3f328d118e639c85e1114a1dd429685a10c8a19248f088bf12151786a2689110f4a211c31c878512221a5c3d188d10e6e1782423c7851222483c4688c2e8c731e1431c43a986360ea231cc91128b6240c31c4785922223443db945b181118e63d187a511a21b4431c87851861178660f9253182916663da8ca88aeb092cbb344c38ef61a7433e8668897f1484ae044bd8eee50e224bc4a3084d0d1e4fc89fd097e125c6b489dd140a166425e89c91ad60d1c2f089f2868f24a43bf8745122e27ac01e8067006e1c7c2f380790e4210e426d81ed1a16250c0ef81cd1cee211c1a39762897b231c33989f300f218b433d8d850efe00f40338037097a354c2618511139e125435086cf0a16094c15082d30aea5a1a502ca0d13c5125e24b89e30f6e2814506c7b5141a1cd49c589d4892f35a44ee89eb092e12fe3db8a04892f454c4e78037007a588c4e488c7092e19cc28989f3097e361643b89011b0935a64f58d8b140a35a43d88a0c9ad335a44ea4d9d893257726b4c57b1ad200f401c85429b1727ac01c87b5141a49246c5890c9b0b19cc6c24d8b910e275438994369b0b1e2c49483cf07920f444b689af0f8225426bcc62d281135ce049818e9adb09541c84d6b92520ef401e8067079e0f241e8891713c625b44d789510efe0c7c8aa818d0316266c0c48d35040e1d0455e96cd082135a6a9b88828bc319b42f092c49ac30444b8248c7807600f446345e1a52617826a9c037007a5c922f0c03b007a1c442f04d51846208cc044803308c500860108d689a8b0084be64d43804254f269ac02127e534c6010914a9a4b0084a19482f804220ba41bc021106d348e010961c9a370084a134d17804255d2688c0212039342e01091769a0f0084bb04cd380425c0a26ec02109b9333601096e099970084b504cc580425b7a625c0212ced3066010966c97df00848984beb804248da5f1c02125792eae010950c973f00848b54b6380425282596c02128ad2cae01092f8965300848f74b2780424932592c02125f52c0e01091ec91b7008446d4ac18042497255fc02124292af601091f694a700848fa4a518042466201ac0210069022e010808a94871e043bf819293971a644e54a3182b6210c1814a2d856e09cc138818e94531a7cbc94a25814212ca50bc77d3009283e15e81a726222662503d31b0b3927fe29d853508d127ee34b87370f3e455c68542d985b202140448131026e00c410784408a5f1a7429749f58eee3a4200cc243003127b618f942e93cb00ec98a45f58e1617d24ebc6b31895272e39b937a938f1c4c95a48498e2621224d3c73f134d15660e78558929b027c4a649c58df60c024e1c7812771105e1fe8416892312446bc41dd82da07724e0c5cf1b851a4e34c86928a3b128428e49bf87d640421ffc0f907fd15160e78544808712140214009851200224ddc53730b51a0e06f86829373073c9e849b7839e4ec21adc1cf06b50d860e7836086bb073c1ae4729839e1ca200dc04b003526c60da9564935719fca9c49a9839e46f24d3c5332479))) (q (ReplayFast.packedGroup 6 0x102a95ac3af1a8a1c12958d46f03de566a7cfc36b06d23e7a956c0932cae0f6c0cb506da0da4642954c66703ea2afa88ad1231d9e12e488a51978552465c0408214a54752a4057961329b21284c29529b8ba2173c3308659282d4a4e40181d6a5234a4407780ed21554a467f780f1205d4a3607780e11e354a1e0b281591f594a16744835ca4e701ac119832106b549c6afa832903e60aca92ec3b508254936b448e649a57066c695523fa0da446291ecda5043548de01581ef11ed489607c935aa42b043c0cb503b87c60f84154835e9da33b4481d4ff79fee40f280ed01d02fa0d7280ec35d26ae0d8206fd01d01bd481612c95d2a4070f141e48b54a3ef56dc5ee433b8e7e0cea833d28d20ce2f2a491cb4f16862d145a38b4912462d328fac325006947be04694c883db07b4b2351c383de08aa836c68d053619a2825ccab18de32644e38c7ea03b03b480e4fe78d1a09bc15a48e391c6412a7a9c91700d60ad252fc0e3001d296eac5832903e60bba52ac07500e216523ffcb0d1636181c58847f78ffe1fdc83690a28bfb17f452a867514cd17f65328a5f14b617f45334e73826657540149191236135864db8d609cbb39cc8e18e5d033e3d4a739cfe71ce6068479851ed895612842d851e9976e2ef45d6826917911a1634285e92eca38d42664ff79fee3c828f0d6dd23e147460ad9042a387066c0ce8e96a2ef1ec48bb83e2807f195c01f4f89a31a07c41af4ed19f12066c7684e83a3863fb2734ce691d053f0e0258fc2a3873a740cd8f58a37b194c33084e0a363194c33084e89b4b0d746d28358a34f0eb41f1506d858e41b217ec2fd190d46963be94c92e8e10140c851a184de34928cccaed1d82364a8c3cc4b06b913de27b8c82a30b01d4038858ea1330d741ac87010559415e65e8c8518c64994658504386da003a7d4ca9d14f62a044728ab48afb15f458c4edf80963b7a415c48b10553dce190835e8b2705f42c989ac854b0a9495b4f399f52415c8218243213139ee79c81a11cf53ade52b8b0507922c6a734ce691d6e066c7b94e63833a067c731517f811253aa1d1d1490f7e0e8c3c58c44a2ef45dc32c83ad0f3145de3be942aa2df0cd47604f2b9566569c5404e6f9cde066c79547ff8ffe1fda8b5c3c1079e31128b1c3570569455e0b291c2849b09340f851518ca6198c15c514fa9920eb4c1d514b852a0a9c33450718ca6198c15b50098caa4f9a79ec651304d399673290711e793996804819f033a3992838d3ff1cfd3d0620281c49d0740347a081a11d053a668388e98a283121423342ab852e0aaa865c48b087d1ab641686ad26814306b0a81c49d873b0c5a9508583d6086283bc3f525353b0e59d944716810fb61f68ec2a0cf4a341df8b54a0ab0f3459d41ed83da57d43ae4f359f4e42d41b89072855b0ab4b2248178caa205a797d2d518ed0cde19b8f2f1e660cc479a504f82e2585203ecbb7175a2f2c5e48b6700fa2ee20ccc02b0331396eb1587db2195393e7278e5a9dbf013c76f4fbf88de11d47df4e999d323c8c0ad8f329f731194a734fa9a0ae413a727c0ed1c9d396e72780f101d239ea6ecc039007600dc72d4dc983563dda6cdc507090a441268cc067056234646e48dd91b96366a7d2cfa51fdd090682a82410492419a7cdcf9b21823ee41b690849f3741dc7d483691f3541de1b5837120ed44de1b5837120f106660178198a263442c2314fd9848a08e47ec510b8ba24ab276dc04b1db5441635590fb8a16141c254846491c703b447150e5905a41d63569346a097412c471507182be41c27d2d0751f49412e078904aa1a302641ff5057848e08fc12290c720ad413e863904e83db07b410c90cb8ba61c12863c2352b1208f2827c2410492413a76dc04d00923b6a82ad0550486434219bc33706660cd47e84fe98b7642ba774c65704ea09b4a0d414d84920532391ce2d0e453b96a0d854a9d3305840af81571f15378e0288de29ca74694b408408870f0db41c34e4f9c9e039c0778e989c9f39cc0758fe881bf393c77280df1ce539367298ee901d603947264ee99cf6037c7744e5381ce03bc0708e52a0f708141af507583523c12838c16502b23c92834c40703892e662f98b989dff0144079808a91c752144718efea0bf094c12c835e9c9f039c0708e4ea0a70c841918c4b19a6109a6f3c15b1bcd41463be86a52cf2332a826cb43169627ac5a447dd82be1f72825c0e31dd1411e3a5918c83ab057c0ea4f2980aa3ca2822c285169d3b7e0248ede98570a14615501d81c603a4726501182de58527fbc1a91f993ca6625803503d20d82728c1a91e591ff60d48e708fbb058c0ab8f8e818b03143ee87fc8fab05640b38f288833038c0748e50829b11fc20c40a9ac7a0532003c7d5000e02a2769c2bf058a3b4a7fac1bf24413f8e20d80349fab1e945c9411f8cfe047a7e7c71f22bd3f16345962705693f0601e936a934717cc1b689a29f431dfc3bd85b51c8d3e563bd85b11c8d3d96ab186ce82db1bec378816d02f615c27b0c3ef07e62dc27a4c6530cc213927a3c1c328150d2e0e7834b0e093b8e02680491dc53d0e7a190971e8b08fc82a4f4384820914825423d9e8608f4123823920f508f67a19069047a42627a1c23b049209148384f3789b202e278cc2d71e0709341154ef98afe4f92778c52d2ab5) (q (ReplayFast.packedGroup 6 0x7540d88b13195632b41b785350e8a0ef42bc84a5089230f44db96e317860f9c5568b892db6048c1fe869d194e483c486890b110e1efc2a192c50852179c652444987ea451a0d8c44906de14d40ea8745077a15e441581b12ff215cc2eb8713287e240c3e185bf039a2a8c9c08aa48baf26dc3bf8bcb0b72077c18092c9128a2ad22b9c5d7287e240447c890310f607842b987c3186a4ecc61945d7988a31dc63285130b7a15cc45541b1889207541b7882b0a6a1d141de84a517aa06c44db96e307ce5b6c34e85d7287e23e40f0944124922e322ebc36f0e8a14d44db877f060207540ef8bcb2592175c55a41b1877a15e40d8943f11f2240c2b987c30b7e073454e41b1877a311463b92c907c606c4beb8b9090570ef42bc8b1b287e240c3e1882b16125fe489f8b0a905750fc47c81e10af219fc98492490a22412c58b44498e8a0dbc29a811f136e2f340ea8b1d0efe077c1808ab7039a175a1b7c36f08921edc1b9cc7d077a321c1b98c6924a62f54641915918ad11263db81d506de11243fac3bd16223284a1f88f903c25114600444983aa0dbc1de84438fea3984415844924a62f5465c844318c920ae95f88a51222460c60547f596361fd443f8bd508910dbe64483bd0f6e0dba2ebc1231e7d0dbe651857919820dbc38989c70bae19b421489dc8fff30cc99b8c3e8feb1ffc58444499cc231da08fc579023d0dbe6608ca318f2181c5ea8c6683ab07540c481d510560dbc3db84490fe9228e3c58dbf0f111fd65fe8c7d18d2321c8ed8bd51706315c1fc900e8bef1c545e94449877a0dce63e887f190d0dbe3db81d510560dbc22483bd06e6494c8ed85f70e2650fc47c81e10fea316c6008983170d1fd69e2924918c117de6058ca118ca2e441fc812488932f541b9cbfb18ee5004636436f905607541de897706de0f5c4fa8ca1193a4d9ca1f436f83aa20ac4bb81a70d2e1dd43c087450e9e0ef42a992510a5a4afc4fa88a3114222944db88c5120617842da83011f0e42c42b0855f287e390c7e5911b181632e41b988d506de0dc422487f511be17dc4548717048e187a928cca1193a4b645a549f5a57e22844528903287e302c65c8bcb0e72172418a89f4905720ac6444d0191f64ff2415c7b71a0249440ea857925ce1a041eb8c790d42494c5ea91af1056179c6068ca3179a319c65d8cb5062a14b439e9396a5cf1d142c483bd07ce26dc973841f0bce4c5298ec6a12e5e141298acab71982328c63393c126394b9e5ea8c78a4a307542bc925107b24b9a928c1d50af249441eb92e7956e328c4788bcc92ef1d143ac869d12ee157c3b392b4a4a30ef4928529f875a0712928ccc119464c545ab51f38eea1cd49b0924888871a4422151e38ce61d428acd1e32491412e34e86250d9d2f563b589ab8cfe5f8244ec38d0115210633688488baf14b497392be83ab1edc0ea43a387de2fea0eacbd5077a0f841f18d7903aa321c61b8c810e2220145fe41d587c60a041f081cf06562f543a2874f077a07543bf85350e420c04a078e5906260d041908d311a4a342cb6685b90f4a102c25a876b0cf20e8c2eb467988b210d22ebcbfb17024efc61a43a3a452418486290a51eee4404485823f02c20e2c3df83a3108250fc2eb867883ab0f841f18d79077a16d40ea8cab19323294389866d258a4f048258041120231743508495253e146c4d541d587c61a045ea83bd0af207543b5915923e61a84367851126661b4444e51f398ee39846365159a2b2328461d887d26122e1c28886a30d9d456643f889c97ab15e43db811f988e284c3a283bd07c20f8c6608d79196a4b1447c9175023e1dfc29a8d31181a5b3445e8b92823f23e491588ff110e322466087130b6a328c29693c12b2215246338c790852047a43fd1fb22b21e2228bc69110fd07560d383bd0af21dac999852d113a1c4ca1f86d10c0e494447f88f901de221c915854d0a924afc0ea84750a2d227644e8c770d42494c65c86910e6a47cc632851b2ab9227644e95b517aa319439a85110cfe594c65c5333994230ec389880518014c869c688aa811f0b140475309a61250fa98ed465258a2d3a98dc54d0dc621728d1c66d169d1b5601597408da316f48d188ab0daa1b449c653158cea271a8d1d1a30b792bc65788caca5fb4bf4273531388b200d2987c4a701ad4bf6251974aa5f7197432885b509cd0b6e16882db0cd13c7e81c8fcb03523c7a8aed15d0d054be6829937c999332a43598cc89fab1e94bd18fd485bf0b7c8e152ed91aa004c3f952eb8942539a96cc7350b214b5608a946ca4e732a43598c7e941f13b450751cda74a402a758d3df24e51c8e0af8722927f028449f44bf8d4212fa68bc4a91d611f560af87d49a2319f48e644c38b9e130a662c4a3304510d63508434925309544944927837a249a4e2c6f51389002e025800a937712a44dd4b29876a2ca20fdc03b03f52fbe3a58d1694d3073c6624a678f022fba52ec1cf1a21296652e8a6314d2299c52c92c38e6a4e2a95ed65520714aee95b819288871cd48f944178886105c1f88c46a2df37c46c78d5522de36aa836c09520d90cf62c5833ca2170714b7e8115006907b688581ec9f87013c7e151ef8ed61432676c3ad2075275e65489d719d9431e3bd83db23de065a79cd0c71e714ade3c0942aa56b1e0495a4a5b94b6) (ReplayFast.packedGroup 6 0x32242bd9336867f21c42e3958d073e322c6478b4918b22efc19f8c7a873f56343db97f10e0e0e7a2e3d58d275652bc383871d073e322c6478c5918f6324c2c09336873f1cdc53285c70bea4c1c71b88a526ba17841cf90ec8beb1de464d8bc118fa0c5c8b745c78ef2316c62b89dd17710efe1df8c97188e171c5ab90f1078a2ada2e3c7792b1a32d42e393ab295e1b9c37687070e3a32245e6881b197e33cc295831718f21cc42fa88d328fe32ec44a860b0d3a180c2239368877f0efcbf181cf0c9d2a865328c7b0b02324a491d48d291e2cd21dfc8711542248c61c8b49177e0efc87849239542248c5db948d21e1248e5508922a2df14ac9cb4923ab1a1edcbf886ed14ca206c49190ed077e2ef45dc89fb17752a869d594af0c9f1c74af6916f154231ec5df8c930c9e2aa28b7cc43176e30dc3278a9c9543299487691e907822a8248ac5811229456661d9307186533ce2bf857b19e5451e6498dc7adca31ea532c57f0af63212531c3ef151d12066e38481157243c2240ca6514c6062c0c68dc70d025b7401a848121e21fee6558aad079e2f0a240c3252aee34d49d082072daa545424081750ff544fe1048078a2071dfc25591a11c4d39be13a82c894c7371c53190f09b8f43c45328dc703161dfc76a8beb0d6a46747374719a50e1c647c8489d871e227283dc44d156a2d541e58bca9b8f371c878904ba096480c5a083d11889412e54e8a6f078e2ad2821c38f071a3d3a809d77506b53f1e8c681eb05d609fa7a7c5250a46022a79bc087296d3cb60f582532835371e5328dc704e21dfc87890391cde129479b4dc79e5a43c2121c2431b8d3cb6532877f1e5a12947374f2d9e5a29943bf8d2504de253c76a4f2d94ca3d3c2528f2c9e9f29943bf8e6e9e5b5b743bf85ad2d9a04747968f371e8b027c13780349e6f1dfc4a791230b764492796c40f2066404c20b8b0d0af62c3a78dc57b276d3b5690391249da7043cc194e9f8efe48ea721c2070ab929968788e9f14ca2ae66558b4d07a22ab2532ce9f14ca2ae464c8cad195631748fe8c6e9573390c1388e9f14ca1e0471384ad1da6064481c810f25923e1c0ce8ac715b64f1455c4ed383022afc3438c99195631749ec8ca49d3f43c45328e430f0239ba746d6c31d9539be892903902ce16ec89186cd0d8e1ad48589129048e11fc7378e8d1d9d39be01b8287033e24b4ae64a659c8643c4532867f224a40e42dd91230d9a1ad428d85251cde3a7c5558aa9156a2a9455b91fb27313a7e81c819f2cae3b3a737c78104e25efa721ce431cde311273fc8a50bc139be72190f119423254bb7927907aa302a721ce43187230ec6238b95186d390e87883c9156e0f2455587b91c860f2455483c9078e4e643888a6f1af22aba721c3c3177e2e545de4a65991a32646568cab172a31fa531cc3d30fa32aa530ca6114ca183453141af9dde06bc7c9494f8d6a253a713c681242d27d64fa8af69c3b073c29a92f89bc758e41af4dc9acae42b26e0c525020d36fe190907a9a0339bc7c84bd39e3642ac864908d20863f1a3d3c72d0f4d2cdeb098093221524ae580892b16092a8654e8ab312ae2a3a52cd7c7187630044ab8c9e94835c2c076929294573b4c7a782c11da9285619a8285166d27d64fa8ace93ef1ad4b8a49f5954209a454d49c789ce1ad43344639af8e1dd48f486390e5a1c3c4e38bf118022ff44eec3171d21271ea23837b18763bc461b46399886327c60486391909026e07c809a934709147a24977a54e253e3608668928b03fc79b48ef8926123c36748a984ca1312421c43528d61fd2415c46f08ea440a3ffcdc91e591fd6350850e8ae703b40738e9e8887110c7f680e91cfd110e07680e71d390e2630695a886e71cb4387944506f64fe2187cbfb06f62eea08fc7b7023e198437f8373061e16b219ec1df22dd0c3e1b9896f0b72047c1b985890cb2198c38086530dd6162c3b5833d07c60f8418786cf09ae149415a820d01150dce1c485b5023e077c6c792c9017e019c01e85892b5e19842e686530e9e0ef43b5876f0f6a39246f8824902ca0dccb5586cd1b5638742708dc7142a29043038a2a871316d408f85cf0ed61dbc7248df10712014c02a80571ade37044d18e268713047c3a785890b1616d43b5876f1a8a39246f882490cb2194c1f183e1061e0a0419586cf1baa59f46c7816510865c2a1b9c11f046e0ef41b984430fe90cf63a2896f071106c602880570a0d047e3db811f0362162c3a28589067a14d44db896f03aa0f9a19ec7b50b6a047c3c08745060215cc0d8858b0b121d9c36686b70d86558c19e894f18be07541f389b7063e417c2af8de30eb23c7c8568a588baf14b4959433d8f020cf22b9c11f0f0206c42c587450b120c04ab1857307ce0c340ea8de300a64a7a2b9c58b0e8a16244db831f20be15846f1929e8a871a7cbdd411f8f6a1edc08f436f8ffe30ea08fc1b10b1616241de811f07c60c1c1b7430b86120c2c045436f853a075403c8a0b136a258c92589f6861f0f8c0eac30d061e022a0d8c7b50f6e06c41b781d50af2150c63f87450a6a26dc5868c87154e2ef40e68d010b7d150e0d881d519122c3461b8c8711de2a9a0d8c7b7036111261fd83fd16d506c60d8836f03aa0ef46568cab16261c4c2248c5d2ff219cc637878711f207848c18c028893)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x614414645a182de5402145c6df0db21b8414585a091bf1c244c14619b09a08a430c4823a8c2208ca3346e5862e1b9217ec2fd197923664028bfe91271c4c38a8bbc90d323e491588ff0ee614ccba246e5824660d2323c421144918661839269309a5b34b09918d102d17de9ac91ff0869007e00f87b524e50dbe299836f25fd172e3c388f92456167c2ce864d0dc61312270cbe32fad007e00f8aac86df2294c0b401f803e32b2010d13f0bce10e401a401f867e1864372867f0c8e0dbc00f878109c22ae42e5802104ee59c42fb45cb97121a642e544e186de45543e083e909c21e8a372c647003e062443483d92e1a1b92434c01f0c8e062446f85b710d22ae46558c8d1932317444988f928a921a68aa83d707d210040db832d146a28fc4e589668bef323463795590bed206676787971d691c5e34c8d9c8dcb2e2434c92028c8f0cfc32340598042060420096e32aee01645294647a34618660c4801e8bef326429985a1092a12747428c6e8b9732643c68caa89c3242c3df8ca5275232aa00fc33f003d0f5646c8647307d0a2e3bc85ca817b19fc96d88690869007e61e801f19ee341439b8ceb2b7e30a41f7831b07aa1dfc827949b19861b94b518ba710321c1c38d87170d462f9468185cd00f218b46bc81f716c26124132915b0d2e45141458cbb19ba333c17b8622803f32b41e488df09c2275c00f8b5d0e2602f460b8ce91af21a442fb401f93ae073c1b783c9257218943a1821d0ee22bc41bc8c03063644ec00f44e186de0f2457884e1100a2ec430c4b5d900a300a2fbd84916b9138638985f6817b1c4c3888ce6812f02f48c88cbb09be133433f809709c11ab6340830704da1ab415a52158e125524a33443d84ee10f2909c4c9129d290632384c491bf29042c6473f8e7e0c6c46f4d618f023582903c6f72a01480e64c8c8d1b3a31728c0c3db2755413e65583c9187929063da8aad0f6e2902568cd931ab2066c6964a4195a2290475e85b52bf642b481c8f870a9e06748784ad1955a1edc0c48c8d195a32ac63f8c3d079246046014a4787c20f8c190820706bd0e7e03385cd073d290675e81a7148e1edc56885b52bf6361c3b78dc9216240e47c390cf0502057c5204a47955a1edc5234e6788165ab2523ca472bf619dc6c391851d7a480c252867f0efe57ec73396dd1a4a3724137913f129e359c2704e6797aa061c0c181890efe169c8278b7b0ece1d843b5867f17aa595c49d84db18a61b3c2f382b30d3a396c1038e66a09f061c0c483e32fae035c8275203831216e4a5f8d251cca0f8c1f0868104de5e428fec093218e595a7c0cec91f02066c81751d1a15a36a63cb8b7b9b522dea827d04f081607128d1cc8d195a32646558bc323431cdc89e4a47948e2f8a733d14110f136a66d48e81033a399a850c27b064a07d26ebd0c523423ef24e0cdf51a7a375c6b8906f1381420e78990bf1f6e42848379082a3430db484451839e2e43148528fbd211241be07191d0858f0b14163906ea08b411484d516f98a6499a88bc77f0caa1974252971aa1db1f543ee8f3a9e93019c2148f48843748f41a1821a97b341c41a582b097af319465093071929084e12a821297a31c04b5383608b032f442c0857b17b12f465e8857f17ad416e64a8c3907862efa824c6eb0de61dc2311c9ab086a188c9ac5045a42641648228eaa8c5f18c4317808a93bf27642bd89de9fd7122420f4fab98d215ec6354f8f8caa19743674f8b8206463a780c4171db31e9458e4e8d8a0a5a6c2834e57809a012477d4e519f42137a67dcf3d2d19314e32b865f0d9d31463b1876902de585a574ce511db11ff674087fd1cad2b6e78b8fbd03524052568cae715d22b4456d8b95158d2fce0499214960f1c5445443d599f633dc62883d51851177e2ef8c53160e0fec5f94e8b8e2a0c5c2624acb8b0215ec56a47df9d1a2b2a3dec473222d000e0ae8e8a800353a400087bd0fbe000c9914ea58b023a362bf8ac4997703fc65d969e9d1705a47c54ba197423fac7758ff91f1e47447ee4c1b82ca05647d54ba99836416c5d4909c99e7452ca6c4cbba7461362374c6e90de21dc265ad039033a3e1a633c7650ebe1c12623cea51cda0db47494c1b98363a6c144904898370a1c1418e8a97432e8407680e11e012e867f580e31dd5031607080c4829b05a40a64b9d82b63e3a5cdcb9b0b0215ec5d04b9b973a15fc5cd4a65ad5e55e24eed74f04fe07cc1ad497987fa29ea44ac4890906109a327c20506b518e633a91a2812b19a404a974e8beb093c8e145c78e125092240c65705dd0e7e6528c7f08623172196ce4506590dbe39b873918350cb61968481067f1edc939433b8a36035a196c481065a1a244bc833b18f6324c2c0912486771a244bc833e865b1204196836f0312563419d8c8b191e31ec62c85c7266d0cee240832d06de06241cf958d0f6e19f45328e0f206643b471b833b033e3a3219dcaaf151e2a04555833b1545171e2c083bf8f6e324a1cfd3ab0e3a0cfa1b7c48106de2c3c63d8aa9039a40cc2c08c9312f21a2c34496c316924b0462c436f89021edc19fca6522490cb624083bf2b1a0cfc61d8c39188e30fc3bb85330e6e30dc2bd871706de43b4344879b12f2073c6218bb71d220cb4aad433f867e1a243cd8979039e18e219fd58d067e325c65a8ca318ce) (ReplayFast.packedGroup 6 0x3fea315c57f07e71c3c503430981860f541c9801f0d561df420281892aa239d4138882d0dee1bcc2db8309276a1a0471383bd07e6324c64a8bff170a32441bd888d043e323c83c91df04610fce2db83f30afe449417992df28ee5c6c85643f3997a327c4f58c6287ab1ed4061c0c3003e18ac55083d518f6325c6458c93177e14b438d81230e5a4e3493b43d58186007c31586bd154212d427683d50e6e0fcc4b88bc1179225b45de853311121c349c688ab1bf24c321f9c01f07aa1cdc06186bd096a13b41f98533271a220c45588e912fa2a8464289d513b216fc3a885bc87e7007c1ea87370eea1af428d84b501860fcc31587b909da2d2c4f189e7193e0f2c2bf870f0dae163463e8e0121d214ac4be919b111622bc4798df88daf1cdc250867d07be3a145c386990f3e1b5c48646bd803e030c31586bd18b2322c5df84990fd3324c3878aa1176231ea35ec01f01860fcc31587b92f8e19f43bd86a10d791d4638787568d7b1cdc2c68aa10b6638e4bc58ecb0d7a14cc9c688ab0b7e066caf68f828d7b2d2c0538c5a8c570fcc061801f0b1a2a840c483df21de1316a468923176d12de8cd890c87e71314046877b07aa1a84061801f096e12843f191e50c560fcc250808d0d4247943bd87e30e6e1af43f4808d0ef61f8c25086a123ca1cdc35e8533271a220c3a846bd96ba30ea315d243011a16bc88144b7898a0f54061801f0c561af425b8c591872322c6498bbf09320c5c1e0872d22ce606477344b78e6e12dc068985324d212541f487a3113e296225bc4b717821fa65db89cb16cd12de25b8b8716ee0f0458344b78e6e1a6425b8c331b3a30ea35ec01f01861314046877b0d021a84255913b097e163455091032e3657b47668f850f2e0684877462b811a1a0435081892dda46bc31584950d7a322c6498b850d323b9a35ec7e90d7a2f04c168b668d7b15fc38788b10c821a645c38b7f16d60c5435e48b18e1e1e7caee890d180222ec50347e9993e60b45c74591833a43ba262c0c30f710fce6498bbf0e5a1fa21ead7c70187007c89a84c507aa0fcc2c888b11872322c5df87b720ce030c64a48b18f6e22c459a8bc1176e2f2c65788a5116522c683d8b4327fa1c5447f93990daf221c4be8c7c8b230fcc33f84a11d0a1edc2c88c8b177e22c464a45918e6e19fc2508e850f6e41ec36b8b35179616445b346d78e6e1b5c6508533271a220c38b46d78e6e4ff438a88f927320784aa38b8687e719fc921877f086a5bac2e6871f08764f8c3168d0b2b8a4ac21eac4c5226a007c3db83f3110a0f546458bbf192a416c061c0c322790f565208bc1176e2f2c1e483d50dae4e62520d16b1481221692186a11a8a48221f9c51b2eba062421a844707e631ec5c28c3910fa1edc64a43f38e6e2e9c8be888f11222214486897d0f462d9c1f98bb68b231a642c8478d8af62ef23a8c97d174d1c5e4be8c868b974e144be44c5a26a1c5c3db85cb098a1d442db8c5916920f9c59c45cb8f6e131464a8c8b177e31645ed87150ce645ec3c685cb0d3230e4b768b848e2f1edc38b4b5f87f23002583cb5f160e2dda5afc7370d3245946ce8c328e2f44d4262871720f60f9c2db8bd716be2f044f58bb897af16dc6328b3916a92d7e38a904d2732316c59cc0a72d863aca38bd135098a1c5c59c8b5ba2d62edc1e48bca96732ce4520ca41168732846228b07862e0f52520c73727fa1c5447c939903c230ec3d18b5d07d203449344717898a5bb45208b07079e2f045dc871716cd29062628a4116732f045dc89eb17952906b7684c514812c1e5eb8c131cfd29065208ca118ca1c5c5c84a4191622d6c62b44c58f6e13123f4cc39096e2e12262c7e9095644ec3bf818917c613123a8cb3916bd131664a8bbf18b230e482d87150ce60c5c3a884c5170a0994b668b488fd31edc255913b097e06245f194bf07c21fa48258eb514822d0c5dc8c65186619d418b8b069483412ca9780a716aa2cd43398715062e29043e847e98e6e12ac3bf8e9f2d9a09843f48bb9186612dc5bf47e98fd22edc5e58b670792478a3f4c73722d61fa462284b717211fa633987e90e2a23e43e891750d324eec5bb4ba7974e30da89ac7b7226944ee02880570fe944d65e6801f1982325c827d3fd11fe221c4be8c88982f305c6604ffb977a32141bd8bfc9d432cec1fc8b309a0b3d9c7fd819b1d4d340e9d586ef2f5533de75096b11fe533aeaf68e6499cf0eb49704cdd8d42536496d952a897b172434a84bc99b72f04600837b193d18ae39b862a9853479c3f448b18e2a4ff49cc8c2886131004b7691db11620f9c1849135267d333e35092db0bee4824a6c4c5798ae48645c34c57ae762dc2614c8f903c22ffc90c8b84982f0f3c5e64c1397220fe46054b39879e0f4459c4a7d94fa56425f2d16d2b212f6e1e78bbe979f19cc5a14b5b92161efc5ad9455179d2d6e3f48c5a90ff51e4a33945516b50dbe43f8c79179a0dbc64b487f90fe2eec8d08c6a96bf2f6c1e58b5e9763048c2eb4a3f980228fc63e4541a88e2ff2145c4990a820f141454ba7970612dc5de4b61878a2d2a5aecbc1096e2e1a578c8a51222518251fc269193d28d666d82691825260e4c18c628c571cb439c8c1c85171b4c1454227844e18acb8849cb87e6272a4c1d27f18ad0036b89800c92cf0fbc60446d984ca)) (q (ReplayFast.packedGroup 6 0x5d32391c72316ba448423c910683af075c40087cd009a012c7cb8fa31f3a1d5444c4bef974e40b423b9018974f11ec23a901a8e4711ec5d341618e4638b40b04817a3822fbc272808325e5183e40b868d0c1e3f9c7f184e49583347c6c1819b1a99000e0b3800293b327647c6403f807e13941dd8ac10dee1c0ca074989931224246444befaf6e4c3c2724bdb81ae09fc9f74bd7986a31d4a238bfa82c33fe40b081651e752e9e23a847d22252d9e03591c723b12d7623b847f221927564ea909c968700e401e8f7a9673091cbc24b338e8a4b8c69088ae960f3f545064af1980632b464c8b3318dd293e2dd819d1f0929062c585890115281e3e988310816442a502c04b00923b724ffc78d0b7643ba4f9cbad07822fc24f5d3491ada23da4f3ce631cf5278e5028f3293b33c9c0cd8e6a93ab42ec7d98f0f20de41fa4e5cf0d1f6241bc83e4995858a3bca4b8cbcd17762f045d68bbd0e7256d24b6c1e9246d1cd66538cad18de326463f873523f614b4a0c48d3968e2d5c5a586db1d422d5a455c08d115520d612791c8844308847a447cf84de2caa070c0c30efa1d242a1869f0f661ed4bfe83e112da54745f180e124f6588c25881b7037e20d4a3b8e652bd64f4a070c0c30f6625b4a8e8be30a6a150c5ad87b50e925ff41f4869f07260f84bd0877d0aa6069c46985b9036e06fc0e0919d0d8a09849f891c301c225c48f440e19db63a647f98f5d1e0e33dc7d390730072038449d84db03fa235485c90b7212a1fcc23a82390f9d25c67fd871b05fa261446c496d8186150c5ad87b507260f843a485b5028a3dbc85e91e902463fea4b3ccb521e1248e0408230832b065465448f381260eec0cb48f18b9e59e4a64837d17de24fc6c548d998860dec5f848d390ea51dc2b848b398c60dec5fc430f861e31d241ac7490ae21b1441a4145826e04d4a3b81448ecb1d942439130916320c40cb8e05004a53243b38b62915f15bc9718571090e542a455c2710d163cf48048668913f43bc2aa8fb6913741ac77e41fd81fa07f426f488b899648fa444ca4f237921a60408d5281971a3406547e982fa163a3c6ced50e2f1e5c80546e58ede28cc76a46bf9e6e5a12324caf1257d172e0379194877f5c9c8df43098e761afa09ed38d1ba5030e00f813d0612030c3da8c928187030c09e8c6b177e1d3c1df81890fd10efe09e8dc6861304f418483bf027a325c0618c6b177e1d3ca30890d11762a841f98bfe874733941348c24827b04f43d98308827b172c00f813d07462f345e4869728c224344858887112222ec8fc95f3178206245e68bc912e225b45db8957177a1c34a83936923aa07440e9846d11110e8e09e801f0746172c2a0897d11060784be39461272a259c6214541990a150461b43a3803e04f41d1874f0afe16340c48e3f1c761924af988f1114a555c64446498afe1cc46518c7d260214ac25b43a3827a007c2e58cbf074632122e5c7b706110e8e38b930086df3e0c819819b1d9504f600f80c306de31b42998777027a31d42bf8bbb0e1e31a44be81231106175c324899517f50dbe061813d03120c6661a8c7518d209a45fd413d827a1ec4184413d8186007c5dd81a718f21cdc3ba8fab18d214ac38d897d0746487444188871116111c0f088af0f3e1e8c1b785bf0eb2190434c81d118ea234c4ca86e5063204f2184c5cb177e172c5e5801f10d2172c1848bc70e76112c44d8bc10f1a3a1a44dc5cb0186007c0c483e1176e0f24873914113fe11a4233912d21de020c043889503ca224e87585bb20150c2643485cb0612224c5e0849d0e8e1a943da8bc9268a2ef2449c189105a2edc5d683e92a222ef2434c0c31776172e06185cb18d6007c43488930fd3322c24e87e89127172c4348189228d21a63da83088b97172c00f88690612224c1f0916b0f6a32f4605839306f642fa449c189194257cc450889111761ed465e870f1232525c93097871971172e184801f11261ed42e5489390d2007c9fe88ff110e25f447c922b2be6062463e4869818631dc061801f27fa23fc443897d18d10c261848bbf061221a45e54889a36a5c243e5c2490f9521a618480c3003e2f345dd9301121a242c48888870f7e1f0c9d48bc510d22f24384857f10462ef42df819d286d21a62f38bbd112648d23a8c49d1dcd1c5ea11897c8d7b144ca4143a392fa50548be436fa4924c046394309861245ac1b78c97192a30e438a88d886df030c184801f06de0e8c63b9301121a221c38b43a38e6e4ff447c81e126021e8c1d18c3486df007c8278cc08613030c0c483090d7a322c64a8bdb06dd1af635e8c771a8e328235ec71527fa4e6447c889b18d90c266518c1706de3302061c0c30f660c221eac4052aa21bdcbd5430986122efc06183d506121d441f3907b17922f2c5d68b350d7a1c2433a8bb7063622a23a8c77d17922f2c5d687310e121d4437b86f311122edc1e4831b28ce21a447c8bc122ea12ac45e96cd16cd222620281891cea4ed45e089f317711d465d695512f622edc5b386d7879222f4927946686130c241ea839307ce41ec36b8c93192a2ffc3b993fd0e660c541bd88ff1bb6549c63d46d7861241ec1f383d5003e172c35ec0c3080a0624aa8882d21e21bcc66785b686130f54184914706120f5400f85cba2d60f841c9858d15420bf485d93fd0b96) (q (ReplayFast.packedGroup 6 0x420c26289f3008e33ec7cd97c7061e3fec30585130f4a1a5ca8388e119a101ee0708055066e1edc0c489d72bda0e4c3c887970cfa16a40c1877f007e030c49d96c32c0e584ca5f98390e4e5b3493895eb08161c8444981c50ad60dc403d819d11323d8a1b8c40b2f8e0c3c3d292cc866f00fc2dc40cb9952576c5e14047819627cc0d0804683af3aa40d08f6882c333dc72f816080f701ec5eb40cb9faa3a8a02ac03f0b65011e7928f4b06e23d7a01fc0c3008e1b1c02a803f00a6051c0de81b3020e350c0eb403f807e1e5c1f081890b6900fe02386c700aa3d24358867f01c2030c065877b0f6e59e4af6825f030247442e594e1036e0aec01f95771fc615ba12fc0c30cfe3d243bd984f0f2257b43db87d32e8e1d2c8e894e1036a0aec96d97a682c3278c7f940cb8f7218d4312876b0c6618b406596eb25c5015626d84cf008e1ac433f80e10186138412f85cb2b265384a7781b329aa5964407886f18ee058468f816d309e1edc26f97470e96015212fc0c301c2011c35884cf09c219fc19b8149037a45a496d85630ef6613c3db87913076137c12f8d1f2745158e3dc87450c4a1dac2da877f0a6a06243b2953e89c31e5c10083e707c21ee4157876b1c42351219bc4cf008e1b1c358867f01c2030c0b0877b309e1edc3c883932bda097cb2b92d3011a347c1568d4d2e8e275c20596ad086a158c44989f31f36226419b91e884bf136c33f8083010201bc66f84df00aa1d2c469974682c31ee43a2876b02872fd42da40559c6a220431b40478cfe0384061804700aa050cac981b7036a06cc12f81610d6a1324b3e8f4f2b9205b44a791c3268e1d2c683416183663e3c62987f10986058212fc1b329c2564c02a89ab0cfe535426b84cf2cb221bc12f856f18a613840b691b71aa1097eac9867f01f6135c36786a30d3a16d4116879712d9050e02380e104be050c43a81d70f6e16d40c483e116f5050e061804700aa050c3db85b50efe14d40c4818317c61cd20b0c67f0d9e1f740b0865a82870384023825f13561ee43cb95ed1cba39a4123861709a24ca41b182b1099203843dc95ed0f2e030cc27867f0aa6069c1c9868f00b2131467b8cdb2f8e3fec5f286db0e5a050a347c6b50f221dec02a868f0e96130c47888d387722c92347c8250466174c4a746178cfe3e3c62986cf0fba33ec26186a32a9e477411986170461097e33f84d709b6314c36786a30d3a1a3c3dc85b51f9e06241b183e104bd1cd63a285770ae2562c3b38c168d1f136c3cb932906c6097e491960e82c326ac33f84d12ca64702023c0470366011c0de81bf05d621d4070816103ae1edc2da818907c22c1a0ebc87501c247443dc4161808e06fc0de81610f6e16d40c487b716b60f8417580e11faa437a0b0c67f09ae1b3c3478047037a314c04984db037e21d406181492e5226ac07087b90726613c3cb823d032e23ccabb83bb22160c4c24b95850e460584449873482c325c41e5816105d6395c4af404783ae011c0db81b505d5011e33f81d70d461b3c29184d10a4a030cb9489ab008e1edc7e785b525c625bc5f1919d2fae1dbc520908504bd011e33f86a30d9e132426884d7135612d407080c30f721decc2787970f224ca496980592bda20c42628e5d0432011cb0497470e562f941c98cf683af030cb9489ab01c2075c26b84d10a4625acac9967d0ade31dc97184632c6e1ee490680330736613cb15880b11a525ae0eb852513560384b56896b0f6e28aa4b5c4d701c21ee447bd5ed23a1075e06197291356038462981d72b2653843f880fb29aa136cb2b856f18ee4b8c049958708c6483493a88f68fe319fc36789ab0fba47042b7865b02f61edc6c541d781865ca433f86cf135603840eb87dd238215bca3b91d10cb71ee44b592fa83af030c33f86cf0cb2196c4d580e1034e136caff8d9d309e1edc3cb8dc70726420c3db80c3072608f4aff81c5076a1e5c3c895ed0aa6069c0eb8c17149e0a0474c8edb11c62d0c4ff8bd30fe23d6a0ebc0c30aa6069c3918e99047a238c5a189ff17a622640eb4dc78126281a6cec1c501c228ae2da81890815257e471873512e2257c6ce819d1eae16ec7aa495fa4fa00e4515895e9b3b3cc41998fe49b1719fc36787dd0d3a362a4cac2bf1329362ebe89376939742d44e5909a9a3f1e0468f96d09b0741f484d82c11e1935f6175984d29b1354e11f8245047240fa023d003008e4032449c89321dd35369b9806b246d347eadb82ac99cb015c20d8d0a999f3a3c7a6819b1fb53306a5e856e996b1d2c2314caf8f025f02023cfdb1fa2011c73b48299d7e066c7bd47f1860649f4414846f08ea3efc3f888d51ef1329e80b927d1afa35ec4a747dd8cfe3e3c27247d58faa1f720a1ccf71d32050c4ec4c978cc2445a157c29b055e19a2431c0351656218a643c1b12626141a5b1c56f00ae2d8a63bc6e70dda15c230acf870c2a4492639d11d1efe151c8844c2996d65da45c74b7587262db43fb8b7497471cb45d14be599b65f1c5f2830e96eb3e7c5b54b6da1463c548618fbb20de421a0a1c36b02852d965ba8b7116ca30a45b648f38e0614e44794c57828e0e4260bc563255d304e3c990c707bd2d760a496610ac24ad4ba64a4f812657ac8c849ff9f263fbc7fe8fe120de3bba3eec7dd21da05747914899949e27fa400c1c50292) (ReplayFast.packedGroup 6 0x6dc0da81010d861b3435b80e103ae08240f68181030a35141d88caf084200d43dc83db29c20794b93815505ea5cc4aa784632c8e13b43918dd90482433c7fd8c7300163b3c88a981283db080436186b707c20f7c0468307054a5d1c24a872b03da433a104c0c3001e1b2403c9563036631dc8d680e10d8605b43cd87b883af030c00780792ac606cc104816d8186003c36480792ac606cc63b91ad0ade015c0db81b52bde04040e386c30d9a1adc070920d29c2564c0f287b902da196c186825f058a16a45f18dbd13ae58843348261059e075cbe3830f1ff61a5ca838dcf13e63e6c476851318910c3602b8181030a3514abb843d190e334c9798668858b003c35b86cd0d8601e40d980c32ac615bca70810103ca05b432d86c918ee46b407087b904be16ca0ebc1d7217d07b6be38cdb08321c9203cc07903da0b14a3b90ac858b030c070807903da33ac00786cd1daa0b143db8ca90d6657b47fd8d04858b1b0c36486cd0d6e1ee46dc83e107ce1d14a8590492dfa06240c08185235e15b453385710842138c0a384b308aa07520f6c079001e5a2415195ed12cd01e603c800f0d861b2436686b701860c340298149028e06f416287450f6e16d43bf8535031216a45f18dbd0cd20b3cb9485b909ca47042b691790ece07540f6430d80f2003c36186c90d9a1adc06182c50e8a1edc2da85b90efe14d42d48f490ae215dc27286690b121d9c672841b03d6591a162c0e10f7223dc03cc00f0d861b2435b80e1018603f4b4494bf052a0c3403c85b50f7246744b78a41209101e63bd808d00f1082636480e118ee46b408086c30d9a1adc0f2816d0f7218cc16282088cb701e42e885cf036a49b4231407981fa01e230ccc5d17862d344308ca48c2f0c1c0468d3a88331e94be343379e6a0dac1b48f98858b222462f42098ef603f4b8b808d27a5023e01e803b20c501e60fe971a80b307bcbcd40558cfa1dec19b403fa48a4372007c03f01c2030c02a867d0f6e003cc27915324f60624333865d0962060c02c85cb2b2653840d986bf1a4a18cc40a879307be3f14afa820926fa18da02cc059018600fc00780552bda49ec3308189309e1edc3bd80e12dfa349403c8ceb25c20f7cbe386190f4901e6061803f001e015493d84b10312613c3db80e1016e1facaf5861680b3003c061803f24f61974333818900aa613c33e80e107d206dc0e081bf08160bbc977821d1a4a08a40f480591b6a33aa02cc7b7072657b474c84b10cba5b748a996c3016e1fac1408083102a118c3058edf07263d0cbe391d713f201e2007c0550f6e00fc061808f0cb6016433e81b30c6606d4af795930726154c0d3800f07be1064bf38f671e123eb484b8ea711aa0b148ae4419836a19f40d986330762499caf794e12b26069c5ba8b67045608c40198d112bbe3fec2208614801f0e4c9348f5316ea2db47b38f091f5a425c20c907902ae44dc0074059811e016232dc08f00aa19f43bd803f01c2030c0db81c1037e33ac3c9929f07be102c04686a3293e09b4ba39047056918ce3cd95df18ed023e02a867d007e030c04780fb29c253540f2814718ee15bc3cd81b530724ab48fe92db006232d2047c0550f6e00fc07080c3011e1e4c31996fd0cb60f7ca6c9119253e2d7476a92728cb7024c3bd808d218e0f6c14d874b10621f4cba68801166e052407996712d5a1a8c6be84d914962052319c0930ef607041d6883107be304c503808d0e961a8ca4f822f14960204b46888b297d185e76a89d6826b04dc09a807f2c69023e02a867d007e030c3cd86e7028a259a02ac03f01c2030c02a853522a649ecb11818903060f840478ceb03661ee435f87451f1e1dac2b8408f87c2198432a96230a6a1dfcb6191172c0e1fac4cb9271010602047c7868718ce18dc394937c80f340e48589123223611bcae6405580f206dc04783e1036a01541d883e70d020ad45b39269036600fc07080c3034e1ee451987f716da1d1408f92b90ae22ccc294978f16ca158e89b8f9f1f59023e02a84e100f206d4af781b7007e069c519808f1ee913865ad907b075f09c4c0f407980aa016601f95ed2159015607080c300aa06d40d9983925b61ee451994d50e8a22bc2b886252a15015606180e1007e13843c087b90e8a01543b7876d0ed234844349657297e1a0444280591b720aa4b7e80791a8a4ad429b844113ee222c367405990d2595c13894bf1a42024cb07805913d601ac0a392b925c5015606180e1007e01543dc874509c2024c2b183e71b720ebc1d8811f05525bf430b81bd24ce18cc9298885173e52fc49181f48c6725c47c390cf066a419230bd6fd0e8a07140bf857101e6350ca8545638186038401f896700ab01543dc44e1812600fc07080c316b65d340a483e10f72381c3a288b087373e1c0d08ece811f42f484f8f111d6609140474371a6e65d5c11943378d6a0aee07f88c680ab1d140a240478d6a32ea01fc03f01c2030c0d380550efe06242d480470d424e2489d884717c60cdc33e87b70f2e19a41c995ed00f6102c58388252b2653840da81b30576142c3fa86c72c424ca41cd923d098a272c4ea87a5131101ee5f188cf105d011e02a8189018614d401f80e1034e0cdc3db8797072657b44eb807b23a2071cac994e1036e06d40d986bf057615bc2b884470e96118c019822f05d6)))) (q (q (ReplayFast.packedGroup 6 0x13a43db8236824313a405f90490002019c21486610ca6155ca2e88cf010a565424884e50241155e05f973d0f2e13a411bc00100ce10a43308653046e13ae27285b889d313a405f90490d8e57da274c0bf2092000438084e906ba56dc5768a8489d302fc824860b000213a4b9e800100ce10a48de87e489d31c042e6879715c224e42da8ae7133a155a05fc12b017d11b66bb97ed2f1a2d3a11bd5952bee24e2094d1bd024356f43f240bf846e363c11b800100ce10a43308653017e13a443240bf846e04843f491692b92373423688f509d602fc3b68067007a10a437986ff0df217342e785d30dd6446444d82551cb6524c195957f2bf21f243f381289137198c32986cd056513ae3b684eb113523c603384290de61bfc37c85cd0dd609541a68e5a8253019c71c8d55025235ba44dc0670852198432984e90a9f000443244eb817e174c07f91690a9e23c488c94bf2b920a0425a8dcd11ea11b47248067007a13ac3e480191b5508de3db823690b7019c2e68d1d1b3e30ac70642378fd21b343f482371276198c32982b70eda1f64380836120f6382a11bc5b50b721b3449d80010de6196437f86630ca6173c2e986eb10b60d34abf82b51b4645dc8d3818912f608dc176891d2486247c5078930911302fc6bd80e91a25219603385cd2bd1216e33186532bc238623f4d5f700022ab23f2c0670b9a600c56347d980ce10a432985d304aa506a343c6630e02194c1b082b31d8d11b623680668bb30d748fb45c595da1c041ae8a8083f3454403384290cc2194c27285cd1bfe367c55d8a8303f229c2234d07714ad0c16acb893682cf059c3f28d8c8093013c0248d388243048442d40018b8a000423487010b9a174c3b795630bb20d6c18290711135176600085d18016077a2e2c469023e3af400044cd97c616da182c00129aa11a2000c30500010cf608f858e8003000419e86e5127638146c7819d1aa90cf62348001091e047c26687e90d0e03fc38092f706be002c19e44cd899a2b422abc97b07c113362e78469023e0004247865929621334048917280030004182d5fb08d100065688001001611a438085cd0ba6024c3b7835d232e0d7a000c067085221943ec84690e9e00f437986ff0cc6194c2e785d10002047ca0785890b161b948b480a50aee118c93680af01e6536477f82bd060a0a0411a90212c1e23cc12a888915ca0bfc50891c48003000456843678f6a08da000c4692536173c2e8931710ca1bcc32c870129521dbc8b48001046e1ec43d78ced0cee1c041ae85cd0ba6085c8cc4001ab9e2224052806708521f642e285cd0b9e364c6ac8e311bea38a47258d3d1ae213bc12481a900024bb42ab8b1f16420d9c2ec91f290cb1dac23442a9855231c2234c46910ca377443286f30dd623dc3b894e502025dda47bc86500ce10a433086530eda077c00588f709ca25c24b5c7010b9a174c4b549719c8a25b638085cd0ba616e44b5c08d0f2e370a432c469130e25ac824973d0de61bfcafb926d2d8215b400f810d2b2e21924b5c12b08d123de47b8468826f095c1ad813691db23b46c644698cb2198c380846912d641240ef81a7001606cc0db81b506be34dc17a8d4f138125ae234895f8cb2194ca72810302025db2494c1b70f5d11a67228ad10de61bfc2e785d102d245a4afb8571003e248cb16846924da02bca6c86590ca66212491c6ff0de645a42b895f70cb2198428295972952219666c92551a7905a66fd808d1bc1059e0b481671afd00664048865003123de467959491e701340258d5e91e30aa449448ed9a4e067c7014095855a0252470c1151ae523565a58b472b6a2d12469c29f2a6902b6af28ca880ef01dc7f8814d1fc901de11e889700ee053405648cf804a01c4098474d81fe135c9e945fb8bf61d32463c4d118a522ce0c994b9237507ee14281fa91635fa438085cd0ba60d7c154889bab26085244cc07500e6337a444c8891afe056c6ae488982b205946b148858d464d1a3f9c06b1ee608aa13ac275062104fe3f9813e90df2c644848b0c897712ec63a4861809a01247718ef50b763bda417c67b2365203e31b8c529003073c90347fb806e05323f8c65f0cca195c7694793ae9e3dcc13f476589a216e239ac6fd023660ea393caff16320dec58045e38bc64d62372d6091a2636040d08d3e8db34b240e68afd16322c5c58a888d16011a3e3c0843d0d8619a2343d5a31b1d1a160158023005209cc68d4055a8fa015232dc6b7054918ce2bd8c1c899b135cacf446d88da11dc71244b989563cda20cc4b91429000e0018c1b173a3fe2200c18500690f7e4ca889a866f1cb4a4c875a861b3ddc0cd9014858b2e8cbe3425f91662ee2120c40104ee499a104c3f91705080665e8bcb06f6302a0f6c2eb1fa9075e27c856e82db0cdc79a8fb106da41f2070cf6d1d5e066c80240c3878a1b62007c19b1d99002e007800b19e2030c007800b04b2315c0a18c770ade1b0c36486cd0d6e04bc1c9886901c21d143db86e50ae21fec37d86ff0a6a5d1c21e816d19d60f9c94f830727de34ea0b6d689297e0a7c1518685099a4de482e90f317d2438a0a1c76f240903861c989ad00f31d143db81428017003c06180792ac606cc2b7816d001614d48a996dd0ae21d2ca7084628017030c00780792ac606ccaf7816d0d9231dc8d6856f00ae) (q (ReplayFast.packedGroup 6 0x247a4841880d3198c32982b703f1006600486630ca601a415b8019000e000403386590b9a174c3dc86cf1bfa02940fb9605043246cc195813711da261c23b8d3300ed02963318653056e000437986590b9a173c2368d1910b613a48258ab914de48b490d86d880d30004003801900ce10a437986ff0df217342e986eb0f7201a41ab82192b86396a034c6f30cb21ebc00486530cc60ad48d3401981560026aca8007800e002400c80a5011a5a9c3808cf109220d7c0348aed0ba202b2052c08d2d11006600381df17c616d2004c0070b9a01a4052808d001200641b38d1910b613a4380808d02410026329808d0cb2378400440a580d2001c33185cd0ca6029415b80bf06ce346442d84e90e0204861b383610ba2153a05fc0a501571b1c09440a58cb2194c0b486cf000e03ec03486630e0213341ae95b72c1d01a600380010de61964906892903bd00662488006801312443674007800e002403480190dca029404696a717a202ac57680ad800217342e78a8715122a2c53581210c1a059a055c08d17a25a9c00085cd0b9e1b340a195f7015a2f840ca40a5800e00243668128803300643cb838880d3000403384290de6196433086ff0b9e5e54365825b2bee3d242438ca90d6633a4664856d0a0a5bc4671844b19ad012604680010de613ca00cc0070d9a02340948009800e5a2400385cd0ba6524c004870106c2023405f8aed0512001c2e685d329260024380836102d21b2418380bf15da18442e7866322560004033842908d60a0401e800b15ca4a5c8b48ec11bce12d405288f31b2e35dc00c87c88013001c07e85cd0ba6524c00086f30e020a8c3cb87b907ce0f8c1af94352e3d001e033803d0cc6173432982a90092088415b86e511120d9c2368d1910b613a45a7800908f202ac2ed8d151a820c0c0af8827000e5732004c4e900ce36bc6ad8d2f292208fc004815f1c4610bc034454f8b9a2d3c00085cf14d629d4539860d2921088615486590ca605a436740498f2e000437987b92ffa469c2a782a90aae23c40fb8281041a1e5c32986590d9e05a42dc85b5135614947a78be3264e08840aa81370092222432986590d9e019c01e84290cc2198c2e28fff194d171600092730b9a173c96481cd161a2c6458b85311629155e3cb86530cb20aa436781690cc60ad41c4c0010de61ee41f183ad2ff90aa615486c70b9a198c38086530ba6155c15b86e51e9231c41b085b907122f722abc0010d8e1bcc37f85cd0b9e155c12b86370926121cafb856d003e248a2abc2a90aae198cb0742a98f2e1b1c15481288aaf0004ba842a98aae17342e982a88aaf1c04a45835f0a9f0004379879709e71ee46dc97fc851300042e685cf151a2a2c5438a8914fe22341838a7882cf36bc1448d2e80ef059c4448067007a10a4476898715ca053403b897f1c1913ae04680010b9a173c09a896b02ea56cc041875289af124c6f244cd800217342e794e5010656ca248c001092111b633186530566019c21485cd08d90d9e38085cd0ba60d9c10c4389811a0e22248d4e12b26337a1c4c0010e0217342e98c7106c2578a1b3c7d906b90c160009602826f00042e685cf15622ad45578389156502fe1c98001800204dc03792df017d08de1e384f2800304dc710805700a600041824137817e08dcb3e8136846f08dcb9e8136846f02fcbcb813683f312447054137846e02fcab18137046e02fc3b780010cc61c042e686530ba653540ef9593056e08541ad81f928ee0d9a11bc2370f6e02fc2669049026e000403384290cc21c0432984d709ca57642ec44d7883202fa248c0670b9a1242266c95f017d12467258d2d1b9636b21b3c137017e00043318701036e0eec3434137817e0d9cb3e813686cf04dc1b380bf0cb2194c7b24419899a077a1b3c76b026f02fc37986eb026e040c1b394e50ee10d9e05f81370fc2564c2484137826e1bcc37583670ee233c405f43678d9204de329813702cb1964367413780ce10a41b38137017e1db420c95d902c9106645881659e9225b209bc76d017e56dc09b95ef00ce10a48de81650cc6194c15a8067085246f46ea8df11b5638bc69484191aa90596c1c80be826f1bcc37f86eb0f2e0f8495a81de8243019c6cf85db1c1902fe05f95fb024104a67a485b88243048409481650002353c2e2412982ca02fc03384290e02153c09491bd2362123c07f8121026e0d741ad81772d1504de2e685d3026e135c5d7821889af04a403384290a9e46c409b80bf02ee46f407f81650ca61bcc33186f9056639ca09bc1291b1e04a405f8067085217342e984d704320a0409086eb0ed63ce4000813700ce00f42e6892d155e2a9c21795d089af00040b2812117b904a60b280bf0e02048409495fb06b904a62a7812909ae05943318653056e02fc3b585d30b9a086468c885b0f6e41ea274c283050e34520b2c1651c890d9e8de854e846f00040338429237a21920b2c1652bf602fa0b2c0bf02ca144408f87970af200041b385cd046e173c9248aeb15c62b4c57985bd0e6e1c449c84237921624443df87c30b7a5f6a0b2c1210e0204a46a7835f0f2e019c21486610ca60f9c15184ea826f057c09b41298ca6196409486ce826f05946a441298ed602fa090c76f017f00040338429017e41242748121026e124411b8128826f1c040428136846f) (ReplayFast.packedGroup 6 0x159c9f0445d88ba1e1a545c5a703212a1e14381a11c452a16af5811f1b0d2a0e2d485b686930d24279433d867a165a53cc1751ad90bfe17f8ca294eb04540d993c894e71964ba645d1ac261744a6c4a7187862a72528c25d14a125864b08ee094d731e463486db18d921562dd90cc90832c5458d8b0b16222104586464d80162a022cfc67d0e090ea61f787390bc222942cf864d0c8a21541d44a6587d21b6a530c00b156d234e1d68fb48a8f104451482ee83b307649678547223d20e641c8ab481fb03f44694a5b823e46b22feca610bf908de38482368c231844940448f891e165a52ac05325d1293e9a9977494971d143904a418a5a04f24e2d3a7138a036a425d6a31986212a51fc8a52b6106ee0dd8ed493d71adc2a74195832a2b643988af690c720b4b0f84648bff199c33284f303e617fc5cf886302e25f42269c9eb1705131e26984c70a9d004e07284ef002528ee384954a947319d45e744cd956e2aac2668aa69467169c2794a2b8d4243ea3aec41f0eb9285e2258e86942b073cb6b44f789ee32da508c6810ad9283e8f483c317e1281e55f96ef006908261048bfc93ef1a6400449f38cea19cc5ac49eb96ee2dac1348b8e93c755f41ae49d796e22de45d249cb8e260c5c1e18787008223e43269810938f1d145958660938b02742a748b79bd62a3c5408a6f155e1ce418a88b69307260c61940bb81762bda4e1d45d1371094e04082532705270604c967a936f16a48f88a24913f227c87347118e261c446774619887a1862174d31105d2226a4d6c0f9264d20a6414901e80ab2444907400180020152342c0010d091d36000874c8577000415d473580021cd23f8c0010fe120060008800934b0004909465b8002196a347c0010d1d26860008cae933f000460b499d80022f6a0fec00103f90abe00082ae808f000402345a1800216824cac0011ac1025e000809693270004728421b8002086a4c4c00118a10d2e000834a930f000473742c980020b224bfc00114c925ee0008c6692ef000472149718002452a4b6c0011975253e000894e92d7000474f495f8002389a4a2c0012ad524e60008cf2812b000404a4937800260ca16dc00105b524c60008976925b00044a249298002271a491c00120d9247e00092ba923b000495b42a580020a9247ec0012f91222e000888a91ef0004a8048f580024692479c001229d0ab600082ac8557000415548f180025d1a476c00120a123460008e78917f000472c40a9800202a2458c0011ca5226e0008dc4913300046c24889800260ea439c0011ad121ae00088d090cb0004435485b8002270a3ffc0012dc50a8600082a08137000404d47e98002285a3f3c00113890c0600083008fcb00049e947e3800259a2390c0010e411576000855c86fb00041be47e18002346a3ecc00124111d4e00096108e0b0004919470180025f5a37fc0012cf11be6000919e8de700043f146eb80024f32372c00123391b6600096cc8d73000491346a980025b6a1aac00106a91a1e00096708cd300044d046638002267a330c001136d10ce000843285a700041694659800253221a9c00106a5194e00093ee868700041a1434580020d12321c001206d186600086b88ad300042b44611800253fa300c0011325176600088728ba70004a7945d18002537226fc00109bd136600084d88b9f000459445cd8002464a088c0010221171600091e48adb00048d74557800223f22a7c0010cd113ce000870489d70f2462144e987ee303226bcdd1151d13365ca8aa8897728fc61d449189762fea242d8750d925022236c8e90ead11ae3518dde85ff2d7c5c3403980720bfa217c4ab2e9110663f9860888132acc54e9447151d100609b87a2873f11fc6cc4389aaee10021b3c68106cd0e1e33d86ce86e30eb47894367a2aa28a42ad430d95f60f4458d430596920f4464a42f1821e2dea15ac3fd171d0aa611c823f20810a8e340826d060e458ca1e4289827648847c9425b95d23cfa121d3cb206902ee05d8a9a844f32140918bc8844312acbbd42198e262a9a024c04920b107e61288f88832b1cb4a4341698ffe3cfa0b3cab3154e059654782691539050e255818d064a17fa09bca5707f62a3a09ac30d1d7504a600085a7256d048652d82f0817f2c6c1e78afe815b0fec5b540ab9e060dc2052c3c31d150236c3689a4800f056c00340778d52089a034c31f1a69006600c941880cf1c0c82940498076090a00cc643117d002633a8600800f08ec1c340019c8a001c000889900ae014c37986ff0b9a173ca078a552b2e28f451c8a3b0c1a392a003c009000e2ecc00486cd0012006404696a70092029400387012bee019c1ad81351e920e7a033c009060a001a00cc0090d9a012400c80a50012001c00095f719520c140338ab92de63832033c0090b9a174c03394930251019e02480072b2a4542024c0010de619643cb87b90f5e469c00080090de619643cb87b90f5e16d4024830707ae2f8c20440198d92002600380091bba194c0b28491001301dc004808d00ce10a432985d3015637843cb80692836021400c40ab80ee36da052c00700021bcc37f858d1bca12145da857680ef001c00084d7000e002427580770d8e3d2404695f7014a25ac0ba8018814b174c2e68c710c322ab203bc79700110066a2e80068013001c00c8ddd0032))) (q (ReplayFast.packedGroup 6 0x23fc45d8901104223e438481090e6626cc4d78773080e0fa40d384ed0afe49843ad83f30c160dfc03e81cf018a310428489ad186d03162e48695043e184c46682cd0f9a126cb1d40058f6608cc3da8109000a031443f88f9245645d421540c5988a319465088bd24b64c1a002c7b3046604240028cab0b32031447c9175117a30f2062ca392981001620383e90f6608cc3da8109000a031443f82fc818b08cc08488f922ea22f46228c3918665fbca248c3f0c16499461b4005989e069c1458005188a30cc6218c41168230ec51c849927d6172434a82632401001617b84ed063622f41338851109e214c92b8821118a20ec3e1890505861cf434a92c7043e26fc1bb860b049217e4166815b088e11cc0718005263a21b422a88450a220314195838b0eaa170a22ac8bd24ae24141008a390f150b0e65c9467196d0a2e00585b707c63ac4840821f058631045a88c9d05163182215c8bd22b1107607f80b887473b5400f41fdab2643020f7cad5189615743e7974e82131ecc605878302122dac3da8c0903de007c3c184072f621d1c39586f7246207f40f782330d561df45ff80d124d22fc41d183c716750e8e2bf870901a249a40e78783074623fc47c8903112222ec91587c324c21d6c1bc841d0376182c93483a31202207459f8c2513e609943068c232c9e456c8c686cd05d51076068926909565d74366894f07c638ac7e3835a83fb1e0c11981fd080e03449348bf11676099433a80a5001629fa1d1c709266244e459e41fd80161e0c0848a7a83df1e0c08497a116d506ee2bf94970b3616f422384950a225bea0d8cbf107922a3a084cbfd0f6a56fc0f7961f0e92115c33687b50466541447f888702121b1c28d944903621eec8a981bb0a6231041d193c5181d06ee60893c5184d06c62bc890918224f14bfb8c268213115c336950511f207bcb0f83e90e921ed411986ab0efa345c084857912122fdcbfb8c27083a2a5a084c1b10cda541447f888707d217543948713021218cc25d84a1095a06ec0fe84f2837714a42a4843117f10426336950512061f0c47f88870aa6175438981a70b8606ec6b384550be25124616885908be182c28691ed0a52158441585dd02f615342158f910212409a22ac5d51ace4fc4af5866d03620fa43948713097647b422a81c10a0d115625685d508aa157c280863715aa20dc72d87d6897706c4b7d850b0abe267c06781fd95aa0c4c507845d17e106ee0dd84bb0baa1284b8991ed0eae443a0ddcc2d08be47b40dd856e83df0af422b85d50f6a1ca433686ab0b1a17fc00f950512061f0c0fe882d03de16fc319c1c71daa47b425dc1c10a1507be3a3877d0d8e1b0495088a708b613e44a781ef0cb223b20fec4570cda007ca8288ff110e07f428d8a8883fb0af422b85d50cda1ed400f950511fe221c2ff858d04661aac3be81b10c663b543dd84a10a3a17dc34384350cfe02542da80bd03fa248c25d968d1126533c24395b32a2a29c23ddc7130b62288429485490eaf10c46088531181d18ce15e94e1136228aa2ffc9090c6632a222bc23308ae2fc225dc26f038260a469244578eae0af43da82330d561df46018c090976264460284ab0cf6153c44083e90f5623948f481cf0a5e301c2e4872f08ae2ffc39085350646061c2ff445793221c4c3b9852b0f760c4c279853b0a7a3d1459d83c708ae4cc2440c4ab0d561df4a67882d2c3e497c37386f5144217dc05e8ae7055a22023abc7130f6a13b46018c09131e262c484898507d2533cb0f872b17fe4d349e2932f115a23ac3ab9160930b099c389898495af5fec3c44a8d89422a32566cacd15ae15ec8924ad5839e312c2794ad38d1a09bc2a7464f8056312c44e864e951b1a342a747cf8d1a153c13987ce95132fe45ff932d17f926164c28a8e8f3308cc622462b95122a543158ad2897b2b74ad88ad484672ba425e86ab080a1e641198393001606242db8a8d15322bd41bd90ce95d339d42028aea897b101435587990466002cbdd818915e10c165df8bff06f6324a119c4052aa21bdc3558799105a5eec0c4915504662bb4a9585b715d208c457b8afd160e0c1425e8b1f17f2318410f9090963f029c5a5931916a512f675c8e9d057e3a52182c30518b221fc3398901209a324413184bd19152c1e5c78b8516fe4c645c34af795d210148aa9727237e2bda574caed23b603445744afd83121aacbdd84050f3208cc5768af095ef062457684050b6e1aacbdd801f22aa1e643668ae91daa03248bf831095e32a8c5548aab26322aca576c40522aa2bae41686ab2f7602f2119c23315692ba6202882d0d565eec0c486cd003e16dc87d8d9b29c23b52119c40522aa1aac41697bb031233742fb85b715d23b3a118c233046200bc2ac4ae998ca029c5aa4ae7a3fe13449754ae58e365d0a538cb5b14e22ad2571c69f0dc91f6e3ed897a94e32d6c5388928935b5d7c61f499989da036c4cc492996b62a020ccc1a71e3e47ac04c933b135a4c9c76a8083125249cc971874516c606641d694fc925324a493987450ae214a481c8fcb03562bc2494c929034e48b499d8f1e92531b140d381928053129c0148f45016224a2570c3931ff92b666588bc506f630122d1cab71556168c54e4ad181324732563c9a1126d2aee3bd867d0fc11e1eb64868b22aa4b2c2e746118c22) (q (ReplayFast.packedGroup 6 0x564c6ee94e52cba4d1c7c4805080af007426884c9134a109c13e827b183216d2012c7b50d9a146c3a387ab0e92009413e8277104a59ec02840539542090a028c58d24e61fdc5cd9124804b00743a487b50b1a148c3a3851b08ce14943d986cd0d8e1eac8aa872b063e073c33f869f0efa1b948dd854f1262131c1de84a3094e58dc221927321623b3c01b8025030200d402883572afa0d3c4d18fc32d5a1c6415e8aa1112e1ef4893405180a25ab44e090111b7e1fcc55087f706de29ea028d2390ab23e241bc8dc9159a18e43c588ff11f222ec91584bd0e123a943ad40258b1a026c0c892211e3e043c433836f0bf900762e5801c80470c041ae401d803a0094011811300a2064402992432dfa0fa44f4900f1399014e0288023004a0644b7e805107d2044c00e89e914fa274a028c05300ae014435084ab0a1d014e0378053125e233c1c581fd230a07bc007406f925e01bc467807500e201cc57782f92c0e014c3bf8113003a015c0288141035254a44b386b5111506a6497806f119e014c089801d00ae014449d8e1b12a64b3c0ce8823035232a44b781fc8353233c02b805104a225bc8c281d913b50506497894b143225940c4887d1379014e089801d125e01440298f1f0b5244ec1e3893b119e096c0a08a1f143207349ce828b1435050649780250046069c0c7805700a2014c4b08953028206a40ce8370878f00940388131125e009401181a7031e014402987fd04b62dec0cd83ad2acd044e0898a12801f40d40078f84822701c403781e502262524497801d0f6a014402990691e82280c4da89910dae258a0fec01f1625044e02887b529f229540298243140627c42bf89e0803b282c01281130046063c00e81fd0b9624bc2d788cf004601bc05b91d0871701c402b805300ea25bc2cb856e83fb0074037805700a201d40fe962322a6149ca9489d283fb24bc00585cb0f6e01bc01194af232201c403a8595003e233c0fe836e803b044c038806f00e601d400e41338d3e153a089c92f00e20094039811300160f643db8399026226e2089c1330cfa4b2c70783d90ef601c40128073119e26344dc85a702260d0a099c07100de01cc03a838b259604ccb038aef0b5e0f6c6814133871601c4012813300de076c4a4892f00a236a495e438b80e201bc0ed8a290cfa1dec497806f00464b2c1db83ad0dca153c05b85a919d50dfe99085bc85f745c43cf42f984da0c1c35192ee85870b6c208428d8e6e5f7a0a0c05100a62b6c4ae8952802b1fbc409801502810a2e038805700ea29542cb875912de288c9618a1c84a3015c029807100ea165c2b78051223e07f60fe8a2f0afe289a0fec9090af628f20f7c9db0af627820ddc6970ea105b63b69518821319ccb9a9504819f1cf46a540c5831a062c255877f0d4219ec2a7885b129a09ec22c8a07244a1fd205dc11b23ea063a02cc059260605c4a24850d0ed6512202cd44923de158429c86fb0a521bb4a24860b241609443a586a72ee615e403f92d702fa05dc06285050a0e50742468655157e08a40f485cd0fe617bc36480592f761ecc084800529a20ef482b82fd0e66485202cc5050caa141c2e6800b03d217bcb09805901761dd455188b7154d03163639448804f1ecc21a92430efa1aac250800515a6033c01384352486001425086ab0b8a1df45698a8d0de61a0434282ad053603140b691ff08361d240f7416d8efa001434086850de61aac2508ad3086a009c1568a8d053603144b889ab090e1ed49e395b30c6e0d6c84c8085064604c20adcab309d632f2062c77d0e8e116c3008cca804f001425086ab0b8a1df454680c502b60a6c538802682b710d4921800509421aac3be8ad3019f4d64b99841b1a1616d2062c00b0f6a0424559837b1501009e3da8393217d00163d9800525b6033c21a877d0d0e19fc91887b50d561474119899d006607cc062815b2e3e529c4d58863004e108a0add74f07c60d6a062c0c5000a02f43a382330016001491894cf07d23ea2062c00525b60704b0f40c39d6205b2002c0c5000a1ecc3cc4005818a001408487b318ca2d540618ab4818b034408481bb03fa1c2418d80c481a35ec4bd0840701a2056c3a386cd220a021ca7090c083fb00140dd87b518c62d4c1e3826510fe240440e828d156506ee3c1823316821ed46218c33000a0424355877d187a4fac4808821037630e4b0f97a107d22ddc13181fd0516310434a940685171ed442c41fd986614d461d93c5186d06ee61993eb12061f0c47c922b11fe2244480881d0f0606ec61d84ab168230cc1f1904b2a562a74a97828d1d2e098403ec6c30a9d0016355877d05ee1ed43d98233000a587ca67882d0dce1cac03e8a3903fa30cc6218c3d187231049f5857f11fe23e44818a3b112248ac3e1860b0c1a06ec61f8c3b02b619ec2f484ab0a9e061cba741fd80fa1ed408481fd16a60f1c132887f117223e20fec07d000a0bdc384815b02120c6c03e80c594721ecc11981fd018a0fac22e41fd94724a2c4548b3082b7587c06890e5010a07f2002c7b30466412c00240c58f6608cc8254005880e1ecc11987b509a61ed403e800524e501f63d982330f6a0bf2002c7b304661ed40848005117a495c482898327d61e3c6424005947200143d9823316820bec13182f900fa5fe461c407d846630cc3da8c4327d6) (ReplayFast.packedGroup 6 0x2dea3bbcded0dd9015e02b901487a74fd41e947579e3e295a3a9c14126ea5a5417a42b98d020ae23a8c3e3004a0f9a39fca3f12050fbe1f7831b0e72212a39ec1b503bd1ca628d97b48b9b1b0c16d40d981b21a842e64719a11242941608f168e2f14ec21346fb8ef21cfa298c0330a61185e3bd86168d0b135434246f399ce3992378c6c312fd1bb6521893686731c3c19c40bf801602fa36bc781115519963f389948abf19942af46a7837a529234ac6fd10010f561ea82328d271a043a946918562411230bc68b0c2d1a16aff88168cdb1ddc748462f855e42622b1c86b12d905462b1862e812f4e8c04b41178296054429c81170fd1193e33d87e3275d19261b8855912ee089231cd4e506b9034ea2580d289ff13fc44d855f086518ce955894e8ae31bc437d85708c5f421c2b18fbb06da430a237c7b92ffa1d240a74385886657fa11dc23b03ce0cc446b880d0709076e43481da802711bc0094621ac26536434684cb052a10cc16995fe8c27022cbbf460f86460d6a004ca95153629b434880088c1b423c78e8fc9215e41bc86645e5822a06f49a9458584ae1794b3a94c288e31edc2dc4153822a06f40a941c994862c4ca0581df0392072e56d85d91d7507260ef940b0e9e2c4c5568fbd2bf6405401b81cb0392067c86f8adb21fa55ec86284710b0a091411d90a521120b5e16b968688e311ec23890f921a243da2c2c04b23a604ec2c24609995a0fec601460590ae4352300c18d0175156e2ad8693305d01b6b85880300d917fe5318a9c88bf1aac3ec445787ba1a2c22f85730d52115a1c4c181071101a60c680688bfb0f64b86444b954a112c55845ef860e09b4c12405980b254ea2f0d56903c900462fe85ef07b217fcb8682090bde073c1ec867d0f3617fc2d985fd18fa17844528601039e0f6433e879b03021edcb869155237655dc4d485dd0c420042300cc7d0bde073c1ec867d0f3656442d9877b076e1a1c6344011839e2e0c008890f118a09846428bfd1906390410f96cf0c161e9c64082f7118e58da2f7c5ef0bff2a9c3db85fd18fa1dec63f81df2b4a40e42d98601161a2e0c2ff83fd0d0e0edc80a46018ef609dc34385ff990a06ec63445fd8f663222129c2712e325b2412982168bf31c5c81c45ef80162a9a2f4c4a110b517760c283f313510e6e1cd90f087670ecc0d443878c5a0e1a2ead54527c240d22e7c52109b9172e384857f27011716385872d0a5a290499b938d08da0dfa1b2c70d0e721dd474883651de10be60c682f88b7f49cc56587de8b7b19646b9459b987a32b460193bf17110936758918d04da0acc810824d1429166663e8909193d01be0378ffc8b2f14b439689090c921c349c6813d06fe273c4e8846c8ae7197c3d691ba86cf1a7c1b3445f839e4554202878680b3117c02c45618ae63fbc0748e808abf197c32b80f90b9902a608f81710151156e34c93ec86cf45540e7877d0d02009437f836711e903162c68ed4803b007406240bb803a02ea2acc01d15a914c600e864e80530074014452f803a2aea294c01d1e89147600e8a068a1f00744e34367803a0d9a1c4c01d071101ee00e807a8a1300743074021803a0082283c01d0c5d140600e986089d7007482144e3803a387226ec01d11390cb600e832c899300747a7430b803a0c2a0eac01d03a9131e00e96f8897b007495444bb803a461a033c01d00cd12b600e88d08937007443c448d803a2532243c01d1a8501a600e806888e70074698445d803a349222dc01d0c09115e00e855a88ab00746914441803a1f82215c01d14b9108e00e89968833007468543f3803a13721e3c01d19990e2e00e8a6886e3007462542f9803a3062145c01d17d5096e00e89ec84a300745d54239803a2cb2112c01d165507be00e85ce83b3007459341a9803a2c920ccc01d1605050600e88da8227007455f409b803a2af2045c01d14a501d600e91b8806b007401a4073803a022a012c01d0f6a0c7c0e7867f0d3e1df4012921b286a01d4039949d294e463c2e692db02262c9493989692f9e026c00e87b500e6529c0128661022614dc18f877d039e50d429784410a721a7c33f8b250a9e294c90d92730f5e0464a4e85cd25b6463c03a87b306560504304972903ea267c5288e1f0d8e1b241a68155112621047d28243033216ec4ac41999c9a3b6c7408f3f17de2a1c11c8fe082830c7c0e7806b044a0502089c69f004a1ebc3be811282830eb4a564119876e1b92089c3b70cc2073c32c81128137264c26c8ed480e7009434f87af0efa026c33081cf00e604441db81138cfe1b9429f854e8137007403a8025286a1a7c3d7866124361ecc3da831f039e1df459288990d0e026c29781130602157c9f884188227077c2da81991081026e0e7807306025f3c043835280eb009434f87af0cc2486ca05811926a601ce1d689b880e33fa4855406f90aa432202bd0fd0b7643e2028cffd06d63e4a012c01d004a1eac3a387490f661ed418f867f0d3e1df42c6927300ae1b942a785b5094e3b54028959303be5384b5e92fd09c64f5c0c08de309b9015e00e87b50e9249cc2c680250f5645543a386f50f6619fc13d8057017a16d41d8894d13525d642338cc480af09f433384e71daa01468aa9624804b1eac3a387490dea1ecc3da869f0efa146c291846700ae009429286cd0a36))))) (q (q (q (ReplayFast.packedGroup 6 0xd218ec7cf0019096e31a8301071a1ed40e791ad1372022404085310f6e1e048dd894f1b42043c045809b066d0416180831f039e1e0408287450352292c12d84f30a6e0c741ae8551099215bc24180730a4228944a7431d8e8a1e04321410589921edc18087810f6a0c74082843d0c3246ec6d08a8306590c763da84c906020c74985847106590c763da84c90f6e0c0418f8189063a0d842db8ddd06590c760c487b509921edc180835300e6122428f85e706390d4e08183378b6e0cb218ec6b50f02062418e82150fca0eba18ec033005607ac259894e86030c7c180835d0ede0c7c80e830182ee0c042474309849e092c1ad43018ec21e04180425386ba0d8412a84dd2c61076e0bb832c83a717fc55b414589ae2ada091c68b07b62604129407b881201ec3dc41098a5a4e3447488830e1a24241348ef1252a19b42a68249062e0c743f6407b8a825f1c162807b14b214b408483a9131e262c60481bb0b3a242445085c52d6a3012084cc4317e20d9436d407b82123b0c2a097c700f6451c2c68aa1224a16bc4c180a713f62f5c66e8ecc8213002c0e785412f8e0b143bd83dd2fc6260c08481230922245434b851313f61e7c17d9147121e15e443b887b0cde13c465884472812084481286311429048e25586d909a61e94a3493bf121a302445d9295185e182cc059409180904262a097c7058a310c5f8870d121224545eb84ab0db2134c3d2869924320cdc486980b11765f4c61f407bb09e260c2a084092f8e19f43bd8ec32d86029c0848c4317e224545eb86a109564e2403d854f1882134c3d2840b104a241a084d84f130602fe05383c51031003600687b5017e2c5c00e8b1b02462c245868b1d26ce4dba05fc00d1626007458d812316122c343ac96210bce2c5421880bf02122c2a05fc00d02461d64b1085e7162a18945898b0d003a2c6c58494491e362c3a006c12316122c4c00e8b1b16324fac4808877161a19cc0068b0b0982240c3e1886f0a26170c073814508622c54216842911fe22ec41988870e26251c4a1867b03a64a543ad89750c160924b1b85eb2482073c0fb80bf03364c6c57f41d396321ccc580400d82462c24586814508622c5458c800d161e076c39797ef162d00360e981231612007458d8b1927d623e49159307001a2c420edcb19162600740918b0916364fac47f88bb161a4a5430581d3028a10c458a842910de1dcca248b17001a58dc2e48b11039e14b48cd8afe83a700743dc414582462c24589801d16362c649f588ff110e21bc5868713021247542a48b0b161e14b4bfc8b10803b0074589405982f2076a00ec12316122c3400e8b0f0af6016458885b3266e449458a858d0ec21d9c4b9958d0916107c48f405980b22c3400e8b0f0af6077c0918a570ef60c2435087b70b1a40d489287970f2205148778353033e01fc3f28ecc80b300740ef8a570dea19f4184805909561a8437685ad021e1edc0a2cb0d161e15ec2c68f85206a1e5c2c84059961a0074587857b14ae048c58483090d722becb6180a70f6e1634766401d828a048c58483090a6a016458b87b3161a1edc58c88b5162a007449541a58cc25cdc2ac41458f662c740ef812316122c3452b894712862c442d9852d024a4c1424c87b72072228458c886f03a2074c45d870d0e5a3054778836517624a5428a87ca82472c342be85c1028a1a242d78a571c1e57b457f81231f0d05163f08b1d0b8212942be878116262c3458d8a570c9e2c2c34b82d5161e14d4b1187e711fe23e4481883303c21fe43cf86dd0e5619840a28aff017e048c42e8f7103ee0f9c32d81a501460ec4c1247e796361c4ca08943f28e62bec1de80bf2ada2c5216ac713273a1cdc98082d5121650dc3df819d287d193e2e0857d0c9e12943ff801d24d5193e2e084a50afa1e04350851b14221ffc96d926b0c9e02f23f0c67f0f6a1704252857d0fc21d24bfe87ad03b11f8643787e1163615f42e084a50b1a1a7c0128a1107ce113487747e18b82613c2d787b110ce56aa2e0cb0d0b821ed45888b1d0f6e2c6c9c58739160117065868b110a5a2c4c2be84b5128e250c58c886f0e1a170458e872d027a0dfc9c695b508d917065898b19004a1ecc580872716361ccc9a5457d8b822c1458687b50af9170658685c116361c4c58e8b051d6e201458045c18f6e24aa184cb0b0f6e1ecc58e8b0d16322c4c437891528c22c2448685af094a2244b1185ad161e1bd4c328309162d00363d98b190fc22c34255869f001a20b492f8b0104d22c1450880bd0b71003658684ab0d3e170408c8a1103b20eb452b8b0915f63374186867b014e2c540068eac8fc32c34255869f24f64f3c22a85c085ab220c44381e111fe4e3a167c35d1372369408d867b0dd90ae616a8a09059e01ac15c475d839e1dc43a18f88856b0ad465f44458eba1112240c6510901076e00581da8fbf4e7c3ef819d1dda3f7c1608fec8fbf3d647a882c11dad1f6e0bc8d6c84af095c3c086610fb51f3e3e78fae8faf000c5d089d5033e311c74d8e6d1caa297c74947cf9fee090c3fd87fc8f9b434c8598fcd212641bc79047bdae1a01aa3ddc5b906590f4e08583d28f4f4d6c99d922501063ee23ccc0991e3d1e3eb1883588f175e7480347878cfe13923c1d5770da904ce3be81328ef31bfc6d98ac68eef195c32f87770762) (ReplayFast.packedGroup 6 0x201c4088813119253c4111861f205217c43a7839325ea1e840e785ed0db22d3a01dd03d0bb611e47f0823f05ee0af41608eef01ce5a4c40888091192187c30d85f128a21354413874f25223f8415f901505823bbc81e803b08f2039cb4988091aea03bc021903481df058c0ae8f3f1e8e3e4a073c28501ce3a02021c429047e010c80582830605010e11f901f1fc2010c1c940e785020bdc15e82c11dde57fc4d5946a808740f42ed847900760cac1a781ff1e7e204440488c91aea186c0ab85f128a2010c7c94097812e039c81780eb1d01039e07780e71d91025e04b83652bfe1a8416e4365a51a40bc0728eee85bb025c94880dd06ca03bc9468e3305b90d9604b929101ba365481780e51dde0b76aff80912e3e0a5454680b6812f4a4406e836501de03940758d951dde3a0416e809686cb40bc94680e71d924a4416e8e3301ba025e18380968693073c1a4431d839e0d04279407180e23fba135c65915161982037c31d00de09ac514805684d700343db826a86a70ff427440ad815a2e4a135d7c70d461122037ced50f2e1aac3d88573245a0e4c037933b0e4e0c3c1358c28863b28a402b8ed50f221dec1a987a90b7a0c721a9c6a31e010c7676a87970daa2dec087940b2bda5174095818f0656021404c91c91c9a2184358831c866f1bb41db83098dfe36cc2a740238ec2008a162c00b003a1edc0e081bf076e10141f4831f03121dec2d9927306021a1c12982c50ade2a8488f8a6a858b002c4cd87bd0f6e0c040c485b3003a07040df83b7030a0604046877b058a1a74261899320563934b9486c90611094eaf595fb04a50c263bd81890b661edc939800b003a06140c0831f039e069c046899f058a1a74b9489930c523704039815516f604ac10287d6858b1a1c1628463006626a2180c087294e270a162c687039e10ec1f992f300e9008e3b78022811b077c005808d036e58ca046c1df036e077c005831f011a06248dd957722aa06041c4865f0cce198c119c9a90b6610e430942259212083e386872d0cda14b47788313271a0de41ae88832eb50066387872d0eea14b45ef84b70dbe1b8400c420593fe16ec5e941d7921229020ccc247006e03a41cf8682824f12c401a410d8d2a278a082c6af0dfd03b647d977c81ab2e4c9078b8d28b61e8c9148b8f0e6e2e049298b84811301bc3eb87550f9901d635886bb0a9d014e1ad825d1429007606a86c10d8e1b3403a810506020cac00e89b901120434089800d1f5e090c7fb8fa50eaa28044fe814d01da014a089c781255603e438280d88113022418080d500ea044c196851b031216ca089c01d0d9a1b0435a831f06b61e0403a80d513725c342b183af1382062404481052afa5f1c16281c507d20edc3d1894f121e125443b8113134a1c9400f8c5b18da2d2c9238aaa822701d406a808906020cb2029c0e31ddd0076044830101aa01d4196801d031216cc0c080890602035403a832d0d8e1e0410789a4803b022418080d500ea04143dc954300a600749394053a556167c912401d80a6007206ac31f011b040c6ee8638811302243d58025011a46ec24687b30b725b72046c105063e02346ee8b22811b02243d591bb04fa199cabb831f2f4a1d1c75886f5004a1ecc03a810501aa02342af81130a3e049c8f8846482273cdc0898035021e0b1c1cc835c82272254293949d0b62054495e8b0081ab08cc0c089c11e6e0e5a044c781039e0c7c27980d5004a3fac044840522aa46ecabb88731336195c363941a81ab14ec24686c10b5604ca044c781039e0c7c279945900eb0414180831f039e02243d980250d3e5e942a187e911321d2429b85b10352489406a969f133601d44dc940b0d8204cc0eb8a2480eb527412a94a7008a4f5c03a8e650ead035618f81cf142206641038b2f2da9022604491bb01aa041418081cf0f02044c29085250d82253c3dc879b0b52191c2b781bf2549044e04491bb06021e0435a86c7129e044cb8681bf066e266a089c78101120c7c06a81050d82253c0e787b90f3626944db851f00e60c2416384bd040a14ba044c22504ee104406a8089020a0e644e1408984fa09ec18f82c7006a020404480d5044a04143dc81cf11665f8c089899a858f043c2a5825506b9096e1638efb057e3c12112c181020a1ee40c481cf0cae1e6c36385b3041f09ec13885dc825b5f1c55585971565044e0398527041e1ca44dd40d580fe0c0418f81cf0f021ad436686c70d8204b40ba816f06c2044c12d894f0dfe0cdcb8680d505de07a48c6822528410cde035940306a5096e0b7808504e209ec13b85f52836500c9bb4113839e1b04082812d0f721e6c18f817506c205bc28d86c10d6a0c042d983c7031655dc089412d8d821b1c35a808506020c7c0e7878113720d6c0b5812d0ac6096c19b9449022607ac4a78353a5ea15ba089c6c10d8e1ad404281131422506cb10856e84b71b0435a87810ac61b1c36681cf06a61e6c36b825a86a704143dc43378d821b1c36686b5010a0ebc2b796212836272401994032cc9041618081cf020a0e3c3da83370d8e46b219bc301020a0e3c4dc81730f6e0cdc28d87ba866f04141c789b9025a0c7c1ad8301066e081c35a84ad1e6d0cde3638173010a1e043608f37065a096e4d284d104f6506a082c10504b60e3404480810a6209f44dc810f311e)) (q (ReplayFast.packedGroup 6 0x22c2d9425b8cba1edca5783dd04b61bdc3a480e70286128404584a70946133cbcc90090816185c08782659646442a12dd4af0002096c000877b07ba52bc32484a30b65096e25385b284ab06142874221806600ac3244143a95e031600085b280f70c844bb40018f6e0002037cb4518aa029c767400180020e7419f81430f3a01ec0374001828608843db8c430e5a000461a8697067e30dc48a89092a0e30cc17d81c70a220312110c18900dd03162d7984f0189050e3d98d6480df1edc9398255044e00043d9806f02862eec5e48bb9122a2ef2037d2730f66077c12a800d00de0004be3825b039a4054208840d04ee088212dcaa515662a9c48a8aa284ab613c3db92730b1a2a842d782830f6e49cc0ef825b094a1a24006806f04aa43fc81a87ad039a0992141c7b724e616bc0ff962315424f6a12dc5af0d1201bc70781df03fe5dac1d690148477169423942218cfa062c3bd8d6b14520c220a2c227150101be006806f04420fa433e957701361c143d980ad86a602b2037c14504420f643d9800d00de5f1a110c7b316d107fe1138ec0828b1ec45b483d90f6200340378143844e2f32037c3fb044e2eb2000c25b0f2e096c14184ab000257b4a2e810f00fe1e5435086ed10b600749ad948880031edc037800104b60a0c0ef85af2bd652fc5bd406f8002089c540928512d2089c54092850ede00063db814304b60a0c0ef806f00021a843bd874d028a12ac33e854f03fe09dc3bb41ff84b60a0c0ef806f02861b1c00086a10ef61d340a2822717923b04262839303fd051614181df0f6612ac35c98530476103c506400189561a8433e825b0506077c3d985af003a5cdc3638d0f028a0004c2984111e0228320a2c6ed0daa0c8c1638ee4828701bc3d9822715020074204406f84b60a0c0ef87b30b5e12ac3bd806f028649cc3ca86a12df6211c2a78459028a12340e9840d00ad050e037853504b60a0c0ef87b30b5e1dec38e874514965c7432c953f2c42050c3538d73081a0884780805705332834556406f8506077c03792a316f60a6438e806f04b60a0c113877b15024a143b18659013209ac0c7429984b6089c141806f2546051454092850f6612ac3bd87950d425bec74487e306c220542d385fb0685051614181df16f501be3db822105061ecc20881df00de051414c406f850649cc0ef84ab00de142a14cc05715590a0e3db8282852b05c447b4283831249cc3d9807a84b71ecc12d42659ad652bc0e78aa9156e2a7453784690e6e1e8c132890b229232cc1de97f084b7089c12d818903be35ac760903884b7454c12d801f0f6e01ea133ca8525bd096e25585ad0a7a063c36a809f0a5d09562d6853d0dd908fe32c85288477089c0068bcd07ea2eda114d8410f7107be0e781ef22a9038e1f5831b04ce1f1441e82cd23960dd41bb80e3048a28c2113c0190f6e32a41958ab3001600340e681df2bda089c79f400587aa001200cc7b3003100ee29987310b924d9448c4019847608a4195803b00162aac00c8aa684770cac530803a84530cac01d800b0e9e10240c4803b8e9e49cc3d9803b2b1d03ae0e6900a807708fc00681df007608ec0e69035045240e201dc03b047e00343a7832b0af224243aa8f2b03be0cac0e6903d0d8e30dc1e080ea807708fc006832b00760f6c0ef95a7039a402c19995ed1e7d00ee11f8383070200343a781df2b4e073401d8255206a1d542c1903d0d921b1c7f7878d079625544a8927c84ab0cac0ef822928ee57ac6e4422986561e5ca3b8229201508fe006874f0656077c11d81cd15c108ee0068aa712120dcc547422986663cfa00cc72d0e1e3bc4484866d065e006432285d684475c9c18885072ae60b6482f41ff8f163fca0f3d3e92a4a08a466941c3917620ccb5f97070671058e39d8a1682af0fc45f840ef830e1562075c00b03be224c3c683e081cf0c84b6a820706b6093c50a40b7880e134a05ac3df1b05025e12d871880cb002c7954063869a4f7c0fa406180fe4a92021c6a30d9e5a344178480807700ec1b280eb2522010c14f94d8808703ac01d836501224a44021806501ba36547eb94d9016a584c2ec8281054e0a5480580611ffa0cc4326860f06b60c841b88f19011610547f082d3292a035c40384ed0ca621348149451089d018604b803b80763f8407580dd1b2a1b347f780e31dde0244030841d00c60cea030c6cd1fde038c777803b1fc203ac6ca96130996146c2e995fe807700ec77780e30d9a3fba01dc0eb00c23654077803b1ffa02dcaff80af09f6055c7f7816305020ab41578fd701ce402a0b1d5ff09f602443d08842816f03bc075809101ba365405b80ef01d6365433385d0807700ec0abc0eb1b2a188201dc0dd00764054a7180ef01d6024406e8d9505c602da01dcfef01d6024410e80431b2a0fa401d8fd704aa055cc2692392c963ba20abc091235257fc3d0838509f60a6442140ef81d63654328865f0d460e12075c5611d0203ac366902e80c7024417382e11259010e0218eef01c6018c7f740438086018c2b08091296240e2073c23b06da0da47c981c3202902de26c80b680c71b2c021c6c9252100ee0718eef05ee15840489291007658fc80f403b9fc2038c77782f70ac200ec021828129b1010e81e85db0852079c0fb80e31dde0bdc2b08091252201940318d952d26) (q (ReplayFast.packedGroup 6 0x325200ccaa9156e2ab45528ab10d7a2a8a008c0932cae527425d40018f66014c3a780bf24e600640058d65011a19f401e80010ef600444388e0f0fa602248e88357021e222435086b10d6a537c03791dd1daa06ec86592e51935022601e91192cae57ac76a40118f2e014c3a79273003202340088b7b021e57ec33e8019017e069c046805300021deca2e812b176a021406288311112065c351869d0d6e1ac435a8099045a0222062c019017e002c01e8001058a0074abb823307110046029874f24e63594396808d003200f4000911919ba595c46a95eb2d6e224c28c83c5033a031481a8909002102fe029874f003202fc00681cd24e502fe000808d067e064c6b280530e9e1dec05f8109039e0c7c07e8c7d0b325f5481a80e718da267c21a40fd807a00045a580192d864db462d40bf8002064c0298c1f002102366b28053017e00640ef800b011a071c062c74f24e61cb40008c3b03ae30da05fc0530032077c005808d018a00f4a3889570e9e006401e8ec3017e2fe2062c05312ae1cb400c81df038e1d3c01e8001018a2d8407e8c7d2faa04947b0812328d2526c48686e32d6a5bac6364125afba28d2091c01903be002c04680530e9e00044eb40fd80023082062c1df038e014c3a79273183e156c0dd8b832fba31a2029c0530f6e1ecc65f408d811a0062059c07f01060fa47ea86a30616031a029c7b71952000464f879d0166014c00c80fd077a0f14621812303be00340e680c52dd20ad480a41238166006402980fd078a310c2fe8b8f0d320ef40008c9f024646ecc1f8c9308b63024412921f196d048e00c805301fa0f146218001018a327a07ecca90002327c00c80b3039e014c3bd81230bf2073400680fd18860c7c1ec85fd003a2e3c449812507d22e8c1ca8c6300221634ada899f086a31d2092d0df07f23022091c01901fa310c046c3d9011903f60008c9f07523022059c2270f6e2f22029c03d0f6e2d4a00cc019007a29ba00ccaa70f6e02cc5548ab300322a04029812514ae03f409683d9024504b600c8a81025a0ef4091c225156d03f607e8ab300322a040918164825b00042d141259566242409280191502073c07e8689007a1dec7448aa50942146c8a18435245e5bac66e84bf0f2e267c1119359175216144d541259566014c95f88a5122251843d98ab682471d240e786890ef60f6418f8d6b0ae619840d497bb0a720c22084c001044e2f0207ec0530f6e2a8c0a2810901fa1ecc4fa41098f3a04940e980fd8656000454085b31ad502ce05987b7156502ce3d98ab70e6e0004555822715022ab42bf8aa7041e04241ec8a9c816313fc174405380022aaa01ec7b700a600f4559408b93d60ada01ec05300322a0401e814280a700f40a1800b0162002c01e80010b66048a01ec001011600f41ee83db0016064a01ec08b00a60004939803d038e077c0058aa1016631f464f87b32f32328cb528b8681675ea463d931f2b6100f69398053154249cc045813d039a00340e880b3003204b4a5780530b1a0a04000979921de06740cf8f851d9a043c0958bb51276133c26d8bf3131a28448aa81c101fa1ef4358803c827b014c073c58d206902ce09e800101660e7422b915501ce0fa464f828d197d02cebcc94af039e1a2c000877b03261f4c0a4809314e65d3426780b317e60dc408a8361012a44bc35096ac829300043e9808b0d161dec5bd810f11121adc12840e780a6000467a8c4d08ae0c7c0738cf8827b089c5e4412d8c9a07fc0ef805324e616342c09034816300040c9408b9566006454094af07ba12140008aab00a62acc00c8a810f6606542df83dd155a12d4045820f156d022e5628933126a2b3c56485331a8e0dfc09e870b271a11b2029c053025a022c38186f70dde1a2c000877b032647c408d891d04e2460405d830901261adc15b408b8f66014c0458539016205240a240b18ef602c20a4c053001607fc0ef83931ffa002c0008cdb2f8e039c0c9408b80a6022c096c2270c99039e00083db276a0316532801081631c743a284f281171a2c000877b0326064405083db276a024c1618a2c80a70f74045943d0f66014c000841122aa064a045c0b100a60004045831f032502c61ee94af00021dec37a85390a6e088401a80b10b65022e02992a30f6e1ecc1ee81cf0d1600043bd84f30e9609340c98e3d22aa09c42a2829f0a8d014e1ee94af0d1600043bd87b701160314073854f25a604b404a89710e9a314c39a8052825b52bc000812d0292146c2d94149811604b4616877b0d16039c2a7826f04e64b4c06287b308163f543db83dd039e5bec28e83230292267c02b810f053105261ee94e12b264f5c59193351766203a096c77b0d16022c07392d3018a1ecc20587b707ba000409686f7111205240878b2306ba5274b56412d8ef61a2c07380c5039e000447840e7818a00043e983dd0f6e039c32f808b039e1dec3d986d912be253c03a86b7081633ec5398bf3012657fc37b8264818b022c3db81a707ba52bc345828100021dec22b831f0bfa4554138856d01ce07040db81bf003a257c03a80ab0d6e3b6c67d96d311c6083406284b509b602cc93980110602094c03987231126055401e81750a322d0c038812d24fa06748d5403d8e4608f44718edb00e2081493e803d2221022e3db83dd295e000412d80e70302) (ReplayFast.packedGroup 6 0x1dfc3b187690ede08ec32c86d900d2102c7ea859b00ae13240914039808e048c010838f0ec61dfc321823b00561dbc3b687b509d600e40858045031201f2085c40d0ffe1042022d7f7003d00e609180fb0376031403e8c7f155a01145b989870071011650690db09b6181201cc5df16e6007c0c38419059200e40228c5281f7169c330407d83760314449407b8a3e173a023c76f0ed21d8c010802b0f6a011cb6e807b00fa3b54037407d8efe1ad436086ff0ab214d42d5832d129e0ec40dd406fa15a2ab2023c76f0ed21d8c015877f0eda536437880471f1e3b542d68659040a024c29a801f03fa063c2d0806e80f71dfc1a78111068a14d4196402b83be00ac010838f0eda53948df810318a5004e7868fb121b6435c00990d88057069c010838d071e1dfc3b187690ede1db403e96dd08ba00ac01794f70e4216840db8189036a5af403d965903760314794875305d6066203dc07d01f600841c785e100fa11743b180fb0efe008403d8207307203c207dc0210ec601f4b6e877f08ba00ac2d5855880fb1db43b4876300420e3c0858189071a08ec03e81a70efe1dbc2d3894506860c84a7281b5036606dc48d80fb04560ac40628199816a06643da8fd483333ec47868eab21b643840cc909a80fb1dfc35b807c82171dfc18e834d237e5fa429d94e50246538408196470fb90086010818902150006000822884a700043a8425180021382126c00108dd091e000883884670004494422d800229c2100c0010401056e000815a844f0004186422580021d92111c00116b5084e0008a46841f000417e420580022ae2101c00120f507fe0008f2e83eb000481d41f38002469a0f8c0011b71076e000892083af0004bb741d5800211520e8c0012591071e00087b8837700041f141978002302a0cac001172105d60008af482cb000466a415d800233820aac001149105260008ade828b000453b414380022a620a0c001156904fe0008af2827b0004561412f800216d2096c00119fd04a60008af8824f0004684412580023252091c0010b71048600085b682371dfc36c40218002042c010877f0ec61da41f3891d0b5621a408d86d926b5046e010810b0ec61da43bf891d0a6a2624094800d077a21a48c7806e821700041f08020821303a494440fd80020f82078c65b304902e6193803481232b440c7404583aa0c2c13f403988a654fa009c5550025008608487b50efe1d8c3b4876f0eda21a401c80b918a63e3c04881890cb2024cb079657297e011401084112aee5672066c2470c3902e6690886926921adc12c868f028205bc25784ab0b5216ac660832c812321a4084876f0eda33ec09794e516f60004556907b112500e63bf8763024600e2024c77f0cb101163bf82c90db202e201cc11b10d204243b680390d460b24022802b0092377c05c40498122011401c86a3023634843da877f0ede01249a486c3028205bc2a786eb0b5216ac19694bb25c50126a1e82c90d4604241c394fd05da558412781f100910246022802b023600e41648d2110d204243da877f0ec61dbc206975d01221b0c0a082db060e5c8c15c92b925e654fc2d4832c81231ed42068045023600e416486a302121db4b4683872ac201240e08120809300043da87630ed21dbc39081f52c3605e43dd40458002046c01c82c90d4629c469081090f6a1dfc3b1876d06522514222853b01fa179c01a854f2b3a1b0c022840d2eba033493182ef0eb255fa022d267019a02445b486908073000408d8a711a4204243da877f0ec61da43b7876d0e9e102c7ea90d921c2436c23d810b213603c4123803906522514390853b0b423ec4025815d008a1b94b468387087e084c02490d4808b1a8434e883524c641f486b85f313f2187201cd0e121b234844348033005600e402286a10d3a035c9ef84631e1a41f405a90d709de2e62022c6e5070e02e421f95610d2100e601590e12136091c86c80f121b611ec690886905021a04b46896b0566080c34e80d70fb629e48c68045140a1f547b580b50071042e00087b5081629c43b78fd521b6042486c811b1a4221a43bf874f26921adc361850102825c7c0b7854f1ed640044b58fb10962108c08585bb01ae44fc5be9517162643540058586823721a4084876d18a60964092811b04de09d2092c77f10c9048e3b4865882370964434877f0652251429d8529006a09e418841098f6a1dfc3b187690ede1ad436081090a9e21a4091811b024a060c0c394e5065a23741be411b8ede048c3da8f8b065a1dfc36086b50212153c092811b0b4e251208dc1f3023504963bf86c10d6a04242a7827d04f6062c01a853b07722512091c6c10efe1ad4084854f0ed2292c0f983b90237046c1944109821212ac25288690a4d04263b187b50ede120ca9f876f0106021c291800103ca1eea07ec4250a7a049a073c17303b50316000904a817f000465540b7800232f2052cd7316f5023605b800c802f49cc8f483c30a561c6ca1f88ff002e023437d864b0c760292046c3c3287e23fc443897d152d005e00091e90e360f0ca1f88ff110e50dc4be852b0ee60c5c57288bb0aa616342bd87310e7e466cb84863b0c8234347048e37066a1f446d385b913ea2a7c31583e5094a1a9415540138026005c09f408980020f9a037c8d32579014e35b86c30dfd00f60008c390792)))) (q (q (ReplayFast.packedGroup 6 0x424a4e405b9f6e437c0d5900a809b016c00d804d00ba052c03f969880bb045400d405b837a006a026c04d003606f409e404f813204540de95770a3a4882026c01b009a013c3bf81450292587c9c481bd176a176402d80f909fa07747be8ec52052066c4a088c31279016e3bf801b029206f40a285d909562ed4b0f804f00b63df4746842f21ee3b1407a805f033640a202dc01b029206f40ae877f028a054c04c81152712587c28184590aca1474300848d0f0606e40f485690ca60ef4383866b00ba016c02b405f94ae25e44a0405b828a055400d8149037a057416b877f0bb212ac5da961f124e0af402d805f14ae25041fd892482bb05140a981490132006c08a81bd0a6a12ac3bf804d009e422c28184fd0ad61474330878321420aac04441558bca006a0a9c6a7003505260a9801a80bf003c2dd894f1f0101765228a4d0a2e055202dc05b00ba017c7408fef25a207ec7eb4145803601340278927272629d4172908f1fc2422c27e908d0b7627ba0a1c03b093d049609294e4821300844328dee81d303a41438037021104fe333986a827b0264911413b839e07c2096c71f0c5a05f2094d43f239e4afa084c7c902122024460412784aa1d140cc401980322aa2092c76f293903b63198ed48033050410c814101da2adc39b801914f62a743c2890b0f7e049436993f6824b006453d8a9d01da2adc39b8785121a2a9c2958124803303b40a0855300321332092c6fb151d00660768553155a049c380826d024a25ac55980190e860022092c1410e0209b4551896b0b962a9207fc6810d8201f2076c7b502cd038e340877d047e04ca03bc12f1c0d00263da8a9d03a6050403b800901c606c454d8a95242203b46028d791501038e3da814100ee002454e813b1b764964540890b1af21efc9d48aae8013074c54e80c500120fbc55b40778f6a038c53d86250eb204a4183826d08d601dc4b584f913563e5436c407782761d643da80e314f61894094846b090601dc95c814103a62ab454e812d01da2a04092813d0dfa04fc07f807309ba1ba40bb81f4827f0ef423585110bde0a8c1a6875d0af21b449848c7c827b073c235848304da1a0435186d9057610842f78461069a296a096c48304da1a04351812c82771ed455b412d8efe498c36c82bb08e603f4a1e41298f6a049e0a08ab7018a2a741f78a8e824b1a04183826d056608340e7943d0d4618943ac846b09060aec07f86fd09ba01cc5f3835c81c7050409282810e9e2a7454781270786075c34c87392432244c071821d043e4ae45584127917a495c4828913287e4864567412583a62a740628125024e2a6c4fb8a6c824f22f492b891324322ada092c129028a050c34c984880730cac01c40ed8742242c1e18a37249e4532068c1cf0c2102de01d9434814f47e43df88a280a342a48538c7e80771d0493980a70e8e00ec02880d101da02dc52b8a95031200145498163152102de02880d1016e062400580250242449205bc03b00a2034405b40ed834e02da068c03b014e1d042bf8c08816f2a3c0ef93dd1601014601d80a70e8e15e402880b7031200140928a931522058c54a40b780a21d043a482f325be164c2bc803b014e1a7c50887ab22aa2c0454781cd20723ff42d48e7d19b5014601d8b3b0e82029c02880b71602302454780ed28f502de01d8579014e1d1c0c48005180e30040b18bfa80a3065c01dc0a7007615fc3a08749016e03440288189024256aa068c0b7014e00ec2bf87470e9203440c48005024244948a0844b223503463a08749024d02de053803b0afe1d043a480b701a2049e2c6813a81a3029c01d857f0e821d240c4812f2b5502de053803b0e920144012800a80a315fc0ef800d039a175201dc0d100a200ec053874116a651ec47c922b016e06240028c9f2be631d205bc0510e82029c3a480b681a3029c3a087491566049405bc1df01a22c62028c741156500ee05387470e821d243d580510312001405b857f007600940909125228207fc88d403b872619340058201062a1c3c09f8149027a37dc01d40b7800a062405387470e8205d4093812d02ba002c473802502c901460ef81d1202a02dc2bf90350b264f84028413b8e92295c09d92211f9104962029155001503460e68288814f029c3a48c8c814f04943a48741192607f45a487090dee029c5c297a5077a4cc448187f9120221dc554825318b2491c0d18c6b01a20032053c1250e9207f45a486750e82324c384874719222ffc3738263040e0ef4998890111fe207446292c72d9e182c647867b2c9e070c0fb8bbf051e009462c80a71551081e3a48bff0e8e324410f82bd03fa2d2409286f70f560eec4128207001a06240028c8b119631aa103c3f720fa0f4455441fd824a1d243a08c930e8e32445ff86f70dce07f45c28681040e1eac9da4207877a0f5c5df8aa927fa23fc44681c3191d07f63a4877d08064554554800b24d2176435641258e9204920ccc78107ae08820bec0210ee10436abe835d021a05c4bba41359f964f548924069836e4552023c19720aa2eb2022c1a7026a502c56d4039848e2a72015c49302fa01ca010c7b5004200e4015877f0ec61dbc022831d069a0f5c2d3853b0a7a14a429a85ab0efe253c07883a31ae5011601580210ec61dbc022832d0a6a11cc2d64045804200e4015838d071e) (q (ReplayFast.packedGroup 6 0x22e34082710f020284049808a81a709c44dc800d0f0225ac069933b01d63c7c1da8a32805303d40ef87b50d0200343a782710f020a04014832d003604bc010818b0b52000c184894f00ea022c34e86b72d3a3fdc4718fa504863ebc124847f068e49f2014c0f50f021d1407b97812d9201e40148b6281ef03d43a281df0f6a1a04138971901ee008429a838b025a04e406997752a6503de07a8745001a5b24090879916c503661d683d70d0203d413887810226176407e865d01ee0364b43933b01020e1cc12896b027903de18385ef309a0e1c1b1409d813a13ecb3d40f581ee041400581df01ee04141c98005001600347fe81d101ea07341e790bf023207c4862411998060fdc1fd8b89016e5f1a082c0f704e204140e3845f12d600141c98121219d04160828143038d04160ef800d01ee0e4c00287811ffa071c340869f016e04144e28f0b14f5041655281cd18dd03f6138878112be1b6499d40f78d020f5c07b93a103de071a07bc27107ae46ec18380f7080a071a07bc27107ae46ec07b841081d72b6c065c95b035d03063a4927b017314d42398054815f08b48e640a58242169c3bf84f281470eb400e405b9542449202ac05503be016a048ca43001a02945bd81150146072a02dc09101fa015402d8223014f290c006804f24de1764178409181fa0154521805b001a088c04888e10bb24732048c055012210343da83928123016c07e80550122058420687b50009024602d822301fa01540068875021e0242032d53f23821e1c091405b80122a745408141078603f41c98005217d0026004801880ab002c326822d153a006402d97a114f60154547405b8016050454e864d156e36ec547405582821c5456b40098e8a0022023c535308e54fa00bc69f0efa1b645088cfc800b019400b8cdb000a057c0534017802e0fa47fd8201008e47a411688d9287e23e48ba933c808f3fec10080cb002e011c3e3869f00aa0c14550805b061e4e0408c825e80b71a7c3be820109560edc08c854f04be19ec9db8ad880ab005c023840318521a7c06587271ff6080429a811904be4dbc480887b09ea0c3c091881a800b336c0028ffb040247a402d88d8800b3fec66d8201278a097c02a83e9008e100c057830f000a49aa057cc291ff6336c1008727278a097c023867f0d3e4cbc40f877d09da04a4424869b018227141de863f059a0b2c10e8f2b025e077caf682f70fbd0156c208046802f011cc208047060a005c01d97fc802f3fec10091e9002e2362023c04700ca3fec39397c717920804604815900b9011ebe38ffb04021acc0328727273607347954005afde059433d86a101d60ef40aa8781000a5f1c023825f015e216c08284a901724a0c99f88a507d20152057d7c7040230a40ae8bc911be2eb2023c16504021f642f4804702ae30a41fc8b350f8e4a62002c0eb02aa1e043a4961f296a00140b192db0d0e19a405783b30bc626aa075c67b02d203ac12f82010c0e3fea075d61f0efa009c25092db01d622c20b4d7c7040239847fd4165978e301c1bd8cb682c7097c10093c51ff503ae39380cb00763cac0ef97fd075a03aa053c06504020c1439380cb014e223c0b18bc91df22eb20b1c73f27f5057e182815d17922eb40328727019615fc4d3415d840205661e78f2a82af08041e68b5306f6011a0aac20104660f0c46c40d582aa1ed40ca8b9302ae23e40f080d503122dac17f94011705055e0ca8a7b001651ec9d48b310f822e2a0aac15502862e4a0aac79d038d018e0e7806314b502e619280b882a7596488c8ed48293292c354876702463b520a2c7670c2104f6b64821682731d7c12b40f780760d9a016c1a7005900a6346802880ef1dfc03b40f58c9a3b02015c25d005503a6257871681a71c0434940bb87d207b2016c2bd133100a6016802880db1d14457405f86922f6202ed7012889016e4e583c3062e18fc31e83a724b644ca027d00b1e2606b486f404d893212746634001809e0ef42ec8099021e30c40c785a90b4e000491283ff044a09dc21380bb0776362400e825080030264087818f009e38541de85d9009a016c12896e90001016e04c810f186216a40c791eb2d0e1b0c42d404d8132043c0698e150bb2362472783bd0132043c0c783af076a013c61885a72bf60134025940b057a02dc172822704a208140e7826b039a01c40e3874f025625ec3a180031fb240c41a38896809f38541de85d923c202640878035031e1e0c6c483af009e57ec76a8204809f026408791e1006a063c13d8632809b3854a0585d91ce2067c7c94039acb6069201bc2a11e59000600087810efa384c76c80011c261df43c08416800302bc000935b2aee020403f80f901ee0ebc006933b006e00e4493822b015a016c6eb8ebb214a0a1c59d4039806e02641d79577073a01341c8832b23760c7c32f8667009e141402d803906a22dec0b4805d12f22ada02ecebb202a42947de815f050e0f4a01cc05b06560d84405810f16622d5c01a851d07fa4a7420d8b491d76405485290f91f7a418487a8139033e0aa423a80e8806f00eca6740018d4e02bc912968726b6003402d800107da055c5b5400180fe020c2b0804d1f7a3aec80a90f9214a056401b819f050e01748628245000200e402f400180da015c000859480bf1d3c8ab847b08fa43f43b5910080bb) (ReplayFast.packedGroup 6 0x26e0408a8f28022a9a040c0810012059a040cab700062aac040802515464f145534081956e1ed455b800301ea0224097820321e101cea828aa680e33684038805500e636c40ef9563028601aa039c055267e4ed41df40719b4204040f2956329ca05cc1ae86f72ffa01ae0e3805f8d925dd201ec0550e6a2224087835c805b01540dd82ce80570034208801bad0e03aa00bc003038d003e34f814300061df402a81cf001e1d1c4168b97002e06ec34088f2802f0154001869f06ba0d64035973f0d761cd2007c14300aa073c3da80030d3e1df4007835d06261bdcbfe83e9002e006c73281210cfe23c200dca9d028229bc11b8ab2802f1a0439a400f82860154001869f03761a04007873506bd003e0a181bb0d0201540e787b500061a7c3be820d05560a7410895c72d1a003c3d588f2801f0714356809c80071ed400b869f0056000c3d7882d0076003c92f97c5225a006c09a9146804f5af4bd782128037000c34f800f2f8a199c32a802b0f6a49cc00b877d022a462c0a780af1da9003e34f80030f5e00ec37b802b0f6a006c08a957d029e05bc0918ae300aa03dc007835c80371ed434f80030f5e1bdc01d801b0dea20b40159273002e048c02a801901fe2b8c013802d007a07ac062807d017a029c26885230832119c24b403d8d3e1ebc01d805501fe009c016877d0dfe16a441687b50df202542fb80cb1542451c18c84f7038a1a146f9402d8dee54540958360804f1df434f86ff15c616a43d7803b0dce20b43da8da30536196c14b86f904de17dc0658419038a5ab421b956f2cf6020431b86ce80375af409180552f5e2c8c571835f001f0a5c6d140039b42005c3da927300e61a7c0ea877d0f56000c02a80ff0135000e34f87ab002e1ed4939802b005a01cc0ea85a70efa069c5cb81230382061c0c18ae3004e01542ac803304fe003c8a38033015601540e7801915c61a7c2d387b50efa000c00d834906aa0d2c449803d2ade1b24b9f80a0803715fc14085a700aa0cac2d487d50a32006c18e8343112606740d08eeb1fa640b47ee8e8101ca279426d8ba68037015431780b0800700cc0558edb050201540ad889305260a6c18e8349117e037c03880031bb214642848d530151003e3be8055082a006425a87b524e624ec36686c709a2148c02f80df092e1f54233973f05be08d48a3801b1052003c23b857b1f8102c62bf800e80e7368403940af8dca12e42a74073adba00b43da9273002e1a7c3be8ed50f561b0437f8073080a117402a8321039e15642d5894f01c607ac0f9855c80e73b54360800d01623c7a016cff500571ed400b869f279e1b140df802b00fe00b4078402b8d3e4f3c00b86c5037e14d4bcf87b524e657c401580730b5a075467e40738b521294255983d1da900ae01580170d8a045434f93cf037e14d4bcf814b010e01cc25884ab03ce4bca039c0170d8a045434f93cf037e052c04280b70aa214d43be940b0f6a16b436c80f11b460b3a015c69f279e005c36281bf0efa57c408a87b524e61aec36383371da9005e34f877d0f6a1634af58749279e14d400b86bb0d8e00ac286817102ee05ec2bb8073080a2e5c06081230dfe16a457180550ab21e4c20d862f09c901ce29a87490d761a7c9e7877d0dfe01cc1d6808d834a0152039c00d0d761a7c9e787490efa01cc09981d9011a02bc04dc1cf11f9023617194e280e700342d484ab25e23c7a00bc7b50b1a14d434f93cf0e92005c23980f0802f1df43da858d0e921a7c9e780170dca01cc29a93f10b5a04cc0ea95fb0cf61a0410d80fc80e7163429a8073024616b2039c3ad0172163200bc69f0f6a16349e785350e921df413086570cce0edc2d686ff00e6005c1de8da302760a94091805504de502402486cf11fa1344271849b034e111c1f4808c80e706dc0f140178efa195c34f87b50b1a14d433386ff0b5a57ec9e783b704c20fa43a493f12bd6041447786cf00e64d440b88577088e59cc00b81a7172e048c0c191c300aa0fccb9f80a1011b023427b820f01361e2448088f9118a45d406783a517e10286107815b0362023427b888d0141005e29a869f279e1d243be800d016202bc0e7835922be005c10d41058f6a1634afd869f279e0edc9f895eb05a20c4414880fd8f1e015207bc24d2afa05bc1af40cb80761d2400c8747001a4c94b9b81df0f4e032c02240f180aa03d40f88393000a080c85f403d8cc200641a4805f1276224c0ad803d0afe183206ccda31b4902b60ef81b72ff902a693e90230336217a050cc81187e09a4658409b8e121c4204bc1bb06b9022e9c58aa680a71b04089402d839e045a014c2710f021a0401483ad03be0364934802d00de0454a0592d50322028402986ff01e21a742ba809714f6020e09790ac80df03ac006402d8052036407a81df075a00343c0802d015203aa016c18b005203640ef83ad0d0200343c0802d0d6a1de495e402d81ea00a40ef827112d6063406c83ad24d21ed4006806f18de32b40168b8880df02b402b402981ea1ed4340827103be022c014811528160644010896b1372034c07b865d013616a4252913f064a5b1c19683630e8a54fc95c92f325ea020c0a48c9700dd03de07a878100520454069827100ea28445278a290775034e3c081448053022c07a81df0f0200a43b0876f0ece196433280d30321))) (q (ReplayFast.packedGroup 6 0x22147ea805721fe1ad4363893f0dd25dd408682ab06bd00e60008681002e007c0078055071e01fc0bf810f003200e40978e47111100e600c800100aa061c01c8fd50816071406b805721fe146c09140398aae0a8a00cc0010d461a847334017801e01541c781cf0e8a46b40a38bf50d6215c44784011801e01541c7808514ea36840b9873d03be3e240078055071e069c3da80bb2305003e02a800f14ea071c00180ad0e7a077ca7095932f5e1f4c41886f70e921d1c0db94db08ca08bc008817306be2c8c0dd829d24d204bc0a887f7026a2dba008c1c7000620c40079593015a1d1c11794e10fa61d2423294db03be06dcbd7873d14ea01548df9075002203140dd889f016a030c5b74011801e071c0f28103237e02b43a386f72f5e564ca70869f00061df402a86812d1a222431b810f289d003e0e3807300061f4c939869f0efa01540e780171daa0064008868111121bfc39a8115023a1fa40074019abf63b5200bc69f00061df400b810f0d82222200bc0030fa61a7c3be8055039e004434088890dfe1cd447881150e92005c007c593001e12ea00bc69f00aa073c001877d0fa6004434088f10e92016c939400f8006064c2c981f5001d0006000840d0002005c087926f281601ba00bc001081a005c0008a43001a03ac00c8039021249ca01cc00d039a40540008b68803300040c9800d002e290c07585d9215a16a4937811d00aa5cdc04c837100720d7c0dd86d9052e25ac06d401780025cdc0c994d7022a4a949109325010e027c00b81bb0d0225ac376869d08c654fc3a281c6802f005c000c0010086071c014800d003203ac952922100fe1d14b2b90ad16f6022407d812e803300040e38a430bb20064856812f00a6026452185a70b52024438280db0d42153c36783b912f5006633f8a430bb2000409190ac8003010c0e3802914860034087940b011603ac04c85d900020644010808d008a16a40488053039a224c02b808906ae0062048ca432d0e1b0c169408d821e0034a05804301d602640c881c7011600a452191e105160be43c18089039e03b43b086648117003430481c88087022ca05810f082228a41da83ad038e00a4521800d011a473410182050146008c76a803102560cdc4bd835b0d86010a046c08b075a290c00090f10116043c04c819114520752045c3ad1486022c2ec8b7a811728a41db83ad0052290c0308b7b09be5b0a030c3e9001a1bcc78f809300c24642002c393000a022410190bc802301540dd80111cc902061ae8d911aae07d46954073800604ba032d05f062101761d5840b04da06ea022c7670089013e5fd819717fa303416a8bfe8093279c07040478a7604ba022c7611bd204bc3bf81108063169c097402b8ed645ba00dc5670aca03a400d4027894a1dfc20582c90b9a314a00dc77f0b4e03ba00bc00916d210340484013894a1dfc01385a700261ffc02a801700420b2436c87f104f206ec01c40138062000c01380130efe1444015801b08260154780804880370034209922101d6006c99d85d90c4500ae0188003004e169c00984a5002e0114330875f24420034085802b13564cec0754045802e00a4006877f0112080c208804f26761764b4386228063009c2d380130062011400b818b031a12943bf85110e8a01742ec878714ce011a02ec003001a01743b380d314964974075405d831a1d140c58029094a1444b8e953f14ce1e1cb2b807f2ae10116001800d00121dfc28880550826105c0248745011a024c04c80448093003493980572bd603449ad80ea8063000c01384a50ffe01540e7877f038e19fc351874511f9009e004800b039e004c25280030efe14440e38021004e0624017801f0062361c33b95fb0ed61d8402485a7030e13cc1f98295064203640e286d904565ab495c8bd50d4224e42fb403180ae01f436c8fd4805f06240e380210012002c0e784a50efe1d14525818706e219e401794a3085646b43538bb500ea1ac43648635110a01943178792805f061c004800b038e073c52583710cf20c840c18535031257ec3b5858b0b12047c0178fd5141a57fc26d928f093500be164830b18a5009e001867f038e12943bf8511004e06243a2840b2fee0b6c164876b18a5009e00181c70042002400581cf0026129428880270cee57ec3b58761009206240c383f30816046c06c4027803e1dfc0c4807d0db2102a009c0030a22009c0ef802f036e071c01094e11c2200240ef800b2b26062400981bb06ba369437b812c8027077c0c481c7004200240059593094a1dfc36c8fd50fe63ddc95c800903be002cb6a94e11c22069c252877f23161cf420c8dbd08ce03a426d8ebb0342004c32d9182805f077ca7a8031005e1062013c5110066009c29a800903be002c0d996bd29465c7459140278a6a12940ef818903665af40dd94a32e3a15bc34697af004e33940fa84e48067099c0928535001212940ef8187001606ccafd84bb2bbe535401987450aee33943c3401b8036003200ccfef1ffa3a047c98fd706d60a1459d400982820174004801900520174004808115521cdc200890b0f7e29bc33a807280bb002455480810e6e01740458aaa80bb00240c480188013026c040879d15560024559840901ea062453781370cea171a004c08101362aac0048189001a14d43a28661154e2a3c02e80290899) (q (ReplayFast.packedGroup 6 0x1e04abb80230021006636186b7000e19840c4818100310076003800d001e006c36686c90d861adc00b80130312061418f81cf0f0204bc28781a9047200842a783bd023e007a00dc0170026003c003800d03120c7c0e78781003604bc0d48239077a047c00e86c70c5a01d400fc4951daa31fc6528b4d017e32643388040803b006c003831f0026005c0e78239023e00340c4800f030a143c09785530e9e296cabd834d003a09048ed94fd037a536499587d508860dbc6ec8ed11d06340476a804b167100760e78a5b069a55ec00381850a1e008408f831f0f0206a43a7800f00c617c434e92530c06189c2b4958309ba4a7c3ea808f01ba270407980510e463b44680804b0199006e0068007003e005c0c481cf00360072010c1cf0416593a00ec00f000e04bc76a86651b0e372200dc0070cc206240c086c10d6a007400cc53f1341005e0098007001a050c3a187450ec61d7c3b0801f002e0064b61801b001e00343a28761003e005c3668ed48037003c00f874f0656110c1a390cf224a44a44ef814c8033001c007832d07621e0434390ff02a642b4abe804f30b23f2a00bc007001a06240974013801e001c006814303120c7c3c083ad0046004c3a28015825e0cb2009c0070cc200c400380a3075a003c76a820521e100460078007006a143c023832c801b073c00780070f020034000800300760094b6491f10cb2048401a80992ffa01845f68f1e801f3684009800f0206077ca728010802733c435b80070d92558c08096bd03be002c03481b502860c7c4dc806520be0ec417a875d038d003e00781df00235af4003800b031206d412080d5063e04bc1af8b670fed003eb5e80070f0201640bc816d024a0c7c8aa94fb1f1e45bc629965923760ef40ef818902860354b47812f001e1fdc127823127ae1d648db96210cd600446518c89009a010470b4011a1fe18541044007800e043c0088130801f19fc27340079f42010c003800f00aa073c0098019002a005c0108a72802b1a8c007867f0042005200bc043000e004c00b81230735005e02a81bb069a17ba009c043000e004c008800f00aa073c7ea840b002e01ec27589c10fd61afc86092e1141a1d141a080a4802f010c003800f0032008400b40198086001c3b1800e802f006433f80168033010c2058fd5024243fa00bc055039e19645398831025e131a00ac00f10ca2222003c00f000e005402f805500a6025a00ac00f000e009c95c8013002a005c00f80112c2a015400d802b005a121c00c86e92eea03fc1af835d0d9e06ec14b984d08662702016c0f90166015a015c013000e005400b801f00360044860401b804e070400d4027801e0154013863504965dd41af4027801e01547c486250eb9006e20586a3001e0154177949f00ba01f41ae86c72ee9005e0078055039e1d148d686bb0c4a07e435886c9002e102c0df81c1027e341a00bc055039e003c8d687450d8e1b2435886250022121c35d80c7002e04540de81072e9a1dfc29a8473012a18bc0ed8358802f01540e7800f235a00442438625038a03240364015800e004c0088a751b421cf4ac991bf03ca069c0078055002a0d74bba862503f202cc8c140158376084c93484511faa460a003c013001e001c08f8ebd0026003c003811f002258540dd86810426015400a81f529960a6c37e86f70e060c8c22084730db2102caff81c4802b004c0038011042642b404184190b52169c96e833c8027077c000400780aa003c0d380070026399453a8da10e7a59f4ab1959300563f543f98b6c802701541ae832106461174ba64007801e1dac02a835900220d743818323127e0c84097841925ba163c0c381230026005c033918d0036154c00394d51276009c017400780aa003c33f835d0dfa0d64008874f0656139436684c9129e59f411e820d0f26058474c80c5057a333c4ec836d000e005441f401789b6134401980488023003c02a808500fe0e3c00881bb2cae005c6d2835d0f6a18b4191977502f63994000812f0246061c1f94017805a01fc0089657037603140078055071e0214087817302ee05ac3da800100ee00dc00b8031025e16a403c81230032061c2a7801f0c4627744498987044a126c2f39503042a404a00bc00f002203140dd817302ee1ed40008037002e039a01bc67f024643c2016c6c3002206ec02a800f071e073c01681770f6a0314038806b06b601dc00097270d4600f4525801f065a224c11285a9008a1b2c01b402d80225c9c35181bb018a01c403f9657001e01541c780851b4a0d74560924d005a19ec3da806b0e6a16a416d817105a60712008c0110d92010c008800f00aa0e3c01f977500a605cc0b5803880a70d7c14e835c807f0154008830700a64624b6a800f071e05ec0bb8681008600041838fd52b32015435b805b025e1cd401f81f525c1016e35b877f083212bc32d862f1419014e0078055071e02140e792b90c4a1d0c5f387f280231a04021800f00aa0e3c04281cf00224ae4312869d0e86245cb46877102f605dc022812f0e6a020447840458efe02ba021c7b5001d0046008807f001e00040218171008a04bc0918bd50e02399a022c07f0022010c0b8801900aa0214007838f02ee3e24b6a80010d02117439a835d03ea42b2021c01100021a040078055071e021400b801f007204540de81bf2afa) (ReplayFast.packedGroup 2 0x12001c007800d00160004001812f002203d40024011801e003400587b50001003600780070f020c7c00680f507ae008c01487b50312049c00a400d800e00340a181c7000e00340a18181030a004c00b86610036007400c8007063e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37755 : (runProg 6 (evenMask 217) (s37755,get4 s37755 0) p37755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6523 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h77 h78 h91 h96 h106 h111 h112 h120 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37755 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3471,Z7444,(R u1 Z4 1)⟩,⟨Z890,(R (R Z4459 u32 32) u96 96),Z890,Z890⟩,⟨Z1593,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1593,Z1593⟩,⟨Z2659,Z6549,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z169 68),Z3696,(R Z7593 u46 46),(R u68 Z169 68)⟩,⟨Z1076,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨(R u68 Z1848 68),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z6790 u47 47) u111 111),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3877,(R (R Z7794 u47 47) u111 111),(R u68 Z377 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z4953 u32 32) u91 91) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2016,Z5837,Z2016,Z2016⟩,⟨(R u121 Z2943 121),Z6977,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u77 Z637 77),Z4294,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1409,(R (R Z5236 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2254,Z6310,Z2254,Z2254⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7160 u47 47) u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3540,Z7466,(R u65 Z22 65)⟩,⟨Z938,Z4531,Z938,Z938⟩,⟨(R u65 Z1698 65),(R (R Z5481 u91 91) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2693 120),Z6622,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3737,(R (R Z7649 u47 47) u111 111),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1115,(R Z4825 u78 78),Z1115,Z1115⟩,⟨(R u117 Z1900 117),(R (R Z5630 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6829,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z447,(R Z3986 u78 78),Z7835,Z447⟩,⟨(R u121 Z1270 121),Z5007,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2066 120),Z5998,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2976 121),(R (R Z7034 u47 47) u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z669,(R Z4350 u91 91),Z669,Z669⟩,⟨Z1469,Z5282,Z1469,Z1469⟩,⟨(R (R Z2320 u13 13) u46 46),Z6370,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨(R Z3233 u64 64),(R (R Z7224 u47 47) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3582,Z7492,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),Z4627,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1762 u106 106),(R (R Z5516 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2726 53),Z6682,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z301,Z3784,Z7699,Z301⟩,⟨Z1135,(R Z4848 u78 78),Z1135,Z1135⟩,⟨(R Z1948 u46 46),(R (R Z5652 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u128 (R u120 Z2899 120) 128),Z6863,(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨Z517,(R Z4047 u78 78),Z517,Z517⟩,⟨Z1315,(R (R Z5102 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2138,Z6114,Z2138,Z2138⟩,⟨(R u121 Z3026 121),Z7080,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u77 Z745 77),Z4386,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1506,(R (R Z5344 u32 32) u96 96),Z1506,Z1506⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6434 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3333,(R (R Z7269 u47 47) u111 111),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3613,(R (R Z7536 u47 47) u111 111),(R u4 Z152 4)⟩,⟨Z1023,(R Z4745 u78 78),Z1023,Z1023⟩,⟨Z1813,(R (R Z5593 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u117 Z2747 117),Z6739,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3839,Z7739,(R u4 Z339 4)⟩,⟨Z1167,(R (R Z4883 u78 78) u112 112),Z1167,Z1167⟩,⟨Z1971,Z5750,Z1971,Z1971⟩,⟨(R u57 Z2927 57),(R (R Z6914 u47 47) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4202 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1339,(R Z5176 u112 112),Z1339,Z1339⟩,⟨Z2219,Z6186,Z2219,Z2219⟩,⟨(R u128 Z3084 128),Z7120,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z4436 u32 32) u96 96),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5398 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2585,Z6498,Z2585,Z2585⟩,⟨Z3386,(R (R Z7420 u47 47) u111 111),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R Z7449 u46 46),(R u1 Z9 1)⟩,⟨Z897,(R (R Z4463 u32 32) u96 96),Z897,Z897⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5440 u32 32) u91 91) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2665,(R (R Z6557 u47 47) u111 111),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z173 68),Z3712,(R (R Z7602 u47 47) u111 111),(R u68 Z173 68)⟩,⟨Z1093,(R Z4794 u78 78),Z1093,Z1093⟩,⟨(R u68 Z1857 68),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2787 117),Z6796,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z387,Z3881,(R Z7804 u46 46),Z387⟩,⟨(R u120 Z1215 120),(R (R Z4979 u32 32) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2026,Z5866,Z2026,Z2026⟩,⟨(R u57 Z2947 57),(R Z6988 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u77 Z641 77),(R Z4314 u91 91),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R Z1419 u32 32),(R (R (R Z5240 u32 32) u96 96) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2276,Z6322,Z2276,Z2276⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7168 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,(R (R Z7471 u47 47) u111 111),(R u65 Z28 65)⟩,⟨Z956,(R Z4566 u106 106),Z956,Z956⟩,⟨Z1712,(R (R Z5492 u91 91) u112 112),Z1712,Z1712⟩,⟨(R u120 Z2699 120),(R (R Z6642 u47 47) u111 111),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z249,Z3756,(R Z7674 u46 46),Z249⟩,⟨Z1119,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1119,Z1119⟩,⟨(R u117 Z1909 117),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2845 117),(R (R Z6836 u47 47) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z464,(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R (R Z7849 u46 46) u47 47) u111 111),Z464⟩,⟨(R Z1282 u91 91),(R Z5018 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2083,(R Z6014 u46 46),Z2083,Z2083⟩,⟨(R Z2998 u106 106),Z7048,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z710,(R Z4362 u91 91),Z710,Z710⟩,⟨(R Z1473 u13 13),(R Z5297 u112 112),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u77 Z2330 77),Z6382,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u128 Z3242 128),Z7242,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3587,Z7507,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R Z4667 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1771,Z5529,Z1771,Z1771⟩,⟨(R u53 Z2731 53),(R Z6694 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z316,Z3799,(R (R Z7720 u47 47) u111 111),Z316⟩,⟨Z1151,(R (R Z4862 u78 78) u106 106),Z1151,Z1151⟩,⟨Z1952,(R (R Z5665 u106 106) u112 112),Z1952,Z1952⟩,⟨(R u128 (R u120 Z2903 120) 128),(R (R Z6871 u47 47) u111 111),(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨Z532,(R (R Z4072 u32 32) u96 96),Z532,Z532⟩,⟨Z1320,(R (R Z5118 u32 32) u96 96),Z1320,Z1320⟩,⟨(R Z2157 u46 46),Z6126,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3037 121),(R Z7091 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z759,(R (R Z4421 u32 32) u96 96),Z759,Z759⟩,⟨Z1510,(R (R Z5349 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6454,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,(R (R Z7284 u47 47) u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3639,Z7567,(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),(R Z4750 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1817,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1817,Z1817⟩,⟨(R u117 Z2752 117),Z6746,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3858,Z7754,(R u4 Z346 4)⟩,⟨Z1175,(R (R Z4888 u78 78) u112 112),Z1175,Z1175⟩,⟨Z1975,(R (R Z5769 u106 106) u112 112),Z1975,Z1975⟩,⟨(R u121 Z2931 121),Z6940,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4252,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1346,Z5205,Z1346,Z1346⟩,⟨Z2230,Z6206,Z2230,Z2230⟩,⟨(R u128 Z3091 128),(R (R Z7125 u47 47) u111 111),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4440 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,Z5405,Z1553,Z1553⟩,⟨Z2608,Z6510,Z2608,Z2608⟩,⟨Z3415,Z7428,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3496,Z7456,(R u1 Z13 1)⟩,⟨Z908,(R (R Z4467 u32 32) u96 96),Z908,Z908⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5451 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2670,Z6581,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z202 65),Z3719,(R (R (R Z7627 u46 46) u47 47) u111 111),(R u65 Z202 65)⟩,⟨Z1103,(R (R Z4802 u78 78) u91 91),Z1103,Z1103⟩,⟨(R u68 Z1863 68),(R (R Z5620 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2817 53),Z6809,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3885,(R (R Z7809 u47 47) u111 111),(R u65 Z421 65)⟩,⟨(R Z1229 u96 96),(R (R Z4983 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨(R u57 Z2951 57),(R Z6997 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R (R Z4320 u32 32) u91 91) u96 96),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5245 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6336 u46 46),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u128 Z3196 128),(R Z7198 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,Z7477,(R u65 Z32 65)⟩,⟨(R Z968 u91 91),(R Z4582 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1729,(R Z5506 u91 91),Z1729,Z1729⟩,⟨(R u120 Z2705 120),(R (R Z6662 u47 47) u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z264,Z3761,(R (R (R Z7682 u46 46) u47 47) u111 111),Z264⟩,⟨Z1123,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1123,Z1123⟩,⟨(R u117 Z1917 117),(R (R Z5640 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u128 (R u120 Z2890 120) 128),Z6843,(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4008 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1299,(R (R Z5060 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u57 Z2093 57),Z6042,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3002 57),Z7070,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),(R (R Z4370 u32 32) u96 96),(R (R Z729 u13 13) u47 47),(R (R Z729 u13 13) u47 47)⟩,⟨(R u77 Z1481 77),(R (R Z5320 u91 91) u112 112),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6402,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u128 Z3291 128),Z7248,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3594,Z7514,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),Z4722,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1789,(R Z5570 u112 112),Z1789,Z1789⟩,⟨(R u117 Z2737 117),Z6720,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z327,Z3806,(R Z7728 u46 46),Z327⟩,⟨Z1157,(R (R Z4869 u78 78) u112 112),Z1157,Z1157⟩,⟨Z1961,Z5699,Z1961,Z1961⟩,⟨(R u57 Z2914 57),(R Z6879 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4137 u32 32) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1328,(R (R Z5122 u32 32) u96 96),Z1328,Z1328⟩,⟨(R Z2162 u46 46),Z6146,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3062,(R Z7103 u46 46),Z3062,Z3062⟩⟩,⟨⟨Z771,(R (R Z4427 u32 32) u96 96),Z771,Z771⟩,⟨Z1520,(R Z5373 u106 106),Z1520,Z1520⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6470,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3357,Z7401,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3647,Z7576,(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R Z4756 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1827 4),(R (R Z5602 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),(R (R Z6761 u47 47) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3862,(R (R (R Z7763 u46 46) u47 47) u111 111),(R u4 Z353 4)⟩,⟨Z1179,(R Z4895 u78 78),Z1179,Z1179⟩,⟨(R Z1998 u47 47),(R Z5782 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2935 121),Z6944,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4263 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1358,(R Z5214 u91 91),Z1358,Z1358⟩,⟨(R Z2238 u111 111),(R (R Z6222 u47 47) u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3102,(R (R Z7134 u47 47) u111 111),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1567,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1567,Z1567⟩,⟨Z2613,(R Z6518 u46 46),Z2613,Z2613⟩,⟨Z3425,Z7432,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,Z7462,(R u1 Z17 1)⟩,⟨Z915,(R Z4516 u106 106),Z915,Z915⟩,⟨(R u1 Z1666 1),(R (R Z5472 u91 91) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2681,Z6606,Z2681,Z2681⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3727,Z7641,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1108,(R (R Z4811 u78 78) u91 91),Z1108,Z1108⟩,⟨(R u53 Z1879 53),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2821 53),Z6823,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3931,(R (R Z7824 u47 47) u111 111),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R (R Z4988 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2056 u56 56),Z5982,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2955 57),(R (R Z7013 u47 47) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u77 Z651 77),(R (R Z4330 u91 91) u106 106),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5263,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2295,Z6350,Z2295,Z2295⟩,⟨Z3203,Z7217,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3574,(R (R (R Z7483 u46 46) u47 47) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),Z4600,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1744,(R (R Z5512 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u53 Z2721 53),(R Z6674 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z277,Z3776,Z7691,Z277⟩,⟨Z1127,(R (R Z4842 u78 78) u112 112),Z1127,Z1127⟩,⟨Z1937,(R (R Z5645 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u120 Z2895 120),(R Z6852 u46 46),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z500,(R (R Z4024 u78 78) u112 112),Z500,Z500⟩,⟨Z1310,Z5079,Z1310,Z1310⟩,⟨(R u121 Z2125 121),Z6074,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3012 57),Z7076,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z736,Z4378,Z736,Z736⟩,⟨(R u77 Z1490 77),(R (R Z5340 u32 32) u96 96),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6418,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨(R u128 (R (R Z3313 u96 96) u112 112) 128),Z7259,(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3601,Z7522,(R u4 Z143 4)⟩,⟨(R u68 Z1013 68),(R (R Z4741 u78 78) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1802,(R (R Z5589 u32 32) u96 96),Z1802,Z1802⟩,⟨(R u117 Z2742 117),Z6733,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z332,Z3830,Z7735,Z332⟩,⟨Z1163,(R Z4875 u78 78),Z1163,Z1163⟩,⟨Z1966,(R Z5718 u112 112),Z1966,Z1966⟩,⟨(R u57 Z2920 57),(R (R Z6898 u47 47) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4143,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1335,Z5130,Z1335,Z1335⟩,⟨(R Z2210 u47 47),(R (R Z6158 u47 47) u111 111),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3074 u64 64),(R Z7114 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4431 u32 32) u96 96) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1533,Z5387,Z1533,Z1533⟩,⟨Z2574,Z6486,Z2574,Z2574⟩,⟨Z3376,Z7412,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3677,(R Z7584 u46 46),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R Z4768 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1834 4),(R (R Z5607 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2779 u56 56),Z6784,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u68 Z367 68),Z3873,(R (R Z7784 u47 47) u111 111),(R u68 Z367 68)⟩,⟨Z1183,(R Z4903 u78 78),Z1183,Z1183⟩,⟨Z2004,Z5815,Z2004,Z2004⟩,⟨(R u121 Z2939 121),(R Z6967 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4278,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,Z5227,Z1394,Z1394⟩,⟨Z2242,Z6298,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7145,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z882,(R (R Z4449 u32 32) u96 96),Z882,Z882⟩,⟨Z1571,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1571,Z1571⟩,⟨Z2639,Z6526,Z2639,Z2639⟩,⟨Z3456,Z7439,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,Z7445,(R u1 Z5 1)⟩,⟨Z891,(R (R Z4460 u32 32) u96 96),Z891,Z891⟩,⟨Z1594,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1594,Z1594⟩,⟨Z2660,Z6550,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z170 68),Z3707,(R (R Z7594 u47 47) u111 111),(R u68 Z170 68)⟩,⟨Z1087,(R Z4787 u78 78),Z1087,Z1087⟩,⟨(R u68 Z1851 68),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2784 117),Z6791,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3878,(R Z7799 u46 46),(R u68 Z378 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4959 u91 91) u112 112),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2022,(R Z5841 u112 112),Z2022,Z2022⟩,⟨(R u121 Z2944 121),(R Z6978 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u77 Z638 77),Z4302,(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1410,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1410,Z1410⟩,⟨Z2259,Z6312,Z2259,Z2259⟩,⟨Z3158,(R Z7163 u46 46),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3543,Z7468,(R u65 Z24 65)⟩,⟨Z940,Z4536,Z940,Z940⟩,⟨(R u65 Z1700 65),(R Z5482 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2694,Z6630,Z2694,Z2694⟩⟩,⟨⟨Z228,Z3738,(R Z7656 u46 46),Z228⟩,⟨Z1116,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1116,Z1116⟩,⟨(R u117 Z1903 117),(R (R Z5631 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6830,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z459,(R Z3988 u78 78),(R (R (R Z7837 u46 46) u47 47) u111 111),Z459⟩,⟨(R u121 Z1271 121),Z5010,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2068 120),Z6002,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2977 121),Z7038,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R Z4352 u91 91),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R Z1470 u13 13),Z5286,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R (R Z2321 u13 13) u47 47),Z6374,(R (R Z2321 u13 13) u47 47),(R (R Z2321 u13 13) u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7225,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3583,Z7501,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),Z4638,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1763 u106 106),(R (R Z5518 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2727 53),(R (R (R Z6689 u46 46) u47 47) u111 111),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z302,Z3787,(R Z7701 u46 46),Z302⟩,⟨Z1136,(R Z4857 u78 78),Z1136,Z1136⟩,⟨(R Z1949 u46 46),Z5658,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u128 (R u120 Z2900 120) 128),Z6864,(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨Z518,(R (R Z4069 u32 32) u96 96),Z518,Z518⟩,⟨Z1316,(R (R Z5115 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2140,Z6118,Z2140,Z2140⟩,⟨(R u121 Z3027 121),Z7083,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z748,Z4398,Z748,Z748⟩,⟨Z1507,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1507,Z1507⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6438 u47 47) u111 111),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3337,(R Z7274 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3620,(R Z7542 u46 46),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R Z4746 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1814,(R (R Z5595 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u117 Z2748 117),Z6742,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3840,(R Z7744 u46 46),(R u4 Z340 4)⟩,⟨Z1169,(R (R Z4884 u78 78) u112 112),Z1169,Z1169⟩,⟨Z1972,(R (R Z5754 u106 106) u112 112),Z1972,Z1972⟩,⟨(R u57 Z2928 57),Z6933,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4204 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1340,Z5191,Z1340,Z1340⟩,⟨Z2223,Z6190,Z2223,Z2223⟩,⟨(R u128 Z3085 128),Z7122,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4437 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5400 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2600,Z6501,Z2600,Z2600⟩,⟨Z3390,Z7421,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3491,(R (R Z7450 u47 47) u111 111),(R u1 Z10 1)⟩,⟨Z899,(R (R Z4464 u32 32) u96 96),Z899,Z899⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5441 u32 32) u91 91) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2666,(R (R Z6558 u47 47) u111 111),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z174 68),Z3713,(R (R Z7615 u47 47) u111 111),(R u68 Z174 68)⟩,⟨Z1098,(R Z4796 u78 78),Z1098,Z1098⟩,⟨(R u68 Z1859 68),(R (R Z5617 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2788 117),Z6801,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3882,(R (R Z7805 u47 47) u111 111),(R u1 Z389 1)⟩,⟨(R u120 Z1218 120),(R (R Z4980 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2027 u111 111),Z5895,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2948 57),(R (R Z6989 u47 47) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u77 Z644 77),(R (R (R Z4317 u32 32) u91 91) u96 96),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R Z1420 u32 32),(R (R Z5241 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,Z6326,Z2278,Z2278⟩,⟨(R (R Z3182 u46 46) u64 64),Z7191,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3548,Z7472,(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R Z4567 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1720,(R (R Z5493 u91 91) u112 112),Z1720,Z1720⟩,⟨Z2701,Z6646,Z2701,Z2701⟩⟩,⟨⟨Z250,Z3758,(R (R Z7675 u47 47) u111 111),Z250⟩,⟨Z1120,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1120,Z1120⟩,⟨(R u117 Z1911 117),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2846 117),Z6839,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z466,(R (R (R Z3998 u32 32) u78 78) u96 96),Z466,Z466⟩,⟨Z1288,Z5026,Z1288,Z1288⟩,⟨(R u57 Z2086 57),(R Z6016 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2999,(R Z7049 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z711,(R Z4366 u91 91),Z711,Z711⟩,⟨Z1475,(R Z5313 u91 91),Z1475,Z1475⟩,⟨(R u77 Z2339 77),(R Z6386 u46 46),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u128 Z3244 128),Z7243,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3589,(R Z7508 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R Z4669 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1782,(R (R Z5544 u106 106) u112 112),Z1782,Z1782⟩,⟨(R u53 Z2732 53),(R (R Z6702 u47 47) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z317,Z3800,(R Z7723 u46 46),Z317⟩,⟨Z1153,(R (R Z4865 u78 78) u106 106),Z1153,Z1153⟩,⟨Z1954,(R Z5671 u106 106),Z1954,Z1954⟩,⟨(R u120 Z2904 120),(R Z6874 u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z540 u91 91),Z4080,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1322,(R (R Z5119 u32 32) u96 96),Z1322,Z1322⟩,⟨(R Z2158 u46 46),Z6130,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z3039 121),Z7096,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z760,(R (R Z4422 u32 32) u96 96),Z760,Z760⟩,⟨Z1517,(R (R Z5350 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6458,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3352,(R (R (R Z7287 u46 46) u47 47) u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,Z7568,(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R Z4752 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1818,(R (R Z5599 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2753,Z6754,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),Z3859,(R (R Z7756 u47 47) u111 111),(R u4 Z347 4)⟩,⟨Z1176,(R Z4889 u78 78),Z1176,Z1176⟩,⟨Z1976,(R (R Z5772 u106 106) u112 112),Z1976,Z1976⟩,⟨(R u121 Z2932 121),Z6941,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4254 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1347,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1347,Z1347⟩,⟨Z2235,Z6210,Z2235,Z2235⟩,⟨(R u128 Z3095 128),Z7128,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1564,Z5407,Z1564,Z1564⟩,⟨Z2609,Z6513,Z2609,Z2609⟩,⟨Z3417,Z7429,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,(R Z7457 u46 46),(R u1 Z14 1)⟩,⟨Z911,(R (R Z4468 u32 32) u96 96),Z911,Z911⟩,⟨(R Z1605 u91 91),(R Z5456 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2674,(R (R Z6592 u47 47) u111 111),Z2674,Z2674⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3721,(R (R Z7630 u47 47) u111 111),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1104,(R (R Z4805 u78 78) u91 91),Z1104,Z1104⟩,⟨(R u68 Z1864 68),(R (R Z5622 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),Z6813,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3886,Z7810,(R u65 Z422 65)⟩,⟨Z1235,(R (R (R Z4984 u32 32) u96 96) u112 112),Z1235,Z1235⟩,⟨Z2032,Z5970,Z2032,Z2032⟩,⟨(R u57 Z2952 57),(R (R Z6998 u47 47) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R Z4322 u91 91),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5246 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R Z2292 u106 106),(R (R Z6338 u47 47) u111 111),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3197 128),(R (R Z7199 u47 47) u111 111),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,(R Z7479 u46 46),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R Z4586 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1734,(R (R Z5509 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u120 Z2709 120),(R (R Z6664 u47 47) u111 111),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z270,Z3762,(R (R Z7685 u47 47) u111 111),Z270⟩,⟨Z1124,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1124,Z1124⟩,⟨Z1919,(R (R Z5641 u32 32) u96 96),Z1919,Z1919⟩,⟨(R u120 Z2892 120),(R Z6844 u46 46),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4009 u78 78) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1300,Z5067,Z1300,Z1300⟩,⟨(R u57 Z2095 57),Z6050,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3003 57),Z7071,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z4371 u32 32) u96 96),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1484,(R Z5321 u91 91),Z1484,Z1484⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6406,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z7252,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3595,Z7517,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),Z4726,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1793,(R Z5571 u112 112),Z1793,Z1793⟩,⟨(R u117 Z2738 117),Z6725,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z328,Z3809,(R (R Z7730 u47 47) u111 111),Z328⟩,⟨Z1158,(R Z4871 u78 78),Z1158,Z1158⟩,⟨Z1962,Z5700,Z1962,Z1962⟩,⟨(R u57 Z2916 57),Z6888,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4138 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1329,(R (R Z5124 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2189,Z6150,Z2189,Z2189⟩,⟨Z3067,Z7108,Z3067,Z3067⟩⟩,⟨⟨Z773,(R (R Z4428 u32 32) u96 96),Z773,Z773⟩,⟨(R Z1521 u32 32),(R (R Z5375 u106 106) u112 112),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6474,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3359,Z7406,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3651,Z7578,(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R Z4763 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1828 4),(R (R Z5603 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2761 53),Z6781,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3863,(R Z7764 u46 46),(R u68 Z361 68)⟩,⟨Z1180,(R Z4896 u78 78),Z1180,Z1180⟩,⟨(R Z1999 u47 47),(R Z5787 u106 106),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u121 Z2936 121),Z6961,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4266,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1360,(R (R Z5215 u91 91) u112 112),Z1360,Z1360⟩,⟨Z2239,(R (R Z6224 u47 47) u111 111),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7135,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4445 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1568,(R (R Z5424 u91 91) u112 112),Z1568,Z1568⟩,⟨Z2623,(R Z6519 u46 46),Z2623,Z2623⟩,⟨Z3427,Z7434,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,Z7463,(R u1 Z18 1)⟩,⟨Z916,Z4520,Z916,Z916⟩,⟨(R u65 Z1689 65),(R (R Z5474 u91 91) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2689 u56 56),Z6610,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z213 65),Z3729,Z7643,(R u65 Z213 65)⟩,⟨Z1110,(R (R Z4812 u78 78) u91 91),Z1110,Z1110⟩,⟨(R u53 Z1881 53),(R (R Z5626 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2822 53),Z6824,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3971,(R (R (R Z7827 u46 46) u47 47) u111 111),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u57 Z1248 57),(R (R Z4989 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2059 120),Z5986,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2956 57),(R (R Z7024 u47 47) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z663,(R Z4334 u91 91),Z663,Z663⟩,⟨(R Z1446 u96 96),(R Z5268 u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6354,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3209,Z7221,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3575,(R Z7484 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),Z4604,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1750,(R (R Z5513 u32 32) u96 96),Z1750,Z1750⟩,⟨(R u53 Z2722 53),(R (R Z6677 u47 47) u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3778,Z7692,(R Z279 u78 78)⟩,⟨Z1128,(R Z4843 u78 78),Z1128,Z1128⟩,⟨(R Z1945 u46 46),(R (R Z5646 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u128 (R u120 Z2896 120) 128),(R (R Z6853 u47 47) u111 111),(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨Z512,(R Z4027 u78 78),Z512,Z512⟩,⟨Z1311,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1311,Z1311⟩,⟨(R u121 Z2126 121),Z6078,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3013 57),Z7077,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z737,Z4379,Z737,Z737⟩,⟨Z1495,(R (R Z5341 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2472,Z6422,Z2472,Z2472⟩,⟨Z3317,(R Z7261 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3602,Z7526,(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),(R Z4742 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1803,(R (R Z5590 u32 32) u96 96),Z1803,Z1803⟩,⟨(R u117 Z2743 117),Z6734,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z333,Z3833,Z7736,Z333⟩,⟨Z1164,(R (R Z4876 u78 78) u112 112),Z1164,Z1164⟩,⟨Z1968,Z5729,Z1968,Z1968⟩,⟨(R u57 Z2921 57),Z6904,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4166,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1336,Z5135,Z1336,Z1336⟩,⟨(R Z2212 u47 47),Z6162,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3075 u64 64),(R (R Z7115 u47 47) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1535,Z5388,Z1535,Z1535⟩,⟨Z2576,Z6493,Z2576,Z2576⟩,⟨Z3378,Z7413,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3684,Z7586,(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1836 4),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6787,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3874,(R Z7787 u46 46),(R u68 Z371 68)⟩,⟨Z1185,(R (R Z4908 u32 32) u96 96),Z1185,Z1185⟩,⟨Z2007,(R Z5821 u112 112),Z2007,Z2007⟩,⟨(R u121 Z2940 121),(R (R Z6968 u47 47) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4282,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1398,(R Z5228 u112 112),Z1398,Z1398⟩,⟨Z2243,Z6302,Z2243,Z2243⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7149 u47 47) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z885,(R (R Z4450 u32 32) u96 96),Z885,Z885⟩,⟨Z1572,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1572,Z1572⟩,⟨Z2647,Z6534,Z2647,Z2647⟩,⟨Z3462,(R Z7440 u46 46),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3473,Z7447,(R u1 Z7 1)⟩,⟨Z892,(R (R Z4461 u32 32) u96 96),Z892,Z892⟩,⟨Z1595,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1595,Z1595⟩,⟨Z2661,(R Z6554 u46 46),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z171 68),Z3708,Z7599,(R u68 Z171 68)⟩,⟨Z1088,(R (R Z4792 u78 78) u112 112),Z1088,Z1088⟩,⟨(R u68 Z1853 68),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2785 117),Z6794,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3879,(R (R Z7800 u47 47) u111 111),(R u68 Z379 68)⟩,⟨Z1209,(R (R Z4966 u32 32) u96 96),Z1209,Z1209⟩,⟨(R Z2024 u111 111),(R Z5852 u112 112),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2945 121),(R (R Z6979 u47 47) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u77 Z639 77),Z4306,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R Z1415 u32 32),(R (R Z5238 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2267,Z6314,Z2267,Z2267⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7164 u47 47) u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3545,Z7469,(R u65 Z25 65)⟩,⟨Z947,Z4551,Z947,Z947⟩,⟨(R u65 Z1703 65),(R Z5483 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2697 120),Z6634,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z243,Z3739,(R (R Z7657 u47 47) u111 111),Z243⟩,⟨Z1117,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1117,Z1117⟩,⟨(R u117 Z1905 117),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2843 117),Z6834,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z461,(R (R Z3991 u78 78) u91 91),(R (R (R Z7843 u46 46) u47 47) u111 111),Z461⟩,⟨(R u121 Z1279 121),(R Z5012 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2072 120),Z6006,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2979 121),Z7042,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R Z4358 u91 91),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R Z1471 u13 13),Z5289,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2326,Z6378,Z2326,Z2326⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7235 u47 47) u111 111),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3585,Z7502,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z4655 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1764 u106 106),(R (R Z5519 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2728 53),(R (R (R Z6690 u46 46) u47 47) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z303,Z3789,(R (R Z7702 u47 47) u111 111),Z303⟩,⟨Z1137,(R (R Z4859 u78 78) u106 106),Z1137,Z1137⟩,⟨(R Z1950 u46 46),Z5661,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2901 120),(R (R Z6866 u47 47) u111 111),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z523,(R (R Z4070 u32 32) u96 96),Z523,Z523⟩,⟨Z1317,(R (R Z5116 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2145,Z6122,Z2145,Z2145⟩,⟨(R u121 Z3028 121),Z7085,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z756 u111 111),Z4410,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1508,(R (R Z5346 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2507,Z6442,Z2507,Z2507⟩,⟨Z3339,(R (R Z7275 u47 47) u111 111),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,(R (R (R Z7561 u46 46) u47 47) u111 111),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R Z4748 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1815,(R (R Z5596 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u117 Z2750 117),(R Z6744 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3841,(R (R Z7745 u47 47) u111 111),(R u4 Z341 4)⟩,⟨Z1172,(R (R Z4886 u78 78) u112 112),Z1172,Z1172⟩,⟨Z1973,(R Z5763 u106 106),Z1973,Z1973⟩,⟨(R u57 Z2929 57),Z6934,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4212,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1342,(R Z5193 u91 91),Z1342,Z1342⟩,⟨Z2224,Z6194,Z2224,Z2224⟩,⟨(R u128 Z3089 128),Z7123,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4438 u32 32) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1551 u78 78),(R Z5401 u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2602,Z6502,Z2602,Z2602⟩,⟨Z3412,Z7423,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,Z7451,(R u1 Z11 1)⟩,⟨Z901,(R (R Z4465 u32 32) u96 96),Z901,Z901⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R Z5442 u32 32) u91 91) u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2668,Z6562,Z2668,Z2668⟩⟩,⟨⟨Z175,Z3716,(R (R Z7620 u47 47) u111 111),Z175⟩,⟨Z1100,(R Z4797 u78 78),Z1100,Z1100⟩,⟨(R u68 Z1860 68),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2789 117),(R (R Z6803 u47 47) u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3883,Z7806,(R u65 Z415 65)⟩,⟨(R u120 Z1221 120),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2028 u111 111),Z5934,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2949 57),Z6992,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u77 Z645 77),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1435,(R (R Z5242 u32 32) u96 96),Z1435,Z1435⟩,⟨(R (R Z2289 u106 106) u112 112),Z6330,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3183 u46 46),Z7192,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,Z7474,(R u65 Z30 65)⟩,⟨Z966,(R Z4578 u106 106),Z966,Z966⟩,⟨Z1723,(R Z5498 u91 91),Z1723,Z1723⟩,⟨(R u120 Z2703 120),Z6654,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z251,Z3759,(R Z7678 u46 46),Z251⟩,⟨Z1121,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z1121,Z1121⟩,⟨(R u117 Z1913 117),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2847 117),Z6840,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z469,(R (R (R Z3999 u32 32) u78 78) u96 96),Z469,Z469⟩,⟨Z1289,(R Z5041 u112 112),Z1289,Z1289⟩,⟨(R u57 Z2089 57),(R (R Z6018 u47 47) u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3000 57),(R (R Z7050 u47 47) u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z713,(R Z4368 u91 91),Z713,Z713⟩,⟨(R u77 Z1476 77),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R Z2342 u111 111),(R (R Z6390 u47 47) u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u128 Z3246 128),(R Z7244 u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3591,(R (R Z7509 u47 47) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4671 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1787,Z5556,Z1787,Z1787⟩,⟨(R u53 Z2735 53),Z6716,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z321,Z3801,(R (R Z7724 u47 47) u111 111),Z321⟩,⟨Z1155,(R (R Z4866 u78 78) u106 106),Z1155,Z1155⟩,⟨Z1957,Z5682,Z1957,Z1957⟩,⟨(R u128 (R u120 Z2905 120) 128),(R (R Z6875 u47 47) u111 111),(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨Z541,(R Z4130 u91 91),Z541,Z541⟩,⟨Z1325,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1325,Z1325⟩,⟨(R Z2159 u46 46),Z6132,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3050 u91 91),Z7097,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z762,(R (R Z4424 u32 32) u96 96),Z762,Z762⟩,⟨Z1518,(R (R Z5351 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6462,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3353,(R (R Z7290 u47 47) u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3642,(R Z7574 u46 46),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R (R Z4753 u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1822 4),(R (R Z5600 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),Z6759,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3860,(R Z7759 u46 46),(R u4 Z351 4)⟩,⟨Z1177,(R Z4891 u78 78),Z1177,Z1177⟩,⟨Z1977,(R (R Z5773 u106 106) u112 112),Z1977,Z1977⟩,⟨(R u121 Z2933 121),(R Z6942 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4261 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1349,(R Z5210 u91 91),Z1349,Z1349⟩,⟨(R Z2236 u111 111),Z6214,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u128 Z3096 128),Z7131,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1565,Z5409,Z1565,Z1565⟩,⟨Z2610,Z6514,Z2610,Z2610⟩,⟨Z3418,(R Z7430 u46 46),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R (R Z7458 u47 47) u111 111),(R u1 Z15 1)⟩,⟨Z913,Z4491,Z913,Z913⟩,⟨Z1659,(R Z5462 u91 91),Z1659,Z1659⟩,⟨Z2675,Z6594,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z207 65),Z3722,Z7633,(R u65 Z207 65)⟩,⟨Z1105,(R (R Z4808 u78 78) u91 91),Z1105,Z1105⟩,⟨Z1871,(R (R Z5623 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2819 53),(R Z6814 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z3915 u91 91),(R (R (R Z7812 u46 46) u47 47) u111 111),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u57 Z1239 57),(R (R Z4985 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,Z5974,Z2041,Z2041⟩,⟨(R u57 Z2953 57),(R Z7005 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R Z4326 u91 91),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5252,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R Z2293 u112 112),(R (R Z6340 u47 47) u111 111),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u128 Z3198 128),(R (R Z7212 u47 47) u111 111),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,(R (R Z7480 u47 47) u111 111),(R u65 Z34 65)⟩,⟨Z970,(R Z4596 u112 112),Z970,Z970⟩,⟨Z1735,(R (R Z5510 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u120 Z2710 120),Z6666,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R Z275 u78 78),Z3763,Z7688,(R Z275 u78 78)⟩,⟨Z1125,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1125,Z1125⟩,⟨Z1924,(R (R Z5642 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u128 (R u120 Z2893 120) 128),(R (R Z6845 u47 47) u111 111),(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4011 u78 78) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1302,(R (R Z5075 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u121 Z2121 121),Z6054,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3010 57),Z7072,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u77 Z733 77),(R (R Z4372 u32 32) u96 96),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u77 Z1485 77),(R Z5324 u91 91),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6410,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R u128 (R u120 Z3295 120) 128),(R Z7253 u46 46),(R u128 (R u120 Z3295 120) 128),(R u128 (R u120 Z3295 120) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3596,(R Z7518 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4733 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1796,(R (R Z5587 u32 32) u96 96),Z1796,Z1796⟩,⟨(R u117 Z2740 117),Z6726,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z329,Z3811,Z7733,Z329⟩,⟨Z1160,(R Z4873 u78 78),Z1160,Z1160⟩,⟨Z1963,Z5705,Z1963,Z1963⟩,⟨(R u57 Z2917 57),Z6892,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z546,(R (R Z4139 u32 32) u96 96),Z546,Z546⟩,⟨Z1330,(R (R Z5125 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2198,(R Z6154 u46 46),Z2198,Z2198⟩,⟨Z3072,Z7112,Z3072,Z3072⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1526 u32 32),(R Z5376 u106 106),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2560,(R Z6478 u46 46),Z2560,Z2560⟩,⟨Z3373,(R Z7407 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3674,Z7580,(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R Z4765 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1831 4),(R (R Z5605 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2762 53),Z6782,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3866,(R (R Z7773 u47 47) u111 111),(R u68 Z365 68)⟩,⟨Z1181,(R Z4901 u78 78),Z1181,Z1181⟩,⟨(R Z2001 u47 47),Z5793,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2937 121),Z6965,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4270,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1363,(R Z5220 u91 91),Z1363,Z1363⟩,⟨(R Z2240 u111 111),Z6226,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7141 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z859,(R (R Z4446 u32 32) u96 96),Z859,Z859⟩,⟨Z1569,(R Z5426 u91 91),Z1569,Z1569⟩,⟨Z2634,(R (R Z6522 u47 47) u111 111),Z2634,Z2634⟩,⟨Z3428,Z7437,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R Z7464 u46 46),(R u65 Z20 65)⟩,⟨Z917,Z4524,Z917,Z917⟩,⟨(R u65 Z1692 65),(R Z5478 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2691 u56 56),(R Z6614 u46 46),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z214 65),Z3733,Z7647,(R u65 Z214 65)⟩,⟨Z1113,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨(R u53 Z1885 53),(R (R Z5627 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6825 u46 46),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z3976 u78 78),(R Z7833 u46 46),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u57 Z1254 57),(R (R Z4990 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2060,Z5990,Z2060,Z2060⟩,⟨(R u121 Z2973 121),(R (R Z7028 u47 47) u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z664,(R Z4338 u91 91),Z664,Z664⟩,⟨Z1447,(R Z5274 u106 106),Z1447,Z1447⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),Z6358,(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨Z3211,Z7222,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3579,(R (R Z7486 u47 47) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),Z4612,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1760 u106 106),(R (R (R Z5514 u32 32) u96 96) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2724 53),(R (R Z6678 u47 47) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3780,(R Z7693 u46 46),(R Z280 u78 78)⟩,⟨Z1129,(R Z4844 u78 78),Z1129,Z1129⟩,⟨(R Z1946 u46 46),(R (R Z5650 u32 32) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2897 120),(R Z6859 u46 46),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z514,(R Z4031 u78 78),Z514,Z514⟩,⟨Z1312,(R Z5090 u91 91),Z1312,Z1312⟩,⟨(R u121 Z2128 121),(R (R Z6090 u47 47) u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3014 57),(R Z7078 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u77 Z742 77),Z4380,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1500,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1500,Z1500⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6426,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3321,(R (R Z7262 u47 47) u111 111),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3603,(R Z7527 u46 46),(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),(R Z4743 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1805,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1805,Z1805⟩,⟨(R u117 Z2744 117),Z6736,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z334,Z3835,(R Z7737 u46 46),Z334⟩,⟨Z1165,(R Z4880 u78 78),Z1165,Z1165⟩,⟨Z1969,(R Z5736 u112 112),Z1969,Z1969⟩,⟨(R u57 Z2922 57),Z6907,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4167,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1337,(R (R Z5150 u106 106) u112 112),Z1337,Z1337⟩,⟨Z2213,Z6174,Z2213,Z2213⟩,⟨Z3076,Z7118,Z3076,Z3076⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4433 u32 32) u96 96),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1544,Z5391,Z1544,Z1544⟩,⟨Z2581,Z6494,Z2581,Z2581⟩,⟨Z3382,Z7418,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3691,Z7588,(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R Z4778 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1837 4),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6788,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z372 68),Z3875,(R (R Z7788 u47 47) u111 111),(R u68 Z372 68)⟩,⟨(R Z1203 u32 32),(R (R Z4924 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2010,Z5830,Z2010,Z2010⟩,⟨(R u121 Z2941 121),Z6972,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4290,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1403,Z5229,Z1403,Z1403⟩,⟨Z2245,Z6304,Z2245,Z2245⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7155 u47 47) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z887,(R (R Z4457 u32 32) u96 96),Z887,Z887⟩,⟨Z1573,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1573,Z1573⟩,⟨Z2649,Z6538,Z2649,Z2649⟩,⟨Z3469,(R (R Z7441 u47 47) u111 111),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,Z7448,(R u1 Z8 1)⟩,⟨Z895,(R (R Z4462 u32 32) u96 96),Z895,Z895⟩,⟨Z1599,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1599,Z1599⟩,⟨Z2663,(R Z6556 u46 46),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z172 68),Z3710,(R Z7601 u46 46),(R u68 Z172 68)⟩,⟨Z1090,(R Z4793 u78 78),Z1090,Z1090⟩,⟨(R u68 Z1854 68),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2786 117),Z6795,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z384,Z3880,Z7803,Z384⟩,⟨(R u120 Z1212 120),(R Z4972 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2025 u111 111),Z5861,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2946,Z6982,Z2946,Z2946⟩⟩,⟨⟨(R u77 Z640 77),Z4309,(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1418,(R (R Z5239 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2268,Z6318,Z2268,Z2268⟩,⟨(R Z3180 u64 64),(R (R (R Z7167 u46 46) u47 47) u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3546,(R Z7470 u46 46),(R u65 Z26 65)⟩,⟨Z950,(R Z4556 u106 106),Z950,Z950⟩,⟨Z1706,(R Z5485 u91 91),Z1706,Z1706⟩,⟨(R u120 Z2698 120),(R Z6638 u46 46),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z248,Z3741,(R Z7663 u46 46),Z248⟩,⟨Z1118,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1118,Z1118⟩,⟨(R u117 Z1907 117),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2844 117),(R Z6835 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z462,(R Z3994 u78 78),(R Z7844 u46 46),Z462⟩,⟨(R u121 Z1280 121),(R (R Z5014 u106 106) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2078 u112 112),Z6010,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2981 121),Z7043,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z705,(R Z4359 u91 91),Z705,Z705⟩,⟨(R Z1472 u13 13),(R Z5296 u112 112),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u77 Z2328 77),Z6381,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R Z3237 u47 47),Z7238,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨Z88,Z3586,Z7504,Z88⟩,⟨(R u4 Z989 4),(R Z4656 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1765,(R (R Z5520 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u53 Z2729 53),(R (R (R Z6692 u46 46) u47 47) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z315,Z3794,(R Z7708 u46 46),Z315⟩,⟨Z1146,(R (R (R Z4861 u78 78) u106 106) u112 112),Z1146,Z1146⟩,⟨Z1951,Z5662,Z1951,Z1951⟩,⟨(R u128 (R u120 Z2902 120) 128),Z6869,(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨Z526,(R (R Z4071 u32 32) u96 96),Z526,Z526⟩,⟨Z1319,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1319,Z1319⟩,⟨Z2151,Z6125,Z2151,Z2151⟩,⟨(R u121 Z3036 121),Z7090,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z758,Z4414,Z758,Z758⟩,⟨Z1509,(R (R Z5347 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6450,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,(R (R Z7280 u47 47) u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3635,(R Z7562 u46 46),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R Z4749 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1816,(R (R Z5597 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u117 Z2751 117),(R (R Z6745 u47 47) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3854,(R (R Z7751 u47 47) u111 111),(R u4 Z345 4)⟩,⟨Z1174,(R (R Z4887 u78 78) u112 112),Z1174,Z1174⟩,⟨Z1974,(R (R Z5768 u106 106) u112 112),Z1974,Z1974⟩,⟨(R u121 Z2930 121),Z6935,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4228 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1344,(R (R Z5195 u32 32) u96 96),Z1344,Z1344⟩,⟨Z2225,Z6202,Z2225,Z2225⟩,⟨(R u128 Z3090 128),(R Z7124 u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4439 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5403,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2607,Z6506,Z2607,Z2607⟩,⟨Z3413,Z7424,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,Z7453,(R u1 Z12 1)⟩,⟨Z905,(R (R Z4466 u32 32) u96 96),Z905,Z905⟩,⟨(R Z1603 u96 96),(R Z5449 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2669,Z6578,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z176 1),Z3718,(R (R Z7624 u47 47) u111 111),(R u1 Z176 1)⟩,⟨Z1101,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z1101,Z1101⟩,⟨(R u68 Z1862 68),(R (R Z5619 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2806,Z6808,Z2806,Z2806⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3884,(R Z7808 u46 46),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u120 Z1224 120),(R (R Z4982 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2029 u111 111),Z5954,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2950 57),Z6996,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R (R Z4319 u32 32) u91 91) u96 96),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1436,(R (R Z5244 u32 32) u96 96),Z1436,Z1436⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6334 u46 46),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7197,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R (R Z7476 u47 47) u111 111),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R Z4580 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1726,(R Z5501 u91 91),Z1726,Z1726⟩,⟨(R u120 Z2704 120),(R Z6658 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z254,Z3760,(R (R Z7679 u47 47) u111 111),Z254⟩,⟨Z1122,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1122,Z1122⟩,⟨(R u117 Z1914 117),(R (R Z5638 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2848 117),Z6842,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1291,Z5049,Z1291,Z1291⟩,⟨(R u57 Z2091 57),Z6022,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3001 57),Z7068,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z722,(R (R Z4369 u32 32) u96 96),Z722,Z722⟩,⟨(R u77 Z1479 77),(R (R Z5317 u91 91) u106 106),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2382,Z6394,Z2382,Z2382⟩,⟨(R Z3263 u111 111),(R (R Z7245 u47 47) u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3593,Z7510,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),Z4708,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1788,Z5564,Z1788,Z1788⟩,⟨(R u53 Z2736 53),Z6719,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z322,Z3803,(R (R (R Z7727 u46 46) u47 47) u111 111),Z322⟩,⟨Z1156,(R (R Z4867 u78 78) u106 106),Z1156,Z1156⟩,⟨Z1959,(R Z5691 u112 112),Z1959,Z1959⟩,⟨(R u120 Z2908 120),(R (R (R Z6878 u46 46) u47 47) u111 111),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z543 u91 91),Z4134,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1326,(R (R Z5121 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2161 u46 46),Z6138,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3052,Z7098,Z3052,Z3052⟩⟩,⟨⟨Z765,(R (R Z4425 u32 32) u96 96),Z765,Z765⟩,⟨Z1519,Z5355,Z1519,Z1519⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6466,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3355,Z7400,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3644,(R (R Z7575 u47 47) u111 111),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1825 4),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),(R Z6760 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3861,(R (R Z7760 u47 47) u111 111),(R u4 Z352 4)⟩,⟨Z1178,(R Z4893 u78 78),Z1178,Z1178⟩,⟨Z1984,(R Z5776 u106 106),Z1984,Z1984⟩,⟨(R u121 Z2934 121),(R (R Z6943 u47 47) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4262 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1353,(R Z5213 u91 91),Z1353,Z1353⟩,⟨(R Z2237 u111 111),(R Z6218 u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u128 Z3097 128),(R Z7133 u46 46),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1566,Z5416,Z1566,Z1566⟩,⟨Z2611,(R Z6517 u46 46),Z2611,Z2611⟩,⟨Z3422,(R (R Z7431 u47 47) u111 111),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,Z7461,(R u1 Z16 1)⟩,⟨Z914,Z4502,Z914,Z914⟩,⟨(R u1 Z1663 1),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,Z6602,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z208 65),Z3726,(R Z7639 u46 46),(R u65 Z208 65)⟩,⟨Z1107,(R (R Z4810 u78 78) u91 91),Z1107,Z1107⟩,⟨(R u53 Z1874 53),(R (R Z5624 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),Z6819,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3922 u32 32) u96 96),(R Z7823 u46 46),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z4986 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2053 u56 56),Z5978,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2954 57),(R (R Z7006 u47 47) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R Z4327 u91 91),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R Z1444 u91 91),Z5255,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6342,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u128 Z3200 128),Z7216,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3569,Z7481,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),Z4599,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1739,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1739,Z1739⟩,⟨Z2716,(R Z6673 u46 46),Z2716,Z2716⟩⟩,⟨⟨(R Z276 u78 78),Z3775,Z7689,(R Z276 u78 78)⟩,⟨Z1126,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1126,Z1126⟩,⟨Z1931,(R (R Z5644 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u128 (R u120 Z2894 120) 128),Z6846,(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4016 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1305,Z5076,Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z6062,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3011 57),Z7073,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u77 Z734 77),Z4374,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u77 Z1487 77),(R (R Z5327 u32 32) u96 96),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6414,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R u128 (R u120 Z3301 120) 128),(R (R Z7254 u47 47) u111 111),(R u128 (R u120 Z3301 120) 128),(R u128 (R u120 Z3301 120) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3599,Z7520,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1799,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1799,Z1799⟩,⟨(R u117 Z2741 117),(R (R Z6728 u47 47) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z330,Z3823,Z7734,Z330⟩,⟨Z1161,(R Z4874 u78 78),Z1161,Z1161⟩,⟨Z1965,(R (R Z5710 u106 106) u112 112),Z1965,Z1965⟩,⟨(R u57 Z2918 57),(R Z6897 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4140 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1331,(R (R Z5126 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2204,(R Z6156 u46 46),Z2204,Z2204⟩,⟨(R Z3073 u64 64),Z7113,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1531,(R Z5379 u106 106),Z1531,Z1531⟩,⟨Z2573,(R (R Z6482 u47 47) u111 111),Z2573,Z2573⟩,⟨Z3375,(R (R Z7408 u47 47) u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3675,Z7582,(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R Z4766 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1833 4),(R (R Z5606 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2763 53),Z6783,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,(R (R Z7779 u47 47) u111 111),(R u68 Z366 68)⟩,⟨Z1182,(R Z4902 u78 78),Z1182,Z1182⟩,⟨(R Z2003 u47 47),(R Z5800 u112 112),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2938 121),Z6966,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4274 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1367,(R (R Z5222 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2241 u111 111),Z6294,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7142 u47 47) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z864,(R (R Z4448 u32 32) u96 96),Z864,Z864⟩,⟨Z1570,(R Z5428 u91 91),Z1570,Z1570⟩,⟨Z2635,(R (R Z6523 u47 47) u111 111),Z2635,Z2635⟩,⟨Z3430,Z7438,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,(R (R Z7465 u47 47) u111 111),(R u65 Z21 65)⟩,⟨Z935,(R Z4528 u112 112),Z935,Z935⟩,⟨(R u65 Z1694 65),(R Z5479 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2692 u56 56),(R (R Z6618 u47 47) u111 111),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3735,(R Z7648 u46 46),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1114,(R Z4818 u78 78),Z1114,Z1114⟩,⟨(R u53 Z1888 53),(R (R Z5629 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z6826 u47 47) u111 111),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z440,(R Z3984 u78 78),(R (R Z7834 u47 47) u111 111),Z440⟩,⟨(R u121 Z1268 121),Z5006,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2062 120),Z5992,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2974 121),(R (R (R Z7031 u46 46) u47 47) u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z666,(R Z4346 u91 91),Z666,Z666⟩,⟨Z1448,(R Z5276 u106 106),Z1448,Z1448⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),Z6362,(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7223 u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3581,Z7490,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R Z4624 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1761,(R (R Z5515 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u53 Z2725 53),(R (R Z6679 u47 47) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z281,Z3782,(R (R Z7694 u47 47) u111 111),Z281⟩,⟨Z1134,(R Z4846 u78 78),Z1134,Z1134⟩,⟨Z1947,(R (R Z5651 u32 32) u96 96),Z1947,Z1947⟩,⟨(R u120 Z2898 120),(R (R Z6860 u47 47) u111 111),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z515,(R Z4039 u78 78),Z515,Z515⟩,⟨Z1313,(R Z5094 u91 91),Z1313,Z1313⟩,⟨(R Z2131 u106 106),Z6110,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3015 57),(R (R Z7079 u47 47) u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u77 Z743 77),(R Z4382 u106 106),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1505,(R (R Z5343 u32 32) u96 96),Z1505,Z1505⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6430,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3331,Z7265,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3611,(R (R Z7528 u47 47) u111 111),(R u4 Z147 4)⟩,⟨Z1018,(R (R Z4744 u78 78) u112 112),Z1018,Z1018⟩,⟨Z1808,(R (R Z5592 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u117 Z2745 117),Z6737,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3837,(R (R Z7738 u47 47) u111 111),(R u4 Z335 4)⟩,⟨Z1166,(R Z4881 u78 78),Z1166,Z1166⟩,⟨Z1970,Z5745,Z1970,Z1970⟩,⟨(R u57 Z2926 57),Z6910,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4201 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1338,Z5163,Z1338,Z1338⟩,⟨Z2217,Z6182,Z2217,Z2217⟩,⟨(R u128 Z3083 128),Z7119,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4435 u32 32) u96 96),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5397 u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2582,Z6497,Z2582,Z2582⟩,⟨Z3385,(R Z7419 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3692,Z7592,(R u68 Z168 68)⟩,⟨Z1070,(R (R Z4784 u78 78) u91 91),Z1070,Z1070⟩,⟨(R u4 Z1838 4),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6789 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z373 68),Z3876,(R (R (R Z7791 u46 46) u47 47) u111 111),(R u68 Z373 68)⟩,⟨(R Z1205 u56 56),(R (R Z4939 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2013,Z5835,Z2013,Z2013⟩,⟨(R u121 Z2942 121),Z6976,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z595,Z4291,Z595,Z595⟩,⟨Z1404,(R (R Z5235 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2248,Z6306,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7159 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z888,(R (R Z4458 u32 32) u96 96),Z888,Z888⟩,⟨(R Z1574 u32 32),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2658,Z6546,Z2658,Z2658⟩,⟨Z3470,Z7442,Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37755 ok37755)
