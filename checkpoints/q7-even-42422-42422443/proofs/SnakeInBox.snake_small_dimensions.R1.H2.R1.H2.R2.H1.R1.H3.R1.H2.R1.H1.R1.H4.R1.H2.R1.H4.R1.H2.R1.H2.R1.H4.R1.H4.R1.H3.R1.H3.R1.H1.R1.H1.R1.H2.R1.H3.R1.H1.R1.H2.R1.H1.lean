import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s27139 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506535) (lf 155653) (lf 155653)) (node (lf 15637749925) (lf 117659824472116) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 7010483400919983849484) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 882793494069411872) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 94567060471852) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 13825212494) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728707) (lf 6936723447322287325198) (lf 1728707) (lf 1728707)) (node (lf 8389599349) (lf 1153025970560024632) (lf 8389599349) (lf 8389599349))) (node (node (lf 963853893275631750) (lf 1080976069815566412) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 136351858458792) (lf 1144039658134208608) (lf 136351858458792) (lf 136351858458792)) (node (lf 17114554575) (lf 936849882931986452) (lf 17114554575) (lf 17114554575)) (lf 2089087)) (node (node (lf 34636696838159) (lf 17046683678) (lf 34636696838159) (lf 34636696838159)) (node (lf 5570601027) (lf 140752723509296) (lf 5570601027) (lf 5570601027)) (node (lf 132506789388489) (lf 1153040261929697302) (lf 132506789388489) (lf 132506789388489)) (lf 3211569))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 9298194940028278063156) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697860) (lf 7674692288364302270476) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114718383) (lf 7674674287159932289060) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370723237347941498886) (lf 1135006071204577332) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030833297) (lf 138553095848026) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384979) (lf 1153025967741452302) (lf 14564384979) (lf 14564384979)) (node (lf 7986667575) (lf 936853182272372798) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458905) (lf 1035947770123173978) (lf 12416458905) (lf 12416458905)) (node (lf 103916399583387) (lf 140752723230734) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859683) (lf 118753430536212) (lf 1859683) (lf 1859683)) (lf 141304359002353)) (node (node (lf 2886000675) (lf 95669054717996) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 1022431477910601798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 892971) (lf 7010555466210603302938) (lf 892971) (lf 892971)) (lf 3391803))) (node (node (node (lf 1171591) (lf 3359103) (lf 1171591) (lf 1171591)) (node (lf 103915728511117) (lf 113262180548666) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893197967) (lf 936826793187508238) (lf 13893197967) (lf 13893197967)) (node (lf 141303419314385) (lf 8560118003799113007142) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3288604689) (lf 13690830853) (lf 3288604689) (lf 3288604689)) (node (lf 837768498751226002) (lf 136355548954736) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12691900403601495359512) (lf 855766396733407252) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 136905775456441)) (node (node (lf 981886983751221386) (lf 1135033558995271782) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094074925) (lf 140754333909014) (lf 4094074925) (lf 4094074925)) (node (lf 1062977070778040484) (lf 7010483406417541988374) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3260681)) (node (node (lf 125906229502117) (lf 102266258800686) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 140754334580840) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 140747823874074) (lf 1958059) (lf 1958059)) (lf 3440975))) (node (node (node (lf 1253521) (lf 1105950) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 1135009369001033786) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461164236816) (lf 7010456380421731205134) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974899) (lf 1153024870511509552) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 16107233392) (lf 1812127763) (lf 1812127763)) (node (lf 103366442524836) (lf 8855401038958056620110) (lf 103366442524836) (lf 103366442524836)) (node (lf 14698569931) (lf 855771894291628052) (lf 14698569931) (lf 14698569931)) (lf 2072827)) (node (node (lf 6241394701) (lf 117653515976734) (lf 6241394701) (lf 6241394701)) (node (lf 34638576148511) (lf 124805307924512) (lf 34638576148511) (lf 34638576148511)) (node (lf 62129454243941) (lf 6936804516513626652694) (lf 62129454243941) (lf 62129454243941)) (lf 3408159)) (node (node (lf 2751782949) (lf 9298086850338686091310) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 936825693675880460) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 7305739403486046912544) (lf 8389500973) (lf 8389500973)) (lf 3318163)))) (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 720652912367501324) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927727) (lf 8560181050895361425440) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 981880385338818606) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 138552290541646) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1153012773601722382) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 936849883737489464) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 963883579015348302) (lf 1677910037) (lf 1677910037)) (node (lf 1116994424494424216) (lf 9298240003512342544486) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17047437526) (lf 140749836845076) (lf 17047437526) (lf 17047437526)) (lf 1720444884832075838)) (node (node (lf 1318945) (lf 113256140750878) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1022431476971077688) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803273) (lf 6125039693076896153626) (lf 136905372803273) (lf 136905372803273)) (lf 3391797))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1144016568389681206) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 891789698207891468) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129454063665) (lf 846766896073637924) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 927820697673220230) (lf 113258757996598) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1080961229026328720) (lf 16107044960) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 1153030365788028942) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 8560181070686570725444) (lf 17114783975) (lf 17114783975))) (node (node (lf 3959676955) (lf 125353386082400) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150620029098) (lf 124805307432980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892579) (lf 5903651740395191353366) (lf 1892579) (lf 1892579)) (lf 1157564759124410608)) (node (node (lf 11476983971) (lf 112161729380396) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 124808529150032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811083) (lf 7674674281662374150170) (lf 811083) (lf 811083)) (lf 3522875))) (node (node (node (lf 204807) (lf 3473791) (lf 204807) (lf 204807)) (node (lf 130304812884133) (lf 125356808634426) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 5903633721598635327502) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014928) (lf 1153025969352065062) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10805715087) (lf 14362001413) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 139654889193596) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885015) (lf 792718200033984532) (lf 16711885015) (lf 16711885015)) (lf 141303956054201)) (node (node (lf 4093911067) (lf 1135043454599921784) (lf 4093911067) (lf 4093911067)) (node (lf 103916399665325) (lf 140752723329050) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563847118798918) (lf 8560009908611962896406) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162383)) (node (node (lf 8412526040113556504708) (lf 119858445107246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 7674485122781442850828) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 6936714450018637217824) (lf 2056363) (lf 2056363)) (lf 3293521))) (node (node (node (lf 1646745) (lf 119855827861534) (lf 1646745) (lf 1646745)) (node (lf 97318524510375) (lf 9372080998813587701818) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178595473) (lf 1153006176531857422) (lf 132505178595473) (lf 132505178595473)) (node (lf 111830139851395718072385586) (lf 882802290162434096) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 16912539772) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1035941170838765646) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332555817037) (lf 87967104499732) (lf 53332555817037) (lf 53332555817037)) (lf 2072701)) (node (node (lf 6241624085) (lf 12482723870) (lf 6241624085) (lf 6241624085)) (node (lf 69823216705567) (lf 140754333990944) (lf 69823216705567) (lf 69823216705567)) (node (lf 66528037642343) (lf 7010609507207108591638) (lf 66528037642343) (lf 66528037642343)) (lf 3326241)) (node (node (lf 3288670245) (lf 1035923578652721198) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 5903633720499123699724) (lf 13758980291) (lf 13758980291)) (node (lf 16175177933) (lf 1153022670414479392) (lf 16175177933) (lf 16175177933)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 7600977391653600460852) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114897932) (lf 747674510131773452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194343) (lf 1153035864554209312) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552868493) (lf 1116988374160179246) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 125358687682646) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14497235140) (lf 1153018271159943182) (lf 14497235140) (lf 14497235140)) (node (lf 8121147495) (lf 7969930291925018607676) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410069) (lf 1135020364855738446) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 124803965747212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555800657) (lf 1044938474622779412) (lf 53332555800657) (lf 53332555800657)) (lf 17249067247)) (node (node (lf 10625756950164884619280) (lf 125351037239326) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11953832472922519257092) (lf 1130512370738184252) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8855486620552901755048) (lf 7010483408616565243930) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522869))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 103915728511147) (lf 786486) (lf 103915728511147) (lf 103915728511147)) (node (lf 12322920481182758551622) (lf 1044912086343974924) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 141303419363561) (lf 6789194543922755797030) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1187857) (lf 131950455947318) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 126459138850916) (lf 3691421747) (lf 3691421747)) (node (lf 16577650887) (lf 972855591012335630) (lf 16577650887) (lf 16577650887)) (node (lf 66527500640313) (lf 1153049061244076102) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107389979) (lf 131950455947360) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 124808529051668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139018789) (lf 7305604289999667413014) (lf 57731139018789) (lf 57731139018789)) (lf 141304157634800)) (node (node (lf 55528894275619) (lf 11543511084) (lf 55528894275619) (lf 55528894275619)) (node (lf 7896134315035445444742) (lf 140754334384208) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 1153024869035114522) (lf 1958125) (lf 1958125)) (lf 3260743))) (node (node (node (lf 1187975) (lf 94567060045854) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 139650460008506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434513) (lf 7010438366023221690382) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445818464106941382832) (lf 1153040263003439142) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11879456909) (lf 1089632) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447603) (lf 9150512914241415659596) (lf 103916265447603) (lf 103916265447603)) (node (lf 16711884953) (lf 936833390257324052) (lf 16711884953) (lf 16711884953)) (lf 1153058410315055288)) (node (node (lf 6241345557) (lf 918828887084204062) (lf 6241345557) (lf 6241345557)) (node (lf 103916332548268) (lf 1022413883174158368) (lf 103916332548268) (lf 103916332548268)) (node (lf 131407143297191) (lf 7305658333195195957270) (lf 131407143297191) (lf 131407143297191)) (lf 3277077)) (node (node (lf 88858040197222780681601030) (lf 131953073193006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 720652908340871180) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 6789194540624220913696) (lf 7584194661) (lf 7584194661)) (lf 3227993))) (node (node (node (lf 1006739467) (lf 131950455947294) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 13690994764) (lf 105015240155279) (lf 105015240155279)) (node (lf 941365585509941392) (lf 6936696425724523053070) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023603) (lf 1153035865627951152) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 927853682484691020) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1080981565830070358) (lf 1515577) (lf 1515577)) (node (lf 6241869901) (lf 936838887815544852) (lf 6241869901) (lf 6241869901)) (lf 14020088513050675216444)) (node (node (lf 18144022454287) (lf 14362001438) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216607263) (lf 1130506871703568422) (lf 69823216607263) (lf 69823216607263)) (node (lf 108807751488355205353373736) (lf 855766398747000854) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227943)) (node (node (lf 7046832169) (lf 837768490630168628) (lf 7046832169) (lf 7046832169)) (node (lf 14698537163) (lf 5903651734897633214476) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 846764697050382368) (lf 15906676909) (lf 15906676909)) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 11745452195) (lf 9298122882434240004148) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323589) (lf 792710506405560332) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 140748226527264) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891648401540) (lf 12080701492) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524526737) (lf 14630518874) (lf 97318524526737) (lf 97318524526737)) (node (lf 1769668) (lf 7010609502809062080526) (lf 1769668) (lf 1769668)) (node (lf 8523800663) (lf 1044938474623041596) (lf 8523800663) (lf 8523800663))) (node (node (lf 5973155865) (lf 1080981567373705302) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559979) (lf 1022399588314824718) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585320401323098192) (lf 936857579513495572) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 17114783935)) (node (node (lf 1319056) (lf 1035953265466703902) (lf 1319056) (lf 1319056)) (node (lf 13758963909) (lf 936853182742134846) (lf 13758963909) (lf 13758963909)) (node (lf 909421) (lf 8560009910810986151962) (lf 909421) (lf 909421)) (lf 3227961))) (node (node (node (lf 122887) (lf 3441021) (lf 122887) (lf 122887)) (node (lf 103915460059277) (lf 17046683702) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 693632409685622798) (lf 14027448519) (lf 14027448519)) (node (lf 141303419347177) (lf 1153018272770555942) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5435957263) (lf 12483354682) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 139653278580836) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 1153049057485979662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643491687329514818043960) (lf 1153049061915164752) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 102264984453258) (lf 1117018060974129252) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860085) (lf 17181925396) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076771388835266596) (lf 6125039690877872898070) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3383707)) (node (node (lf 88255274414894044227608580) (lf 138550008840236) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466157489704943750) (lf 127558583386204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941675) (lf 936833391063072794) (lf 1941675) (lf 1941675)) (lf 3457357))) (node (node (node (lf 1187973) (lf 102263641554974) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488437388) (lf 8855401027962940342330) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 1153003977508569102) (lf 62128917192777) (lf 62128917192777)) (node (lf 958547) (lf 828759094633889840) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 15435874309) (lf 14027202705) (lf 14027202705)) (node (lf 846777897163571364) (lf 9298140910026889052236) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12765696388745191374874) (lf 738678302235164692) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1024123)) (node (node (lf 2214764557) (lf 12080021534) (lf 2214764557) (lf 2214764557)) (node (lf 1135011022429913260) (lf 1022424878290599968) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8781695141208057757862) (lf 6936768487716607623190) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3293463)) (node (node (lf 1035920284480454790) (lf 7600977388355065577518) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 846753699786293260) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 7969786161343779700768) (lf 8389501029) (lf 8389501029)) (lf 3440987))) (node (node (node (lf 11476770955) (lf 139647037456414) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 138552156323916) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 720654011879129102) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 7674692312553558081592) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 112159246516300) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511308765289616048152) (lf 1144034160576036954) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389402717) (lf 846773490995822612) (lf 8389402717) (lf 8389402717)) (lf 140754468946156)) (node (node (lf 34636831121423) (lf 15435874334) (lf 34636831121423) (lf 34636831121423)) (node (lf 17047216314) (lf 124805710577702) (lf 17047216314) (lf 17047216314)) (node (lf 136905372803303) (lf 891795195766030358) (lf 136905372803303) (lf 136905372803303)) (lf 3522861)) (node (node (lf 12416524455) (lf 837768493180338228) (lf 12416524455) (lf 12416524455)) (node (lf 8043708269824413548682) (lf 8559982881516640485388) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9298240007367613317292) (lf 855771896305139744) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3359079))))) (node (node (node (node (node (lf 548869) (lf 3211625) (lf 548869) (lf 548869)) (node (lf 12416589993) (lf 119858847760436) (lf 12416589993) (lf 12416589993)) (node (lf 59929625468997) (lf 7305631306099873546252) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584210991) (lf 8560172043696106668064) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476885643) (lf 1144008872412823596) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 125358150811726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728659) (lf 7305658328797149446158) (lf 1728659) (lf 1728659)) (node (lf 8121131109) (lf 8560172056890246201400) (lf 8121131109) (lf 8121131109))) (node (node (lf 117657945956486) (lf 1117004866834595916) (lf 117657945956486) (lf 117657945956486)) (node (lf 136351858458776) (lf 1080990361923141728) (lf 136351858458776) (lf 136351858458776)) (node (lf 17114521807) (lf 972878680487821332) (lf 17114521807) (lf 17114521807)) (lf 1720444884832141422)) (node (node (lf 10551681742394114621454) (lf 927853678659469342) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 13356277955) (lf 140754334122032) (lf 13356277955) (lf 13356277955)) (node (lf 132506789388457) (lf 1044917583902113814) (lf 132506789388457) (lf 132506789388457)) (lf 3244337))) (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 9372080995515052818484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936861435992506508) (lf 846753701934104588) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040714415) (lf 828752497564123172) (lf 16040714415) (lf 16040714415))) (node (node (lf 81605370723245044590043142) (lf 102263641554998) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 797232803100295312) (lf 139652607492186) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384967) (lf 7674728318260832927758) (lf 14564384967) (lf 14564384967)) (node (lf 17114800375) (lf 1153035866567475262) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563942553) (lf 1080983766396960858) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276715) (lf 140754333843470) (lf 105015911276715) (lf 105015911276715)) (node (lf 827491) (lf 127550328897556) (lf 827491) (lf 827491)) (lf 141304358969585)) (node (node (lf 11208532131) (lf 98967589650476) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 124807858061382) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 7674638252865355120666) (lf 909411) (lf 909411)) (lf 3440955))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 130304812916909) (lf 117660227125306) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893165199) (lf 78071499751438) (lf 13893165199) (lf 13893165199)) (node (lf 141303419314353) (lf 7010609516003201613862) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5436088337) (lf 13691314252) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 138554572243056) (lf 1482805) (lf 1482805)) (node (lf 103972048137830297584074776) (lf 82469546278932) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 136905775325369)) (node (node (lf 981886983751221386) (lf 1144040758250029158) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570810925) (lf 1022405086678351898) (lf 68723570810925) (lf 68723570810925)) (node (lf 1062975421309026468) (lf 7305631311597431685142) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3293449)) (node (node (lf 6641602578041397330052) (lf 112161863598126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 639588114242846732) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 1153049058291286042) (lf 1859787) (lf 1859787)) (lf 3457359))) (node (node (node (lf 1384593) (lf 112159246352414) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 1144016568389992506) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595533) (lf 7305604285601620901902) (lf 132505178595533) (lf 132505178595533)) (node (lf 811091) (lf 855780692398161968) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 16643981317) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 981897974907617358) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698569883) (lf 891800691847462932) (lf 14698569883) (lf 14698569883)) (lf 2089211)) (node (node (lf 6241624097) (lf 6442893342) (lf 6241624097) (lf 6241624097)) (node (lf 69823216705591) (lf 137999447457824) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500755045) (lf 7674674279463350894614) (lf 66527500755045) (lf 66527500755045)) (lf 3490079)) (node (node (lf 3288670247) (lf 9298122879135705120814) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 76971988123660) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 7674674284960909033504) (lf 7315497005) (lf 7315497005)) (lf 3375457)))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 131953475846196) (lf 3154485291) (lf 3154485291)) (node (lf 100344827885064449117683724) (lf 8560009903114404757516) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735119) (lf 1153030366995988512) (lf 8523735119) (lf 8523735119))) (node (node (lf 5167751181) (lf 95666572099630) (lf 5167751181) (lf 5167751181)) (node (lf 62125695688749) (lf 139651802185806) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 7010555459613533536270) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 1153035866164822072) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797335) (lf 113258758144078) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 124803965157388) (lf 1531963) (lf 1531963)) (node (lf 17047437518) (lf 855787287454646292) (lf 17047437518) (lf 17047437518)) (lf 14093884496544902529086)) (node (node (lf 6509830175) (lf 117654187327518) (lf 6509830175) (lf 6509830175)) (node (lf 14161633475) (lf 124806918537272) (lf 14161633475) (lf 14161633475)) (node (lf 136905372803241) (lf 6493974574551758274586) (lf 136905372803241) (lf 136905372803241)) (lf 3424565))) (node (node (node (lf 106501) (lf 3473785) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651596) (lf 13690830902) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062963875027648652) (lf 936825694481678348) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312605488510992464) (lf 1153030367264423972) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842263877932630150) (lf 119855827861558) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1080961229026295952) (lf 16643981408) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134471) (lf 7969930266636251168782) (lf 14430134471) (lf 14430134471)) (node (lf 17114783959) (lf 1153030369411907652) (lf 17114783959) (lf 17114783959))) (node (node (lf 6107160603) (lf 126452763508832) (lf 6107160603) (lf 6107160603)) (node (lf 9224227824150620029082) (lf 124806381305876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859779) (lf 6493947550754970746902) (lf 1859779) (lf 1859779)) (lf 141304291885304)) (node (node (lf 12013854883) (lf 113261241024556) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 138002668683344) (lf 118211393151171) (lf 118211393151171)) (node (lf 811051) (lf 828747000005984282) (lf 811051) (lf 811051)) (lf 3350935))) (node (node (node (lf 335879) (lf 3506559) (lf 335879) (lf 335879)) (node (lf 130303739076749) (lf 131953878499386) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 6124994650483552600078) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818464107210014896) (lf 1153030367398641702) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11879456911) (lf 14630469637) (lf 11879456911) (lf 11879456911)) (node (lf 33538661720085) (lf 7896134317226884448332) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384921) (lf 828746997589819412) (lf 14564384921) (lf 14564384921)) (lf 136904835801273)) (node (node (lf 6241394715) (lf 1144052852877934716) (lf 6241394715) (lf 6241394715)) (node (lf 139100906021045) (lf 140754333941786) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798886) (lf 1153009475603660822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244303)) (node (node (lf 8412526040113757855876) (lf 11677728814) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 639588119074684940) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 7674584212968361459744) (lf 1663147) (lf 1663147)) (lf 3342673))) (node (node (node (lf 1646761) (lf 9060483102) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 113263388508236) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579145) (lf 6125039686479826386958) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056439) (lf 7969930285327948841008) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 17046683653) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 1080977167783559246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057755) (lf 1044923081459761172) (lf 68725987057755) (lf 68725987057755)) (lf 68727329366109)) (node (node (lf 6241624077) (lf 102261024309278) (lf 6241624077) (lf 6241624077)) (node (lf 34638307647519) (lf 124805576359972) (lf 34638307647519) (lf 34638307647519)) (node (lf 66528037642341) (lf 7674692293861860409366) (lf 66528037642341) (lf 66528037642341)) (lf 3178789)) (node (node (lf 3825541157) (lf 1080959575597514798) (lf 3825541157) (lf 3825541157)) (node (lf 14698520779) (lf 6936651388628737638412) (lf 14698520779) (lf 14698520779)) (node (lf 16175177901) (lf 7010609512704666730528) (lf 16175177901) (lf 16175177901)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 918833286473154612) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 6936768482219049484300) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114734831) (lf 972865486616985632) (lf 17114734831) (lf 17114734831))) (node (node (lf 774698310208405636) (lf 1135002772669693998) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124826914795126800) (lf 131955757547606) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1769682) (lf 7010591488410552565774) (lf 1769682) (lf 1769682)) (node (lf 8121147479) (lf 936852082760745020) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893717) (lf 1144027564110495822) (lf 5972893717) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 1044959917515800588) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555800609) (lf 140750105313300) (lf 53332555800609) (lf 53332555800609)) (lf 141304358887615)) (node (node (lf 10805772432) (lf 131948912312350) (lf 10805772432) (lf 10805772432)) (node (lf 13758931139) (lf 124807186972732) (lf 13758931139) (lf 13758931139)) (node (lf 9150634525732254580904) (lf 7305631313796454940698) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424567))) (node (node (node (lf 1155205) (lf 3375485) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 16107044918) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920481182758551566) (lf 140746884349964) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419363537) (lf 6936768496512700645414) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1140973581) (lf 138547525812278) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 131956697071716) (lf 3959857203) (lf 3959857203)) (node (lf 14430036119) (lf 1153040261392826382) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466164312) (lf 1153040265822011472) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738740763) (lf 139647037456480) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 15234465812) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280644) (lf 7674539171474529533974) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195139)) (node (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 124809066020952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 7674701303260138422298) (lf 1941731) (lf 1941731)) (lf 3342663))) (node (node (node (lf 1253511) (lf 95666571690014) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 7600977394952135344186) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 7305586271203111387150) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445818463007429755056) (lf 1044926379995136038) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14026940557) (lf 786439) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 9371873843126332932172) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117012018962432152) (lf 84668569567252) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1121531562716496056)) (node (node (lf 4093861901) (lf 95661135872030) (lf 4093861901) (lf 4093861901)) (node (lf 1135011022429913260) (lf 1022418281220735008) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 135805189808295) (lf 7674593214670058078230) (lf 135805189808295) (lf 135805189808295)) (lf 3293461)) (node (node (lf 88859811120685952352403462) (lf 136351119769646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399365) (lf 738667307118788620) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 6936768493214165762080) (lf 8389533805) (lf 8389533805)) (lf 3277145))) (node (node (node (lf 1812062219) (lf 136348502523934) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221903) (lf 125358016593996) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080978823360118928) (lf 7010483402019495477262) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056419) (lf 972874282710007856) (lf 2056419) (lf 2056419))) (node (node (lf 47832447049751) (lf 963882479503720524) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524279136309) (lf 9372026971011221946454) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369947) (lf 91265639432212) (lf 8389369947) (lf 8389369947)) (lf 14020088513050138345532)) (node (node (lf 34636831121435) (lf 14630469662) (lf 34636831121435) (lf 34636831121435)) (node (lf 140200551866543) (lf 1130507971215212582) (lf 140200551866543) (lf 140200551866543)) (node (lf 132506789404901) (lf 8560145016600784257046) (lf 132506789404901) (lf 132506789404901)) (lf 3260711)) (node (node (lf 7046897705) (lf 12080037940) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 6936669403027247153164) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 8560136014899087638560) (lf 16980484301) (lf 16980484301)) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3424627) (lf 1597575) (lf 1597575)) (node (lf 12550791339) (lf 9298140896832749518900) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 1153018271025725452) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 1153049058693939232) (lf 16040911055) (lf 16040911055))) (node (node (lf 43433863667727) (lf 918833289090400308) (lf 43433863667727) (lf 43433863667727)) (node (lf 132503030849709) (lf 125358956118106) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 846754801445732366) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 140750105575484) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780631) (lf 1135024762902249558) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 1022405085873045518) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401323098144) (lf 108857825738772) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 17114718399)) (node (node (lf 10805772432) (lf 1117018059967332382) (lf 10805772432) (lf 10805772432)) (node (lf 125907840344261) (lf 140754334236734) (lf 125907840344261) (lf 125907840344261)) (node (lf 893027) (lf 1153009475872096282) (lf 893027) (lf 893027)) (lf 3277113))) (node (node (node (lf 188423) (lf 3473789) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 126450683084854) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 720654007852498958) (lf 16040730831) (lf 16040730831)) (node (lf 141303419347153) (lf 6936804525309719674918) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2214731789) (lf 918836587625283642) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 131956831289446) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 693636807732150292) (lf 1777753) (lf 1777753)) (node (lf 141303956300009) (lf 140751984623704) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 119857170497674) (lf 1135032459483644004) (lf 119857170497674) (lf 119857170497674)) (node (lf 4094124077) (lf 1022405086409916438) (lf 4094124077) (lf 4094124077)) (node (lf 130307766132933) (lf 6493974572352735019030) (lf 130307766132933) (lf 130307766132933)) (lf 3178761)) (node (node (lf 99517413499043) (lf 139649520484396) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899528773) (lf 17181728860) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 1153035864151556122) (lf 1958115) (lf 1958115)) (lf 3490125))) (node (node (node (lf 1253509) (lf 245765) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 981886979791339578) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 5903651735997144842254) (lf 62128917192721) (lf 62128917192721)) (node (lf 958515) (lf 8560118009296671146032) (lf 958515) (lf 958515))) (node (node (lf 7674638256168252850316) (lf 15436144742) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103366442524850) (lf 1026932871938179148) (lf 103366442524850) (lf 103366442524850)) (node (lf 12765696388745191309338) (lf 792721498568917012) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1040507)) (node (node (lf 4093911061) (lf 442398) (lf 4093911061) (lf 4093911061)) (node (lf 138551150149804) (lf 1022425977802244128) (lf 138551150149804) (lf 138551150149804)) (node (lf 9076843046387410583718) (lf 7010555464011580047382) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375389)) (node (node (lf 1035923583082487942) (lf 918829987938271278) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638077641) (lf 855760899175251980) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 792721501521838112) (lf 7315693645) (lf 7315693645)) (lf 3473755))) (node (node (node (lf 13624254603) (lf 11543085061) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 139651667968076) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 8560009904213916385294) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 846777891189915704) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279848181766) (lf 1026932874152804428) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136901614280873) (lf 9298185953719744233562) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389369933) (lf 96763197653012) (lf 8389369933) (lf 8389369933)) (lf 1153060609606910140)) (node (node (lf 17044242358287) (lf 16107044894) (lf 17044242358287) (lf 17044242358287)) (node (lf 139650796044462) (lf 140754334040102) (lf 139650796044462) (lf 139650796044462)) (node (lf 132506789404873) (lf 936831192039817238) (lf 132506789404873) (lf 132506789404873)) (lf 3457327)) (node (node (lf 15637749927) (lf 9371783757939645825076) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 6493974566855176880140) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1153025968949411872) (lf 1957999) (lf 1957999)) (lf 3408231))))) (node (node (node (node (node (lf 155655) (lf 3228009) (lf 155655) (lf 155655)) (node (lf 15637815465) (lf 12080382004) (lf 15637815465) (lf 15637815465)) (node (lf 51132458639373) (lf 7674566187574735667212) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735143) (lf 7674737335355692335136) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624369291) (lf 95666571755566) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 131955220676686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 7674593210272011567118) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 7674737348549831868472) (lf 8121131061) (lf 8121131061))) (node (node (lf 117657878806662) (lf 1135019265344110668) (lf 117657878806662) (lf 117657878806662)) (node (lf 1116994424494424216) (lf 1144046255204073568) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 139652608213198) (lf 101161244229652) (lf 139652608213198) (lf 139652608213198)) (lf 14093884496544902529086)) (node (node (lf 10551816850933027127318) (lf 112156629106718) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 13624713411) (lf 1022420481854636088) (lf 13624713411) (lf 13624713411)) (node (lf 136904835899593) (lf 140747555438614) (lf 136904835899593) (lf 136904835899593)) (lf 3309873))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 12482723894) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 8560136003903971360780) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9372026984762097385646) (lf 7010609514903689986084) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 96216999387275) (lf 1105974) (lf 96216999387275) (lf 96216999387275)) (node (lf 1080961229026328744) (lf 15301640288) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16577667287) (lf 7674737325460087685134) (lf 16577667287) (lf 16577667287)) (node (lf 16712130791) (lf 1153040264614051902) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139161) (lf 1117012563415990362) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 124804636262420) (lf 105015911276699) (lf 105015911276699)) (node (lf 843875) (lf 17180622868) (lf 843875) (lf 843875)) (lf 141304224751857)) (node (node (lf 11476967587) (lf 11543167020) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 140754334302278) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 792718202986954778) (lf 909387) (lf 909387)) (lf 3473723))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 119859250413626) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714383) (lf 140747017977870) (lf 16040714383) (lf 16040714383)) (node (lf 132506789224625) (lf 7674701309857208188966) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436219409) (lf 13825064965) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 139654083887216) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691900407449987383320) (lf 140747554865172) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 141303956185305)) (node (node (lf 2214813717) (lf 1135039056553410672) (lf 2214813717) (lf 2214813717)) (node (lf 8389107765) (lf 124804905271322) (lf 8389107765) (lf 8389107765)) (node (lf 1892455) (lf 7674566193072293806102) (lf 1892455) (lf 1892455)) (lf 3326217)) (node (node (lf 8412490009117514285188) (lf 113261375242286) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 5903597691702104670220) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 6493992592248802672672) (lf 1859755) (lf 1859755)) (lf 3490127))) (node (node (node (lf 1646737) (lf 113258757996574) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 9298185936127558189114) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858316945) (lf 7674539167076483022862) (lf 114912858316945) (lf 114912858316945)) (node (lf 811059) (lf 1153025970023153712) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 16644104312) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 9298140911126400680014) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698504347) (lf 936836688792256532) (lf 14698504347) (lf 14698504347)) (lf 2056411)) (node (node (lf 4093812749) (lf 125351036895262) (lf 4093812749) (lf 4093812749)) (node (lf 34638576082975) (lf 1044959918857977888) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731273498697) (lf 828744800982728726) (lf 57731273498697) (lf 57731273498697)) (lf 3522847)) (node (node (lf 3825541159) (lf 9298140893534214635566) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 1044912086343385100) (lf 6107553867) (lf 6107553867)) (node (lf 16175177957) (lf 7969822190140798730272) (lf 16175177957) (lf 16175177957)) (lf 3408225)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 138550545711156) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947084) (lf 1153009474932572172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 936836689597956128) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017446539126980612) (lf 1026916381612605486) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688745) (lf 119861129461846) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569875) (lf 7674638246268285353998) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 972878680756518968) (lf 2023543) (lf 2023543))) (node (node (lf 3825410071) (lf 1026933973798649934) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 1022405085738827788) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17047404750) (lf 936852081955274772) (lf 17047404750) (lf 17047404750)) (lf 17249067255)) (node (node (lf 6509830169) (lf 119853210615838) (lf 6509830169) (lf 6509830169)) (node (lf 8338874188302428700867) (lf 1044959920468590648) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9150666052579048063176) (lf 6789122479731647971354) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473717))) (node (node (node (lf 172037) (lf 3539321) (lf 172037) (lf 172037)) (node (lf 90673421238057828838834188) (lf 13825065014) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 8560226075896518934540) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992432) (lf 8560226089090658467876) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 927837190414786694) (lf 9060483126) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1080961228892078224) (lf 16912449632) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134423) (lf 936826793993306126) (lf 14430134423) (lf 14430134423)) (node (lf 16577781975) (lf 1044943972181180486) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959644179) (lf 126452897726560) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 124807186710548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859747) (lf 6936669408524805292054) (lf 1859747) (lf 1859747)) (lf 141304291885296)) (node (node (lf 8338730055520019054755) (lf 117659287601196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 1044959922079203408) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 7010609509406131847194) (lf 614443) (lf 614443)) (lf 3547567))) (node (node (node (lf 598023) (lf 3539327) (lf 598023) (lf 598023)) (node (lf 130304812884109) (lf 136351925076026) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434573) (lf 6493929531958414721038) (lf 62127843434573) (lf 62127843434573)) (node (lf 8892402629997261095088) (lf 936839988132839462) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14026940559) (lf 14630821978) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 927853679867445324) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136903762043033) (lf 846761396367736852) (lf 136903762043033) (lf 136903762043033)) (lf 1153058410315186392)) (node (node (lf 1812111373) (lf 783720896249823262) (lf 1812111373) (lf 1812111373)) (node (lf 139100906021037) (lf 1022407286104293408) (lf 139100906021037) (lf 139100906021037)) (node (lf 135805324288167) (lf 6936714444521079078934) (lf 135805324288167) (lf 135805324288167)) (lf 3195157)) (node (node (lf 56628003282983) (lf 125356003328046) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399367) (lf 675616911396077580) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 7674593220167616217120) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424599))) (node (node (node (lf 7379454317793767374980) (lf 125353386082334) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 117661435084876) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178579089) (lf 6493974567954688507918) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 936845485690978352) (lf 2023651) (lf 2023651))) (node (node (lf 945853788618670227) (lf 17046741118) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93696104730989123407855638) (lf 1135020364117311566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321755) (lf 140748226035732) (lf 6510321755) (lf 6510321755)) (lf 14020088513050675347548)) (node (node (lf 10478164998020239933452) (lf 13690830878) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 69823216672815) (lf 1044959919126413348) (lf 69823216672815) (lf 69823216672815)) (node (lf 108807456308923179341512744) (lf 846759199492243478) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195173)) (node (node (lf 7046766629) (lf 1135002771931267118) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 7674521151578461880332) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 7674692299359418548256) (lf 16980484325) (lf 16980484325)) (lf 3375461)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 927840485727911988) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 7231916387398939181068) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194319) (lf 1153040262600785952) (lf 16175194319) (lf 16175194319))) (node (node (lf 918813498284261508) (lf 1144009971924451374) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11216124826914795094032) (lf 138552827412566) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14497235140) (lf 7674674275065304383502) (lf 14497235140) (lf 14497235140)) (node (lf 8121147447) (lf 1153035866433257532) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825475609) (lf 117656804655190) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 140754333827084) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555735073) (lf 104459779162132) (lf 53332555735073) (lf 53332555735073)) (lf 17249067199)) (node (node (lf 10805772432) (lf 138546787385374) (lf 10805772432) (lf 10805772432)) (node (lf 125907840311491) (lf 1130531062436134972) (lf 125907840311491) (lf 125907840311491)) (node (lf 9150666052579047833768) (lf 7674566195271317061658) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473719))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (node (lf 103915460059301) (lf 16643981366) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920481182758518798) (lf 1153049057351761932) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 141303419363505) (lf 792724800056721446) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214731791) (lf 139647037456438) (lf 2214731791) (lf 2214731791)) (node (lf 3959873587) (lf 136354743648356) (lf 3959873587) (lf 3959873587)) (node (lf 16577650839) (lf 1044913185855602702) (lf 16577650839) (lf 16577650839)) (node (lf 13872496543863466164280) (lf 1044949469739319376) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 120409073868947) (lf 1035953267681312868) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064504365) (lf 127558583386132) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280612) (lf 693636812161368086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3416479)) (node (node (lf 88253503491431971867082756) (lf 131952938975276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 138003205554264) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 855768597770256410) (lf 2056429) (lf 2056429)) (lf 3375437))) (node (node (node (lf 1384583) (lf 98965106622494) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486540) (lf 918836585008037946) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192781) (lf 7674521152677973508110) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 6936804530807277813808) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 1106016) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995749) (lf 8855401037858544992332) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794139) (lf 1044919782924828692) (lf 1794139) (lf 1794139)) (lf 1153058409375531192)) (node (node (lf 6241345549) (lf 11677319198) (lf 6241345549) (lf 6241345549)) (node (lf 138551150198964) (lf 1022420480244023328) (lf 138551150198964) (lf 138551150198964)) (node (lf 9076870068535266394310) (lf 747680007689912342) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227927)) (node (node (lf 783718705347707014) (lf 138550143057966) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270277) (lf 792710503452540940) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 7010555469509138186272) (lf 7584194637) (lf 7584194637)) (lf 3359067))) (node (node (node (lf 9597722763) (lf 138547525812254) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904807) (lf 126457528238156) (lf 105015105904807) (lf 105015105904807)) (node (lf 1080978823360086160) (lf 7305631307199385174030) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056403) (lf 140749300269104) (lf 2056403) (lf 2056403))) (node (node (lf 84022336846697872777953286) (lf 981896878013235276) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11511025036863824265240) (lf 1026940568519573594) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725987057741) (lf 140748628738068) (lf 68725987057741) (lf 68725987057741)) (lf 114852565098911132447113276)) (node (node (lf 18144022421519) (lf 786462) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819316910) (lf 1022425978204897318) (lf 12819316910) (lf 12819316910)) (node (lf 136904835916005) (lf 1153025968278323222) (lf 136904835916005) (lf 136904835916005)) (lf 3326247)) (node (node (lf 11342766245) (lf 1144013269854765108) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 7674539165976971395084) (lf 14698504387) (lf 14698504387)) (node (lf 16980484269) (lf 1153024869437767712) (lf 16980484269) (lf 16980484269)) (lf 3506533)))) (node (node (node (node (lf 1204363) (lf 3506547) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 1080962874132398132) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 7674674273965792755724) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 6936768495413189017636) (lf 16040911023) (lf 16040911023))) (node (node (lf 81604190059559036492267526) (lf 927840488345157684) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 132503030849681) (lf 131956025983066) (lf 132503030849681) (lf 132503030849681)) (node (lf 48934106488855) (lf 7674701296663068655630) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 891817185998585918) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 1026940570734198874) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648939) (lf 936826794463068174) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585320401323032608) (lf 114355383959572) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 9445881521099734106302)) (node (node (lf 10805772432) (lf 1117019159478976542) (lf 10805772432) (lf 10805772432)) (node (lf 15369576645) (lf 1044959921273897028) (lf 15369576645) (lf 15369576645)) (node (lf 1007725) (lf 6789140494130157486106) (lf 1007725) (lf 1007725)) (lf 3309881))) (node (node (node (lf 319495) (lf 3506557) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 139646433230902) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448463) (lf 828740400520003598) (lf 14027448463) (lf 14027448463)) (node (lf 141303419347121) (lf 7674674288259443916838) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3288473613) (lf 927843786880041018) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 136354877866086) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 720658405899026452) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956299993) (lf 140753058463836) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 119859250946194) (lf 1144039658738401380) (lf 119859250946194) (lf 119859250946194)) (node (lf 68723570860077) (lf 1022431474689376278) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108474179749) (lf 6789122477532624715798) (lf 128108474179749) (lf 128108474179749)) (lf 3211529)) (node (node (lf 125905692565667) (lf 98967723868206) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416071) (lf 17181925468) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 972862188082102298) (lf 2056431) (lf 2056431)) (lf 3359055))) (node (node (node (lf 1384581) (lf 1089566) (lf 1384581) (lf 1384581)) (node (lf 26941189349391) (lf 1026922976333529146) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553901283135817486237712) (lf 6493947546356924235790) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 7010609521500759752752) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 16107044869) (lf 1204243) (lf 1204243)) (node (lf 101167217918116) (lf 1135019264605683788) (lf 101167217918116) (lf 101167217918116)) (node (lf 104576584816600607743361050) (lf 828750296124751892) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1007707)) (node (node (lf 6241394709) (lf 112155286749214) (lf 6241394709) (lf 6241394709)) (node (lf 1564735) (lf 1022431475360464928) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 7674638250666331865110) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490077)) (node (node (lf 1035923583015338118) (lf 9298077843139431333934) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 882782497342128140) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 1153018272367902752) (lf 7315693613) (lf 7315693613)) (lf 3490139))) (node (node (node (lf 10403045515) (lf 11543085063) (lf 10403045515) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 117661569302606) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761491) (lf 1153009475066789902) (lf 1761491) (lf 1761491)) (node (lf 1728691) (lf 7674701319752812838968) (lf 1728691) (lf 1728691))) (node (node (lf 83573018345606) (lf 1026932874287022156) (lf 83573018345606) (lf 83573018345606)) (node (lf 136901614280857) (lf 1035953265466703968) (lf 136901614280857) (lf 136901614280857)) (node (lf 14698602703) (lf 140749299908628) (lf 14698602703) (lf 14698602703)) (lf 140754468946108)) (node (node (lf 34636696870935) (lf 16643981342) (lf 34636696870935) (lf 34636696870935)) (node (lf 17047216302) (lf 1022431476434206768) (lf 17047216302) (lf 17047216302)) (node (lf 132506789404841) (lf 1153035863883120662) (lf 132506789404841) (lf 132506789404841)) (lf 3506479)) (node (node (lf 11879653541) (lf 112162266251316) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 6789122472035066576908) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 7305793446681575456800) (lf 7584211047) (lf 7584211047)) (lf 3424615))))) (node (node (node (node (node (lf 155659) (lf 3260777) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 125356405981236) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947140) (lf 7969714092754625363980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927759) (lf 891800693324169248) (lf 7449927759) (lf 7449927759))) (node (node (lf 7453250302387237781643) (lf 11678048302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 136353267253326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 747675609643401230) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 891813887463702584) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 1144026464598868044) (lf 1253401) (lf 1253401)) (node (lf 136351858360472) (lf 9298240002412830916708) (lf 136351858360472) (lf 136351858360472)) (node (lf 14631485646) (lf 1044936275599491092) (lf 14631485646) (lf 14631485646)) (lf 1720444884832141374)) (node (node (lf 10551816850933027127310) (lf 1135019264605519902) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 13624729795) (lf 1130506872911527992) (lf 13624729795) (lf 13624729795)) (node (lf 136904835899561) (lf 1153049058022850582) (lf 136904835899561) (lf 136904835899561)) (lf 3375413))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 33538393350181) (lf 102261024309302) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062963875027697804) (lf 855760901188861964) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1974385) (lf 7674692301558441803812) (lf 1974385) (lf 1974385))) (node (node (lf 783705509597364358) (lf 112159246352438) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8855234388183685070992) (lf 15435874400) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564384919) (lf 891790797719519246) (lf 14564384919) (lf 14564384919)) (node (lf 16712130775) (lf 140750239793214) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 125353251864672) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 124804904730644) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 140753058463764) (lf 1876195) (lf 1876195)) (lf 1157564759124410608)) (node (node (lf 12013838499) (lf 102266124582956) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 1022435876628267088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 1153018271965249562) (lf 909355) (lf 909355)) (lf 3506491))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 12483035194) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781587041621250719886) (lf 5682272792713718054926) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419117745) (lf 855775194840023078) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9731956877) (lf 13825531982) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 139654620758136) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564384969) (lf 720660604922314772) (lf 14564384969) (lf 14564384969)) (lf 141303956185273)) (node (node (lf 2214813709) (lf 1144046255808168048) (lf 2214813709) (lf 2214813709)) (node (lf 8389107757) (lf 137999044804634) (lf 8389107757) (lf 8389107757)) (node (lf 57731273252903) (lf 720658409925640214) (lf 57731273252903) (lf 57731273252903)) (lf 3195149)) (node (node (lf 8412526037914533249156) (lf 117659421818926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 6493893502061884063756) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 6789140497428692369440) (lf 2056395) (lf 2056395)) (lf 3244369))) (node (node (node (lf 1384601) (lf 117656804573214) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 9372026955618059157562) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178595529) (lf 693632414114856974) (lf 132505178595529) (lf 132505178595529)) (node (lf 679987) (lf 7674728336952530599984) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 16912449541) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 1026933971449806926) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020317460381850) (lf 972865486348091412) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2056379)) (node (node (lf 6241296397) (lf 126450682740766) (lf 6241296397) (lf 6241296397)) (node (lf 69823216705583) (lf 140752723378208) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273498665) (lf 1153022669743390742) (lf 57731273498665) (lf 57731273498665)) (lf 3178785)) (node (node (lf 7046766631) (lf 1026916379263762478) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 140746883760140) (lf 13893214411) (lf 13893214411)) (node (lf 16980517101) (lf 828750298540867616) (lf 16980517101) (lf 16980517101)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 139650057355316) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939107644646129676) (lf 7674584201973245181964) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449731119) (lf 8560226086891635212320) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552835723) (lf 1080959577141149742) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695688721) (lf 14362083414) (lf 62125695688721) (lf 62125695688721)) (node (lf 14564352197) (lf 792711605917188110) (lf 14564352197) (lf 14564352197)) (node (lf 8523817079) (lf 855787289467928636) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797333) (lf 1117005966346223694) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 1022413881831981068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139652608213198) (lf 103360267517972) (lf 139652608213198) (lf 139652608213198)) (lf 141304358953151)) (node (node (lf 6509830161) (lf 1135026961187029022) (lf 6509830161) (lf 6509830161)) (node (lf 1613893) (lf 140754334187576) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063144) (lf 6936696432321592819738) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506485))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 97318390292645) (lf 14630469686) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 1153035863212032012) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 1153035864822644772) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 927837190347636870) (lf 125353386082358) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1466419) (lf 17046683744) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1153035863346249742) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 140750776664134) (lf 2039929) (lf 2039929))) (node (node (lf 3959644171) (lf 131950321729632) (lf 3959644171) (lf 3959644171)) (node (lf 9224218816401005428890) (lf 124807857881108) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 7010456384819777716246) (lf 1876069) (lf 1876069)) (lf 141304291852528)) (node (node (lf 1351717) (lf 119858310889516) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 140752723771472) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 846761398515499034) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342661))) (node (node (node (lf 79791760605869320014184452) (lf 1105925) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6936768500368374268044) (lf 138550948364346) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192783) (lf 6936651389728249266190) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818464107209818288) (lf 972868785151868966) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805715085) (lf 786437) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 8412643151291691417676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711885001) (lf 855768595756695572) (lf 16711885001) (lf 16711885001)) (lf 1153058410315186360)) (node (node (lf 4093861909) (lf 11543085086) (lf 4093861909) (lf 4093861909)) (node (lf 139100905971885) (lf 1022408385615937568) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108608413863) (lf 6936723451720333836310) (lf 128108608413863) (lf 128108608413863)) (lf 3227925)) (node (node (lf 56628540203047) (lf 126455514972206) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 693631310173995020) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 747685505248051232) (lf 1941613) (lf 1941613)) (lf 3211609))) (node (node (node (lf 1138699) (lf 126452897726494) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 119860458373196) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080978823360118984) (lf 6789122473134578204686) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023635) (lf 8560226095687728234544) (lf 2023635) (lf 2023635))) (node (node (lf 10182836929063844724740) (lf 17046757502) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730988573316399126) (lf 1144027563506270286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605901) (lf 828752495148040212) (lf 68725718605901) (lf 68725718605901)) (lf 14020088513050675347516)) (node (node (lf 18144022454295) (lf 13825064990) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216672799) (lf 140754334023716) (lf 69823216672799) (lf 69823216672799)) (node (lf 108807751456828358694338600) (lf 7674701301061115166742) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162407)) (node (node (lf 3825606697) (lf 9298194936729743179822) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 675616916093714444) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 7969840204539308245024) (lf 15906676941) (lf 15906676941)) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 9298086853637220974644) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 7674638245168773726220) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194287) (lf 1044923081460252704) (lf 16175194287) (lf 16175194287))) (node (node (lf 918828891447050372) (lf 12080021509) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11216124826914660876304) (lf 139652339056726) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1720516) (lf 1153022669206519822) (lf 1720516) (lf 1720516)) (node (lf 8523800679) (lf 972880879779774524) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959257) (lf 1026938371845161046) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559987) (lf 124804099375118) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332287299617) (lf 107758314094612) (lf 53332287299617) (lf 53332287299617)) (lf 17114783983)) (node (node (lf 1319064) (lf 139646433230878) (lf 1319064) (lf 1319064)) (node (lf 15369543875) (lf 140754334220348) (lf 15369543875) (lf 15369543875)) (node (lf 9150666052578913616040) (lf 720660608948895770) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211577))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 95119232770189) (lf 16912449590) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 675618010907705358) (lf 14027448523) (lf 14027448523)) (node (lf 132507191877809) (lf 8560081975002093977638) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473615) (lf 12482723845) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 138553766936676) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 140747018567694) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466033208) (lf 140751447752784) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 120409073868939) (lf 1080989263955099748) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124085) (lf 17181728788) (lf 4094124085) (lf 4094124085)) (node (lf 107598382910851810972958756) (lf 1153006177068728342) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3514795)) (node (node (lf 88255274414891845003001860) (lf 136350985551916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 140754334449752) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 1153025968546758682) (lf 1941707) (lf 1941707)) (lf 3440973))) (node (node (node (lf 1646727) (lf 9060139038) (lf 1646727) (lf 1646727)) (node (lf 8707709974640019669132) (lf 927843784262795322) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418129) (lf 675618015605342222) (lf 62127843418129) (lf 62127843418129)) (node (lf 958563) (lf 7231952435987167510576) (lf 958563) (lf 958563))) (node (node (lf 14027071633) (lf 15301640197) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447589) (lf 8412697194487219961932) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696388745191374922) (lf 140747823333396) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 2056315)) (node (node (lf 6241624091) (lf 95663954444318) (lf 6241624091) (lf 6241624091)) (node (lf 138551150198956) (lf 1022421579755667488) (lf 138551150198956) (lf 138551150198956)) (node (lf 9076870068535266394278) (lf 1153012774138593302) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277079)) (node (node (lf 8486285992611741450374) (lf 139649654702126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 828739301008375820) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 7674638256163890004000) (lf 7584194605) (lf 7584194605)) (lf 3391835))) (node (node (node (lf 10403029131) (lf 139646903238686) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 131955086458956) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080978823225868432) (lf 7674566188674247294990) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056371) (lf 7010609525898806263864) (lf 2056371) (lf 2056371))) (node (node (lf 84023517438318590189256710) (lf 112159112298572) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11511308765289750265880) (lf 1135026961187078234) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510321741) (lf 828759092217905172) (lf 6510321741) (lf 6510321741)) (lf 141304224653501)) (node (node (lf 34636831121431) (lf 15301640222) (lf 34636831121431) (lf 34636831121431)) (node (lf 139650796044462) (lf 1022431475763118118) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608659625) (lf 7674728322658879438870) (lf 128108608659625) (lf 128108608659625)) (lf 3457325)) (node (node (lf 11879653543) (lf 102266661453876) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 693631314603229196) (lf 14698504331) (lf 14698504331)) (node (lf 15906480301) (lf 7674701306558673305632) (lf 15906480301) (lf 15906480301)) (lf 3539301)))) (node (node (node (node (lf 1335435) (lf 3539315) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 1144013269855109172) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 828739303424589836) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718415) (lf 792723700545093668) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370651179753903570950) (lf 1116991671687872519) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 132503030833321) (lf 136354072559706) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104419557713788998) (lf 855762000700489742) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798647) (lf 1153030369009254462) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877015) (lf 1026940570868416602) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648923) (lf 124804099964942) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401054597152) (lf 140751447654420) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 141304359002361)) (node (node (lf 2617548835) (lf 1144046255204073502) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 140754334285892) (lf 15369609413) (lf 15369609413)) (node (lf 893003) (lf 6936714446720102334490) (lf 893003) (lf 893003)) (lf 3359035))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 112162668904506) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 855761998686879758) (lf 13893198023) (lf 13893198023)) (node (lf 132507057660081) (lf 828753597075750950) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957261) (lf 1144016568994218042) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 139653412798566) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210438467608) (lf 828744798566531092) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 136905775456473)) (node (node (lf 119859250946186) (lf 1117019160485757030) (lf 119859250946186) (lf 119859250946186)) (node (lf 8389107771) (lf 124804636835862) (lf 8389107771) (lf 8389107771)) (node (lf 1062977070778040516) (lf 6936696430122569564182) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3227913)) (node (node (lf 125906229436579) (lf 11677384750) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 140753059471464) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 1044919782925369370) (lf 1958091) (lf 1958091)) (lf 3408207))) (node (node (node (lf 1646725) (lf 245767) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 1080966172667281466) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901350691461298454544) (lf 6936669404126758780942) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974931) (lf 846773493143404592) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 16107044871) (lf 1543675923) (lf 1543675923)) (node (lf 103366241173668) (lf 1144026463994642508) (lf 103366241173668) (lf 103366241173668)) (node (lf 12765696388194831515674) (lf 846764694902669332) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1007675)) (node (node (lf 4093911053) (lf 113254932594718) (lf 4093911053) (lf 4093911053)) (node (lf 34638576148527) (lf 1022435873407041568) (lf 34638576148527) (lf 34638576148527)) (node (lf 1908841) (lf 1153018271696814102) (lf 1908841) (lf 1908841)) (lf 3359007)) (node (node (lf 1384489) (lf 927837187193028654) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 891789696731086860) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 6936804522011184791584) (lf 8389501005) (lf 8389501005)) (lf 3539291))) (node (node (node (lf 11476787339) (lf 11543830572) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 119860592590926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794259) (lf 1153011674090078222) (lf 1794259) (lf 1794259)) (node (lf 1126035161941164210) (lf 855785090444673080) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 963853893275631750) (lf 1035940073541779532) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716906541208) (lf 1080989262411497568) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114554583) (lf 846777889042399252) (lf 17114554583) (lf 17114554583)) (lf 139105000063164)) (node (node (lf 34636696870927) (lf 16912449566) (lf 34636696870927) (lf 34636696870927)) (node (lf 4765294659) (lf 124806381666352) (lf 4765294659) (lf 4765294659)) (node (lf 136905372803301) (lf 972859989058846742) (lf 136905372803301) (lf 136905372803301)) (lf 3178801)) (node (node (lf 12416524453) (lf 113261777895476) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 6936696424625011425292) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 7674728328156437577760) (lf 8523751535) (lf 8523751535)) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p27139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc41087c6878b2ec42e38037006610945cf8b1507fe23ea0dcc66b0b7a189c357864b0c921b3410180d907b204945e08ffd044a090411d8b1516de00ac0f683c50ae2200c418876d03720b0c17f43c5877e0f145d28b9f008e00dc0364ffd8dce0d5a7fdc5c90b7a3cbc0368041050d0b5e33985bd0dce15fc16b864b0a8208ec1a94afb824a01b2532c6e515f61b9c5328131169604fe37286e7027b04fc00e813c85af19cc335857f0d9e0b5c2a04ff985363fde30b82829feb0c447f684de9fe713e47f8c18b0a393fbe15f82bd1f013e4e37186211f253fb63d487ad0fbd3fae37186a90c321c7277ac6df06c63e8a3eac51d1dea1f52177c6a105dd1be637286f89fd31b8437c4fbb9f761c723e6c8290f991f163f587c49fcf049410180d900d93f963d687a89eb305c46dd47958f2a1ffe40b87fe8b5f16bc7ac87a49eab1b7c1b18f549fc71b7c15a836106193f861d785549fbf3bec4194fdd88f6135a7edc6df0266136a7ecc06b05593f5e7b985cc9fab20dc3f24f798dce0dcc31085cd09ca0fdc1fa8f7906611ef642187bc9fa71a5c30287029ef30af47bc4fd18b8619e427342ef81e60bba7e7c3a50a913dd63f48f749f9b0af4248839300513f2e0a5815d199d3f2668a815b1bf13f1e23184469f070f9c2104ec18dce06641978ec1057a0afc7c14fc58bce1cba7e1c741009d066637385cb043e08840cc479990421e627e0c2010b291e763f0879c9f7f17a43244fbd8e721c0a7ddc67106513ee62ff87029017202c2d74fb78bd63d5e1f88f9c8e6b1cd441a4841889a18ba39cc4f30dba210442287390e6a20cc3eb8f570b3e1bca7dac73910661bba7d9c21b0b993ec61cf84209f5f19f42494fad90861f527bac6dd09b613642d28f748e131b6c3844fab8dce088409b832e9f53019403481949f4f182c3844fa58c2a3cd27d1c69b0e0d1fa636c8841108a1ce439a88330fae3e8a39bc7370fd13e8e26d84d90b3e19643764fa181c604127cfc5ff0d361c0a7cac5e11f2a1c0a154c481090600a2152c2a900c60a927cec6150b990fbe1f983ef00513e6e36d86ed1e961c1636d86970c0a1c127ccc5290c360ebc356855c9f2f0f9c7b64f959e961bca7c9c3730e393e460fd81f50a813e3e294852d03ad3b1e2938ec70f4207ec2a047dd8e6e1f727c6c5df09de3e2e36d8f890dda3ba641987390faa21047744f8987ca182c36d86550cb21c0c23984d69f0f20dc3eb4f8387ee3e0a7c2c085026a3e0e1fa80289f030fb41f4802888e711cc3eb4f7f804a04ea7bec67f071702141c580eb00513dee1a685f504a13de615f80289eef15842a54f758cbe1c0a7b9c52b0a5a00a27b8c6990e051ee640b87b89edf3b0c4074f6d8bee3cd27b5c5ff1ed31b6c3824f678bde17327b2c5270bda15027b1c1ab03b93d8610d82829ebf149c2f88f349e973d2c4204f5d90521ff2181c3030b5d3d6e06882aa9eb3205c4054f578dba13cc26b86590de13d5615a830c84bb16842d6862f04ba10ca7a9c20f056a0c52381c6db0e053d4626b840d1e9f1f5442187b49e9b1f547a5c84310651dee40b877a81ff02bc056801d00c203fa7a4c1d50c3a07623a0c80d0e813d1e1c183b29e8b00d40fa81a3038d3d0e06a819c812700cc12080929e830adc1944f3f8942129433f4f3d8a9e0f442584f3b8346071279cc047070e0f9c1d84e098a4e14ac1d04e0396b60ef45ae4dfd9bfa38241dd8e029bfb0efc1e28dfc9e6f10fc1c383b084eb09d419381a904453cd637382150b993cce30d8f3187ce1732258c04509613cbe02281f900d93cb61ba862106f13cae09c813b064e3ca627285cc9e4f1b9478780951e4b08442fb8f2387d61732258c1d9004e0ed2255c4b1095619fa790c3cd087211d278fc04707a201b278ece1b0c52384278dc24105593c6638a8ddc9e2f03ac23f813a9e2b1b9c1bc4f138a521b8c354867e9e23091c787c03301253c36418876c8f4307d43d04f0b85fa15fc5034f098242066a3d0c045034607623b0c7a1106e1d82783c6d91e0a136c18787d50cb61ce441986f49e0b1b643cf87a70e721cdc41987dd09b2136c32c859f0de93c0e1b2809b030d3c0606880949dff1b6c34d836f0e15166e2cd85a10cd20c3440d88290f453bf636d83691df23b9a77dc8430f3d3be676a87049def3b8428c4ef590861f8a239c735108911be237806508e53bce36d87a10f4e1cd439b88450fba1c0c2d284da9de3149c29f4eef8eaa20843a5422b851208aa776c47f1dd71b941f584e69dd31b6c30583e50e06197c26b4ee78db60da4094833b041a0c42772c3d50d993b8e09983149dc33b0c3f14edf81e6061276ec1c11db7149c1cf85429db31a242f083430ddd3b4636d8ed89d971b6c768873910663b2c3d08735108a3b6638387090caa16643774ecb861e196c7654ed78db604a427c8ed10e7220cc37886550cb61c1c1878ed5908a3b4e41b87a09da31b6c3cf8841061e19843834ecf85660c32766c44b0a313b2e18885a10ddd202636d87d50fae1ce439a8833108a1bb42cc8702860720dc40443018606019c1804ec98d02177c3774ec7857a0762762c6dd02660c42761c84310813b06273867d065d1236045816c8333139c245848d0051065e0cb806103313afe1f083a50861163e0308067055916362c6806b0b1d) (q (ReplayFast.packedGroup 6 0x7721dac04707690ee602383b88767011c1d943b1808e0ec21dbc047076d1c76371871c83b701140ed41c5806a0712198c6e70661139e37284e68dfb1b8437e40978066025a04ac033012906b629681ac871b14ac1c640ab808202aa057c041015d1576294855c8203010c080410580860412081c043020502b602080ac814f010405340a9808202a204cc033013103f602180fc8a83149c2a0455b8a52156a2acc5290ab1155e29485568aab14a42aa41c3806a070a0e5c0350395071e01a81c6839300d40e443a1806e0e82194c6e706510cae373832a865b1b9c196432f8dce0cba76cc6d91db1150e29385428dff1b8437f46fb8dc21bea5d8c035176116f62f285bc9fa31b947e84f8f808a3e3a704c0371c1102061b8860880ff029c03f80810b99360625e8d80a0032b0c4ea828b13713ffe1da852b071219fa043c67f01da021a7fdc5c50442087c33f8fe1890e122401440878b8a170c0438f729fab10dc2384fbd8422033406982810f42094a7dac08101513e2e020804505013c7e2bf86cc8e171a9c30a85290af23f82304c6090d2e1c2a78ac52d0b8a071c1294ee587c2112c2194e4999420984724453f9dca14fa785c6a709921b42780c47d0929309e6138d1502b237e277cc12303393b3e0a2815917ed300608f811d0da12f063388bbd8d9a1b3c09282fe976f11fc33f4bb180aa00640e34ba5980233840b38df8973f316c5e2814d18752e6e6cb8d4702f631e25cbc015002e04ea5cac97f03162ab25c8c61508c6193a5c7c4cf0d992e0e30a84690c9d2dee30a858908ce19223c6c7a90f5a1e323cfc6d90f3d2dce7e98b719d861fb25b7c5250c121a7c5b748359faa20d25b7c1cf0a952ce629187ed0f0e14d4166855f05e21b3a58ac6870bb21bbe36c86ee95af14a456b47938d461d22176c6a101e620a43c982ec95fb1a8c7c94777902e1dda378c6d90de12bd61078ece95af15e4352873e923f08c42e648fb99da30340a68d9a915715e4442c6110c951ff623d84d88f87205c3e147f38fe22ffc0a68d8e8fe305140ac8bf28f3f3ed43cf47d18dbe083c1af830c8f1b2134382477b859a1fcc40b878c8edb170432747678ef61e923a4c6130e391cfe30885568ce700dc24b45bd8a4e16f22e3c7fd10521f022dec57f0a7d06e60dc80370cea125a2b8c8170fe5130e4b4845f86de28921e2c6050a910b5e410873f009d0a762b8804e8373130c335891f05ae162c2de876d0c9e06e41e285c70ce6189c5b4845f0d960a7456b46d7809e23ec0da450f8d0e176429182dd05b606bc19985350dde0dde3f8882910710a765c781151762030c06880cb053a2c54591807100720ddc04f8749105e1d9c5de819086ef1b8c373817906ed117e5d8866b0ce62da406186af176e0f1c08b851708be1f1c41087d10989130e335891f05ae162c2de876d0c9e06e41e285c70ce615e431386af085a2ec45b480c30dae1b445db81170a2e143c5d88bb7078e10b433a866b0936130c3e888210f8e11844428afd0972032c08e806c910b0fec1d98f4700422e7c1ff8f0116291b5e36b84cd00da032c2518afc8daf10b428746738dae19cc368450f8dca1b8c2874673824219ca2e3c5bd0bb2171c0208047088e221436588ab15ea2bf65d88ba5085e2c8a57ac6750086011c33584b912122edc24e8ba49157010c5a048858b8e01042de8047088e010c37286e3110a2d0445582e7171d22ae0228b7a910b22ac45488b5115a13ac7c5476d85ae247c442876c8e9b20c43a64885910a11a437286e30a15221636586450b16134403685bd00821724022828100862e3c5c18b4116462dec173826111092b5e268806c9493047c07e43c594921b8c37383c515912996414879294932e6c452c6e31e29206e414881b0cd11e2616688370f11200e417874886ef0ddc5cd43c5878a293a3a3c8310e8d1b5e091867381aa01b21e2c363146d0b5e0dc891f0ce619ac2de864b0c921b3c1e2820301b20b5c401806d1e5e011c2ab86d712810b5e16b8803806a00dc5e08b6f0a622e7a16bc0d90cd61b3c1e282d68daf2f045bd854717490b5e2de86730cd63cbc2ab820300da1b8c36b86e711de22e446d86050d2e0b5c14d8ffb10fe0d74106833d114a3be47aa42d78dc623bc37388b9110e0d9c1bb88a5039e2dca0dcc91f0ce619ac2de86e703720b5c401857f0c96192429f86cf0a82080c06c803700da3cbc023855711d222e446d8a49067a0ce443f81c1113129265ca8b710a8e2e4248fc66b0b7a162432483d90d99200e0dc8b9710061b9c5244803867e2ada16bc1b90cee1b9c1e2857f172e0b5c5c782db16720b1c50342d78afe2adc2bf82d6878b19ac36681250d9d0b5e7858339149106e633581b90da2247c16b812316d10b5e48f866b03721b3c2c4858b05ae29945b488030b8e16f43278bb1078a03540368f1f00822e942238b23085e243248fc66b03721b3c16b8a65123e3ffc56b8bbd0cd61b3c2bc83330dca2bf457a86050d2e3ef25decbb10a2a2ef256bc5890b16200e5de86e515ae13ac401892895af247457a846d09ea2b5a7ffc66b03723e3626886d0923f0b5c3718ab8923b247c48e806c9253249c494806c91f73c3439e48038dca1b8c234846d15ce2c0456d8f8d15e906e60dc86cb0ed91d0602787410fa51db633a84928ae3) (ReplayFast.packedGroup 6 0x1dc09d510180fa04ea639c17b18e543fe19882bf02092b562258ad4a1fb1ef43da50fb8d021bc287cc32b065a19c42e0871ca1ef10fc25c50f580c20aaa879c21b066143c61f1840ea1df3f0c877475b9f5a1d6a877c7d3098143b62fa834d0df543ae0718100a1d3082c13350e786ea1c721d7c61b0d5a0ebc2aa50e587ba165a871c1b30d1614d2406c36f1019437e1b890dea1c30ce440e50df8c1a1c227ebcfd70df520a61b2820f105143761088254a1b7084414150d98422173286bc133062543560d982cca1a712ac22350d1856e3fec7a050cf863e19fa177c1cf05dd43361f785cc8f331e0c3cc82f8a1971bb47a58706a1933fec19750c78d5a19fa862c6a50ab9430e19f8f050fad43063058efea17f177c812480990123dd285ec2b7065d1e560e085408d3f1a7c0e78b6f0f2a0baa85dc2b70655299e1b08a66a17304ac85bc7e90e0d42d61a286890de13f8e106833d1fc5099e04d860f04cd42ce3409018a163172c12a50af87ca026c3078432a15b0ad418750ab823e040a854c3e70a0d429e0fc81daa14b019c0ca4fd78b6216e44184f7d826e04d41938fd68e271c4c3878f7d1e69428e032819aa14311f4249509f82420c1a84ec3930921426e094830ea1330adc16d5097863604f284ac2490b99424e08d80fca123083419a8312a11f0acc189508d8c461732845c31b06f142261ea84d2976f0d1c5db482f86d220ba76bc47f1dda04dc76b5087842a0ca2842c2b70cfd420e10d837ca103176434386eca0ff08547a0507d843e41ee11082a8a0f301e478750778376094283ac4f109b541ce2ba9014a0e33b54383506f897a146a836c7e50fc61cd476186ed0b321c0a835cec309ae16943815069832e37ea833c55f0d994196274812b0919418e2af83a30aa9418625d86b2a0bf11fc248505d9e961bba82dc1a7038541661c183b0a0af11fc82ac39f092d414e27a901908963f367e6883ca0a31bbc7ef830ea09f186435483cf07ba1552826c6190d5215742aa81fb0b2d412e1c78f00a09305bc6ba40a5843a0294141504783f60752822c83d0dd91eae7c384d687230e443d5804ea08701fc22350418ff2208a29fc5850a7d0e6e2f7839b1de11d163ee8744a07f17b4778503d80fa029a81dc735104940e60ff8306a06f038c81ac11d01f940ce34185630d6940c62c7902f84060bfa816c283050a08640ec502b84360ca2814c07d015d409e6ba849d1d4940967a686f4a04711fc810c39f0921133635384cd0da1407e1f38fb18bde3ec280ec07d0151406e27483e310313eee2748fba891b062c246501989ea405e2ef86eca02b17bc1cf8ef0a0273d3437848278896209a805c20f201540462f68fe8a01f1a04806c5df09de3ef47a686eca0170cfc37a8fdf0621402606680aca00f17cc37d50058be63fa27fac0d703293f760b8851c9f9f128c2694fcd8e6e14627dec47b09de3eee1f184d69f4731f40bb8c589f2b08142c84f7987ca135a7a9c0e301f91cf639e8785052d3d4625e86b29e4f083c18a47c18f821f3424f4f1b819602b278ac38307693b8e2b186b296731a2c59c4ed7857e3f32287c6d90a1d3b3e10d8f789d8f1b7c7fa425d8c1e097275fc6dd1ea12ede36c8f9480ff010403f4af585323ef2421c5271e2916760198f268b3716742cd453f8a4e14fa41bc69d1f9d20c63718fba905f0cfc76b48298dbe3b8a413c6071d7d020636d80808c131b6c30448218dca2eda40fc15d1d9d1fc60ad87f0903b1b7c57a43c58a4a0f123fec6db0ff9206636e8fdc902f011476340ff808603fa40ac35f1ea5203636d8fa2900f01dc78b480581a23c6a188c6df062114ce29185328a9314942a441b7805e06da0dac02f03690e460188390811b00ac04640f9807603e207bc03b01ed03ee01d80fa81eb00ec07a40ef805a03ba04ec0390139028601c80a0813f00e404f40a38072028a0e8c03d03a1074e01e81d2875300fc1d443a7807e0e9a383c6db0e0d152e292854a8fdf20dc3f7474390861d0a3fcc8430ff11d7e421875e8ee720343b947eb901a201a3d8c80d0f611eb641088048ee320843b8475590421d523a7c8210e9d1e463d687908ef31eb43bc47658f5a1d923ddc7eb0f751d8e3f587628ebb1fac3ae480b902e202a3f0c81710291ebe41488268f1720a43c547ab8f561eba3e5c7ab0f951ece3d587b28f0b1f843c2400f9062003a3b7c82f0edd19a640f86688e8b20743344743903219a2027c745009d1cf63a1804e8e771cf402747338e76013a007c733001d1ea63d487ad109a3da27bbc5fd0a4a3dda3ebc36902660c3c33386db062216b433085a71ed2211441b87d709bd3e9e36d8fa6861b1b7c18643158dbe0c52187c6df061d0c4e36f83128ddb1b6437646f58db21bd2379c6d90de53b2636c8ec889b71b7426d44df8dba137a26bc6dd09ad136636e84d889bb1b7426e45358a4614d229bc5230a6d14e629185389f6b01047da4a49808629223c9c6e30f251d2637187488e7f14a439f4b918bd22e420dcc6e103713fe61088ff89ec701147b14f49808a3d22049c0d101253e462938f909e8f011c7a34f7b842a3dea7d0c0431f41400e3058f709e831b9c7a04f37808e3cda79dc1f51e7509d604182749e7b07ec79e4f1180ee3c420eac04503a9075e02281d683b301140ec41dd808a))) (q (q (ReplayFast.packedGroup 6 0x211c42285710fc2206c76985330a6a18ac3168381103a0c3c0d880c5052204bc096800f0f01017e090855280bb149c294805f00ba00cc2c886b092570f5c24848f791ee05740b08b0a8aa719b42a885528fd72d843f58b0c8aa7249c0ce85530da5249e2a88ef8913f227c5b088f796220564599489f913e2c340ae8b0a913f05843f5c16716511ac62e185270a5200dc4958927125e10a42b088f717722c4c2028b9c82431ac4090805903391f4e06984708f9f162432447b38bea3fa23a0cb53169a0b2459446b18aa23c22322c29b0c9515be5dc815d1669154e293852900d2019c2c8455180c603540678842898b2abc55584c18bea12fe38f8fe8896f0f9426d44af87b6191408dc0d908e901362ff868f1ed1001601d800518b1012e3a084be809316c42dc8282800b2c8c590803f007a32a464484af0a9e154c00286cd0d9e12a48c2400596422c8c01e8c89007e32a4257855301ce00142628cb2800b01242978005007a32243d98c9716422c8c01f8ca9095e154c073854f19721514026804b0d6215bc3f587d30982046c0804049800a00f464487b3192e00fc65484af0a9e32e47a28c7f096e012465944b7807a32245908b23007e32a4257855301ce1312258c5f11de112be01e8c89007e32a45918b21096e076401181ab095e12c408040498d620122262c11f228112de01e8c890f4231fc01f8ca900d6019c25b8cb309520ed40128100896f00f464481f9192e07ec65c800509761ac436a8049913e0b246224005807e32a4259803d191200fc6548005096e047408f84b1192e32cc2a786b1197100161618005009212dc08d8c450f9e1d3407744b7a27a00f4644803f19522c8c59084b682370124026811b023e31f465985510989130601f8ca90092013424d84a9098232ca89ec03f19520f3c1e58069092a3cde23e8483020112de080802501ce154c1da44af895e12dc33f44b180d2019c2584551807a322401f8ca916462c8428b8caf079a10e489e84b31e6e0edc01280270a9e1544080806700c2075479084710bd2192c1348636a3d3068c0e151e781a23c3a24fc47b093d479615e821f0651478e2ae90470aa947862a182011de1276622a844f13b1477e33e8393092d465634191948c7f034406c84248c6f18fc31b85cca3bb035477c51db8d363da28ecc6110af219228ebc5290d5a474623e867ea17f3ef427790be906f4174381465388f64742328c6530b621942292c525106d47560c08c70a3a719f427181990661474627586ed1e9a3de281dc69309d612f43a1c6ed0d6740ec35946a185621a843a14fdd889e0f9430085d309d61bb441d8833107a1f0c7d6873708663f7426d51cf8fba174c82251cd804607528e5c71f2009472608e81028ff31fe441951c780c203f28e2c4e31d81470e224855f0c5547062b586b2a37f0b1429a4f338a523cca8dec38f0a6546ee42387af0d6546e61be83288e8f1d1c3c051b7a3261aca820c6b3208215228dacf690b4e0c328d9c7bb0fe946c61588742a35f19bc24086cd235b0f5c1d051ab8aea1b4a8d4c3a5200621243e18430a34f1f7441e86f2a34b140423751a3841a0c322dec39f0b7946862af90149edf17fc347856b1ede3da283dc67d22fa41ec1974edd8bee3b728cfc3eb07ea0e8276fc36f1dbd46760798d4aa3371d8c0c25199a256211a8cbc47d09a546562b58532a3271fbc412519182463fd22c3c5ef084210a477880d30b0e1614036518f84b209540dd82170051463627c833f0de5462e2b08532a3131a2419c86ee8f2b17c43ca50d18dce43427b7cf6f0c55461e35f867ea20b0ed41d88f392209461608e86c323070404073c0e701ca19fa8c0c075018e3c3c04a9133014e45fe1f3862322c543160648192885716448628596884710ac2db8422a2fb0af410f832e8f6704740fc83048eeb1ecc3ba476f8ede074412d80a6a2f716e42e58426a29b0f5c2f4914ca2f316548bbc06709a545d606c8476a2e70184269517181a611d28b7d15108ed43d603390f4a2db03d400581d0a2d70aac10182050da945a61e883b6a2cf19bc24950a38246428c8b051658b6216fc21351638bee43628b0c12309a5457e035806308e945760718a48a14b035485282aaa2b7033c77c5159877e0b5a8abc06b055545562db85cb04a1454e2fa86fea2a3105420e85cca29f123c33f514d8a760e828a5c0e90cfd452633f9147834e071a8a2c1f503a9450e29e8596a28312a4080513f8d960c1289ec43909660ec289dc077012944e6041813aa26f17c42e682370a8144d603880a0a26701d406380a8a2631974332912f9ed23b54186512d83fa071a85bc4eb216d03de0ba810b00e603843a5875501ed013e7e1804f0eae1ecc07c800d074d44ae3d786b4893f1a4c25e849ea2530aa424a48238d061a3c35a882b104615c476185330b323da2893c3770a651986330830c813f02dc05a8dd680e701cc04f5125818602e463651238dca1422890c06900d60c1a88ec0632239447e6ed8e730a2e39b288ec061060d3c561e58f14a2371ebc42341b5833e06d288cc3370682269a7cdc6871f35445e53b844b1509420e1979083065544561a385e10de5444e37382b7065e171433f5111842a0cb2887cf4b0de544361de873ca217033c04c51098236040a883c0c90159441630d85cca207) (ReplayFast.packedGroup 6 0x1ab42ad4001809e000c000875701f1488630a82aaa43f033421e901ca43b188c223521b8bd6193290cc0d123e9485e065903ca42b41342c6427984f21732909c5b10b820942908c085010617328cbc0d3232d483e15c8028a41b009c0e2514583464512905c61507ce17a42e65209826a00a2903c6ab0e9142163739084a40b09ac8b9c0cb00fd3bbe1f0840681c3179c7f4407380e60384777428580ca45ca13ec2850b8209f2901c5ed0dfd48062dc86fea3ff211476990aca3fb139c242850c9dbf3b7c3b2884d1dfd47ce8f98420a3f73dcc1c1867f057a00a28fbc83b0ae214e20c3d1f7030d462e2e8918a8193032480e4f379e6e43ac27351f9901a3b7c8fbc7631095122e0108025091604e427351f580ee3c3a41bc681106d47ce2fb8f0f084547c61d88b8d0769452e075914aa3df163476dc5ef1db547b611b85cca3d7454404a51e9879e01b28cbc41b012902a621e80cd0151461635e80e684b333e40cb8dd302ba397a127c24f0b720962894c01d002e004c01191289ddf3bbc07a51598a7a164a89fc125227d450e0928306a2830f74269513d819e3c3a3cec47f09cd1d663ce8758a25b15fc2f2864a8f271c8c3c9510d80ea031c04a487790f221dc0364f6f807e4562659c013002e01b263fc011002a01b2169c2d30cfd2ece0308065232d29260738a48975b0e141d04ba785a6071a5cec2070b252e3630d8556971303ac23f814096ef01e403d85cc96db14f41d04b5983ea47a2039c17b00e5159e2f58566967b047c8754b13818e3c3a588c3d908ed09ce1a7915284d709ac13985cc96170f5c8a14abd8f3a0bd253ac4411f6902ae1db83b900ca008405547b18a1a0fc427343a788fa132424a40038f623f0c00183a694e711d423885e908510f0e01883c31f851fc63f88bcf02922f62526c25104ae034404a4a35954a15845534a0980fa3dca07bc0b501ed281e0208051050e0aaa261c4c314a228e41b089808987130c1b1836912b524be3148b5c9257042406f80f4924f15a455841b5859606d246fc0c700ea029a44fc5270a5a44b20cec0cf0339003e2fa800f0dfd1b5e0cf86d69087005402880948f1b080c183456f85be0c02290c3cf0a410c2603180610611154e034806b061115463148b7e831b17447b7412d8eba1e9a090c56115790176401809c801f154c2fa834f001e0174090856f025a2d943c68741140904b635785270a5214b40968551033a01a403381c70b260634502456f80ba003c293852910862a9a090c05d0a522a9c2a985f5069e048400786af0ade2d9402e85271087158c552456f8a4e14a4103859300d20c222a9c55300ba003c2938529154a2a9c2b1856e903b0bcc5184553869e003c35785290a4e16342af805d069a17d47f487210cf2149c24b838f154a28145238aaf14620bcc1b1882280bb017409783d90aa61cf4704841b113d1cf633c84968acb140c39745538bea0d3c02e856501f501761a785f500ba04b42a880fb9df204ba02ec00f0d5e17d402e80fb0aa61abc29485270b1a210c5df45538b76149c29486490c9e0a7c1ee859281f7017400786af069e16ec2fa82250e7a03ec40e88430aa61932421c8430a4e14a455d85631565210e29385290ad215ac558481d977214545d64297831625ea07dc5270a521634321878d07ba164c313806703be081c0fd84d301f62e2c28a8b8881f7126c08a881d16fa2ddc0608297094e1e0c59e875505ce062c07d481d818614545b58b7f16f21484017803d221a2e8a39ec6af0a4e14a41128b5d103a14847018b5b007e210c2c686430f1a164c3138b51169a019c0ef8207018a00bc2698b53094e2cec086873c908720745ae86af0b76170c5b2830110863824213824704821d043268b510c52282a421cb5d16c2170c293852908422d641fe8a730ac629d240ecb5d16c2170c293852d00d60f741ea81c716ca10845ac8b4d0a620ff4539405d903a2d8402e8b5e903b207428b8515176520765d48513174d1e36293852d0402071a339c47b09b1159e150864e8acb016403180d301b2210a290c5290a56128c1da438187a60e82007c34d0bea3fa400787250e420ccc51a85c30cf214a455e8ac7149a0d8c38288451da642b4093813109ce2a7a02ec51116b9003e2fa834f0cf2003c02e812d124e124a0c6cb6d166a0b245c6412d80b2016c0ce405d8a52149c2c68abd156a2b042b0812c801f19e433985f51fd21c7c007834d069e017202fc3d301a6106c23b405d80be19e4293852900ba2ae455f85211589017602f83330a4e14a402e8a4b1576237c46e8a0b15660acc1c0812d0aca159c0c684ed153a3f44093897b0f033f4c1b486b1908a063e769830e831b08945b0818d031e1cf45bf85538482227a290c561025a1316362849280bb017c02e83818d8a04ba02ec12d00ba227a097c67909250176293824700ba04bc50341b186ce1e3440e412f8a4e19e44bb818b025d017633c85290ac2282402e812f8e821b24249405d8a52062c4bc400f869a0d3c19985270a5217d41128aab098a1ecc392805d154a2a9c5238aa90ac2017c44f8241001e04b62b78b64801f2aa450286790a4e14a4362800f12561642007c529154e149c55288d3119e16ec2e2852103be07ec007835d06ce09fc4e5400f8ac2174430286970d160acc36d87051092)) (q (ReplayFast.packedGroup 6 0x182c22584f71ed22124422884b0f723b4c39b840d215a051c28e5317909a2814915c34f13612136199884d24551ac609886b100993bce779830ea62b11540c653138cc61372426cfe5109a3bd2944c13125114c2e15a87a925e208344a7505d856a0d8c91386ef2616417211fc22f047e17322acc6110ab14c4667081631a1543a614590e8a61f0854151530d8e2a1caa82ed22720b94c2e41985a71df63d52984c4e51ef94c1e31190d8a0a304a482850c78a52431a982c1311319155630886ad0ae615527f1c0e502091bd637a830c9fbf0cf47f186f59fbe1bd2977c61125dd4c0e2e986ec87570eac1c65301857e04d419552ff8bfe182c57550c7890a431a97ec33b24550c561b182b509ce049c18a87068047008c09c506387c218ac8318430a5f7039c08252ef8bca4bba8dbc56b236e449218aced506294be60fd81da8a97073c2a552f78d1e3ee23fec7fd08e711cc7b852f58bfe3dc20a0d211028144be30592f0a0e30d9c306820f225d3b9e1b490711dcd4bce9088138a5e304a41b486b11ed14bbe2b9864aa53f0f9494f52ed8e3a187c28352eb8b820952974c5e51de10e561ca838ca5cf182c38152e58bd6095250ac503150116762e8880a8aeb3e9410a86e525aa185c14d83f7247e0954899859d0502034c3d08f450c9e15d490d4a13942a284a50ed2e3183d285650e844d14294b8e04b925100f6139a970c6ab0cfd4b7e9288c0ca5bb179c3908fe8a5b70b5433f4035806a0b7a96ccdd51ab605d46454fc58dfa3f1437f52b7819e3c228dac61508c619322d1c6db0b453c9623192b7250119a637286171e4916ae3d185aa8b47168c334881b1fca16ae42391b48b4716ac2d152d78bfe20da96ac6171f65023603880b3011948de30b9236a5a71b8c3108fb2a2af01948ab52d18dc618847924c339c3234940ac8c329d8f04c476352b1a5620cc2967c3210b994b362b9864ca50317a4231928093132624281898aa597327c6b881751bf14b2623192c787ce1092735c5151cd549fe908927e82cb05945f8502b86e640aa8d8c69523614b1630c8554a1b317d400790d8a5871f843f352c18bda150a95fc05100514af61f58426a5771ee420352b98c2e0df295bcb13088d4ad65bb8096a5673d3484052b1842a0d6a957d20f0cfd4ab6198832d25570adc1ad52a98bde1092953c14d18114a962af838f1de14a8e3528554a54319c4369529f8c1e202a94ec045008e15723b9c5cb04a507460e887730ead4a6e15b90f28a9717f42b486910a954a662268eeea52f3e0421052958c22486a949c4850cfd4a46013839524a54a3e2d68310a51b188c1f885cca51711343154dab828a36aa944c4dd0b52206a943c6190d52155a942c6df0fb21f7c40d8fe50b560c52941c021004a04e2940c3e7084d49fe8a581429e4717a4791473f8d5a1cfa93ec06700c20a8a93dcd0f184605646f8527984060a8a93bc16502ce37c293ac38507f149ce10a82b706920cba83fc34920fd2106300884096130dcc10d832c960f2c1c2b18b08a4e3105c20f85cca1e70dcc8794da99b5230740a38de2a4df2ddc04a52239006488a936ca4d00ee095a935c0d1013148062d885bf084136961c78420999348041974bdb9b4a33240ae8bda9eff326c6f881751ad9309e0108f7e97b733240a88d8a974b309c5d2815d02c22f6a664ccc90296336a934c55f035e15026d2cddb19f605146d2526783f2075a932c0d323e9498e79d827f050e07f492a501d84fe09f4311901ca08717042e285cb208549860428077084d497e06c82aca4bb19f418f84e6a4b70af49188330a4b347842ca8ef09f233e440eb5257850e495606582aca4a7150c8f081c28f573dc423d87ab1089494603b8096a49f17ac3275077842641da926c21b1e81492e8e482daa4930fac2f48f7ca48f0adc7d58135090a3dcc84252458bee10a2921c3eb1ed915be2b782d8a48313cc0958f74a47f17ac91ec21504a148ee918917ca473081c2cb4b6f8ac62dba91bc2110bd6173291ac1330e121c1c2d385a50cbe3b1a919c6ef1e9620327d2c5eb07e23e920c3c60d0136061c7b45231803e008c09d505da0ba3da2870d1891fbe4382917c56116dd48b615983372135468e1598335234546be17986950d6945be069916e800300ec00050c98dce43227bec6e71ef92af60f58abc940f015450351a9891e46ba89bc527226d3fee3738ffa891b13dc2464fff808e3ffa75fc3e31d7d1ea634d87a880e705ec03948378d1e20da8bcc60b235144c61ee91788b47168c898522b856a48b2912c6192455476e2ff91da89170fd424541b583c206d2819c69120654656068922481f3080407c513f887a40225d3c1ff174d2c2e1008b0aa26b081c89f4b6d87ae2db2892c5d1232914963038524a0b302cc89a409f8172027a40ac0c522490f1634b83c4900b1b7c40a477f8406201202ec0b7052a01743bf404f818e013a589c0751625001601c80048b6b0f2c82c41b98b6a06e27a3c3cb1e8d3cee01a8f3a8f530d8c3d48f54a45b08341b1830ca4571aa48f145758aea15cc397520f8576483a86ec29b21b948a61a786fa9fdb3fb418952278b3216848974afb84062bea912c1fd047a0ab2911c3c7018a1cca8acc0d30131156e2f986fe879b0f3421c83b681f30f5c8ac404f80ea44cc31180a68007) (ReplayFast.packedGroup 6 0xdde1f38463084106be2cd8ac9025a294437388ef11da1abc0d78aa308fe095c18092c5141e0ac41bb834d13761ad42f38aaf0e7e29ec77683eb064204dc09a8f7325aa482c3e88a8a8e7f0fec04584f714391ad6357884d15721cbc80843778dfe480c2f3884d1571095e1a58fc4835f166c564812d14a2095c55c85ed035e283c166c34b0dfd08ae04b925104420cba0d7c2571572166c564869505620bcc342822b0ab6405476d83330abe06bc3c486b484572abc357859b159204b4528822b13760d347e2422b94f61a1417982b106820ddc0d782cd0f1e1d74115437794f6178c045868505e6166c5648257157217b434a8f650a86157c1c790f122561eda12bc6dd0b362b240968a510d2a1abc291852f0d0620b418092c5141e0ac44268aaf09da095c4dd834103661dec166855f0ac61e1c55f91b108f62a5c39f8f3b1c45095e507884d155e1a0c29785230dce43b41a6800f0ab629ec12b81af1e8a0ddc55f8745152e11f439f86ad0afa45223a2c6dd203611ec3a24257842a003c1a685e70dce3dec52682570c6a2dda426c6830a5e21343bd89bb14e70d348a9477b86821dea416c59b159204b4528834b0d5e3f1240dc3e320e91f464c0842d13ae0df4057809b06d6324a3d1c4630c2a3efa3c8c21b21191dde23f84968c8311ec7bc459b955e13e435786e90e562abc0cb898103163862115d065130104b60c7812d15920cfc340859b158a174c11586ee8b37063c0968ac90d0219044dd833f056a0c2c34a86af0eee0c049628a0f06aa166c5c28b8713ae48dc14d9155035e0b343c58791107220b458a8ec90d6a1f4455c4777831e04b456486810c8226ec19f822b162a3b2455c8edd14f5190619f85e10dde20cc77d9318845720cc77d90e0825b063c94b89bb06762abc15a869526361e943d187a70ae21ddc3ee822b14f604b44c0422b8f5e0c2c3578fc506a226ec106833b155e1b8447788ed0dbe17cc802872f0c822ae429186830bba206c23c822b15164c745518eed07d63d541788a73264248648fa846d084243341c78611263e14ca990c683084e10a4319838f0b9a14cc294931f8ac62afa539c9bb0bba1a0c357872f11de23b42e08083263e11b423591f514e60e3c1c98539241e06bc16e531f884e4864866531d826213b425b422b8bba0f9c23192810c2a4334044822a9eab1a0c7aa531b831e4a5c98c89baa52f4a5c3d187af031e2abc34a8273258a283c34286b7097612f4249847d152d43c627890f0a6330cec8705297831e17d437f833321c32dbc4c046418bce401480a8edb073e415432081bf09064a5a3e8c55f202a29ea2cdc35f031e1a0415a86952632283c3e890e10f4617642cd85df0f5e2ae423c906114f54c6619c8a0e8d630da435852d58dce4b5293bc15924ed4a462f79290a4b7087c92d528d8dca4a32791c6e51e4546f62f291bca18f1b9486352c98a4e4212871c5e92591436637090d8974f177487141a7834e2e9a389c6e70e2547ee02391faa067018c2cb440d87c613a420643778ac60ddc819477b8bba438c0d9877a8f131e24412526993c627bc1d289e08d731e2c3d782cd24d21ae2962c2f3141d3c0e35492c4900b062c09488050ec23c0a7efc5e11fbd4c5e3138730891b3e1c40c412d82522dbc096848c9ddf112c77753158fc21df2985c7e50a312dbe15a836121351df6300844f0c5510d621a87c50ef91fe684087f916dd4c1e07380fca59b0e3c2af903ea3270bcc4de47d1856a1f42426cab90ad62b12420c5d5108114d62db86fe86ef464c29a431586ee1bb20c7c6af062a1c040c78fc4862b213419f8314a54b084c0ea484d8d5e1c04395884ca46b0e0c1d046458bd6185c322522b8c2a111a914c44f0c5d489e2ff862a8e8f1d1c14851bd8c224b32866c64d0842157c8de5061a02a0e7c2af90610921063630a90cc809b013442387af031a144482e51c18c564a9420551af8b7e10a2897c685235d41a60c5845509ee147282ec68323812b3e2278455159d284622a8a109de71b8498345db87aa125a29ac6830bb614d2763c5f52451063e357818f0e021cac1998315109b0d8c1858379172a41a23ebcf4709711ea625e85188d631f5c76a92348cd3084430b829b04fd16ae2d284de8b47185c14043158d2a1a0482e418f8e021abc2d18683031e21343978315069e40444d943158d5e1c040c7872f109a168c3428363056a1ac44d185f50df1063e2d186830cb20ccc34a85e7109a16ac0c7834f0dc20d8c4d985270cd2169c2d283151d8e26ba334c2b520e226841b187a91ed221141048ed3251a42b409889ae8b572134199818f069e1a5415a912e831f16ac42685a30d0a1a54334818e8b57213491585a30d0a281218ac47f07e20c522d1c33306c60ad434a85ab0f5e168c23c8ef305e63d5635b8ef58976124a779c363056a3bcc4268ef50d630ccc7aa834f136a1ac44d74f558666282c3588a029deb213477983630e021abc98b872f200a1be480885f5136626d498a89a89de70ccc1b18695056a213498b8f55031e0d3c4d7813109da3bca0c7c33306c60ad45018ef5108a04c40c74f558666213498b86950cd20d3c7aa512f935644bc4a74f558d2a3bd44228ed31eaa169c98546698bce0ccc15a8363244e41c437089bd1346003c1089237251a19a41ef89ff13fa)))) (q (q (q (ReplayFast.packedGroup 6 0xf5c1d08041006e170c2d9852d03f608045a78b4d0e8200f45768b5f084e01d401480dd01de1d443a98fc3157a380c17384a91675067e20d87eb1652010401b819f021206d459d419f808214ac296803700ea00a45948b5d16ca2c845a681ed0e7603145a888df04e2067c0daca09168605445b0419f96ae2d347c78b4f033e01d40638b290cf2171433d8b3b01da0ba43c3876f16aa0b7c194876b059606d419d89f08e7744345b28b21169a07b40178b5d07922d6c16b87c70e761d34020852b0a5a00dc03a802901ba2ca42dd85270b6614a41fd8b61025e03bc3a08b130d921d140078b0d125e193458384f908c12d6e33c803f00762d6c59d83cb0952124a590c5c30b66106c5b08b2915c6109c0b48b13048e2d52586c5bb0b6624bc3268ac0824706740918b668837106c59441239642048c8624aed8cf23bd2571c6790a4e14ac95983a0833b06745718b4316c205445944ae38e7a03ee57180fa95cb2efc5c08bae81f74b142e185270b6614ac1d0842701ae03ea091c123025d2b8e06780fa8e9f1d3c57184f315d91d3e27c84ed15c90f4e293852b07a64c7218ac6870bb20c5222ec04301c63e6a20dc5270a560f4c1d08b61083611720cec73d0cf2149c295819d07a60e84249841b23221faa22ec1671619067639e845d0cf2149c29592c50742124c2e185b302460674213445d80721cf42e185270b6614a42958b2916ba02e409783d50a4245741d08b611c062d6c59d83fb084e49840b4842f0212037c5aa809316a21d3c3e3845d0c4e24bc5b3933b8d8a16323a7c02d0a4e14b43a782d701de077c0f482c3038e2d32490c921125a13ac4a0405d84c6017256ec4f309da13c456e4ad989ee13e456c4f9b8a5a14ac0198f9a9f1f07dc1378f8ea67309c481e5337894e040a99ac24105494cce10286430b214cbe1b189c0a56319b495886ce96334cbc0b7817116314cc60208045050d3e5633685270a523e54367532f967605ec58d46f586620d52106c20d0de929a61a2833714d14cb6034806b05fd4cae33c8521092547de2ec868723ee4202994c1250d920c1a4a1c6ff0e55225645a8943039e2252563c6c9060106be0d78ac6a64f29441af8a38a64b0344991cc7f1e1d4c860c58980a63f149c294820707ae164a95fc059257d4c7620d83a097432e8c28a8ba0895314a429584a907694c6e27a86f288570f742154315862a14ca2a8c55117714c662938529262b01940318590970318a45c0530b83fa0712497cb65125e2d42962c67925670f542494f958da20f747ca4a0981c62822958c66d0a4e14a42c681fb255f1b44951c3dd0b2138a616382c91c514a7e1ec8474a1a316e42e0864a806b00d48685297a52e33b40b08be6a52f05740b38c0ca527272414589aea51f386475d85171d6d4a2e958832a9d6714542898eb2a50b1324366458b904e171c29245898b12162c03652538896405e275930b1f0e1cd47ddcfbb0cb2405a7e3c615008e01041f38fc6a44330bc6dd814d1a3d3b8e3488ee28f1f182c3c751e98bb23f4c2b093151091476e30c86a925393c360ba8e07085e38323cbc42f18ad06de2bc92a28017044417c87970e9a3c34077800b036d46c67b98820830f0dc40c35199808e47a28bdc3e708360e0c223517381a203648bd43ab87ce0e4c1d547618ec20612847c44b09ea3ada783d28f1e0d405e27790169d8b0da40948ec49d971cd485a4ec5867e3b2a3cfc68920191d9e37285c307ee4aba330c3370262423a2cec5230b39099e10782670ece3b12189c79f062510461078660881310442cf8408a2db14a42938592a2930d8c8ed46ef8ba61bba896d14503aa07e416c512b8402071288dc2bd043e0cc2878cb770125427e16f82db03fe427a86bcf9305493dc61cb84968b573b0c7d6847b0b563dc27dfc39724a53e6e03b80289bd317647cd4b8786922e1a5fec6e52525155e2ae8bfd0aad2e1e15b8035170d127e1d1849e992f15ac2b18aba9053325c6b381751bd11e9636f87a48ccf04cc86b866709b11e9609983e51f7e1e943ed88290cce137a820c693074a181c8204b87970e49ca874cdf921c31c5470c5051867e41427a8c6931ea13f9e3008fe6a1bb18448f143b387a20eca866c5eb21b942de11991e6970f2e1c83f508d8b961082837c4f920de3fca0d7c1af147141d62af83a31e0541be41a9080a0d7062c837504586ce4112820c563208141161b68a249fcf15ac9454fdd9f5a41aa764c68f25ee446c82e47098c1a3b22330c3650621169e38487070b4e19827dfc20f253d3df695984d89eeb4a1426f4f558bd6484c327499d8ac22672764c3670e113afe2ff8708886b180c04d90e9089e10d2649c6171e452ff61e882010b2d2e1e1938f7d24da06ec7c24b858bd24b52416c3e510592afe347919925ed14fe30986a30a7d2ae697b84551ded2a8e1e783b4943b1a9c36949bb8d123f7229fc5e50afe44b478f853f0c923f9c36748ed8992141a426c7e91eea42dc38487dd0caa166482245e389e2178a416c60b0f55178e2f1808b1d7d1f4622785d30a321ede41a86ec8f1f1a3c381478989d6420236bc6590dd909a60fb81a904d207520f0c1e10dad1dc63aa877122d91e1e12092188ef7032c8b9922101591d161ea80370082032c57d473f857e0cc235ac1f7050d166e5fe816719b9) (ReplayFast.packedGroup 6 0xbae46a878f108e1ebc532868f0d5e142c02980470086015450488a10d0a14342428abd09721ab4459830512820dbc179912f05621adc17585471d0a14447434abd8d0a12ec35b82f311652826285850d113228248504a5787d63ec2504c5270dca28241578f3e941312ec90183330c161a3c00c80550d0a21a42af8f65038629cc97888b8925f0d2c901492b808e010c26488858d4e12e2434c68f23764b9a420c051002a3c3a415c05300a2066a405c86909d621d23d4c3d7073e164a3bdc011043e4822399c26b0ef51ca611a8249088b111422085cc8dbf0d5c1ad831f05b9187608e80fd020612d4073457b8bd206dc56b8529037222ac8ec857b04d23ce431b457d8afa2212114c229129d171e01580b30e6516768cb849889e31b9c15b91d6878301940318594851315242e3843084bb3a7464f842f1d41083e1e083c91d5104b64b8897b0c0225b41f0844d0baa1b7c4c086db22f2400c4bc8849108a1f0c3f08f87025a1a94497861d12aa083c12e859d12ee0a244b984f10c8104b64bd896d0baa11343008981200621243f087b907c225f43948fe712ee17b48e09203025a0d34045894e825b25a4096895a8dbf25ec4b887a90dbe25d23d4c83b105625c44bd89750f5225dc2f0897f0e3e25f434984bd20b91ea64b887db12ea406c4b987e712f61134293880b12d228243d4480b92e21f9c4ba897b089a202c3d4c97d09ee1ea2405c5d50e3e25d44bf86df1076463236fc5d51255083e4aa8969041e1b7c4bd896d0baa11341f08601085a26041bd900306ce2124405846f17310a262ea844d07c2149c3008a0913021b6c8bc900312f2212442286a5125e1ee43e187e10e6a16c42e0884104ba4704144828b101602244a7865704aa0d3419986ef12fd28262ea86a30e3e25d44bf847f210a25643449019107624ae3e1892b104e25e2497c6010fc21f0c2269062925711543e187e10efa41d447bc3e10c0210c2468c26304c2391a466cc8f190e097c64f485d8d4e4a123f1c45520363eb43f187a8907f004433b8fef1f651fae1a482d88f9717dc10b808f04a51f264cb896306c625aa3e3c455089a295a26ec7a71fca1f7441f84dd0b3e1bca3c2c01100da2bec10286ce8edf378c637842f1bc11dae05c842f01451da6172892a8af717a4308846b0af619223abc179030234ea3a9d1a303663bec59c474d9fd217d41a8468b8d164352200c4011ccd1d1615990708e83179c39286fa836f18440db473d9f721cee7a593028b4f3bec76183690b4d07862f381e08ccf1a942bc86cc8bc31a1c80c43cb87c613c43d5405b8f1e3d2c85940599d9a3b843c740378cbe3ee2019c3cb08510046008885c8027174c379401191a2062c02d8059032a004c0088037092e11fc466813b09da00ca2d9cfdb0b5a199a2a8cdc70596377a2a7c67d092d14ae23e8496895319bc24b44618cfa125222ecd9118e6350220dcdcb1c1e14c46ff403380660f4e67492a71b2d0f2e1f38474853b2f6466f814719990a4e08a8d02841b1a0481d41ed8bc208320f0c7251fd1074602280410b9616fc143419f83f60f442a78590833b0f2c91a41919e92436c0ea412f86d22702091c6e10dce0d5207dc56b0bfe17643478fb9109220dc55f8571237d037e0e880f481bb1cf406e84a901be048c1e9841a81bf037447b80df08ba067a06fc73d07a603ec06e8191021e00b4254812f01be1d440ce8ba916fe2cfc01d8bbb0a422e841de8fc303e207bc5dc81ed1715067606e815d0321037e0c880dd02ba03ec06e8191021e00b4254812f0a4e2ea45bf8b3f0076037c5dd80ef031614841618ba1077a06747e1875712562b1c5c582c905ce2dac7a28b78833b149c29681df03d2071c5b540fb81ba1cf429580fb03c203ec20d85b30e7a2b8c2e1842701ba0644087802d09520fec0cf819d02ba11741e48b7f0aa22cfc0f8846100760a720f0c19101ba05745dc40fb825e1cf407d86cb263d03ee20d85b30e7a04bc57185c3084e03740c8810f005a0f5429385290526163498c85910d8a132495882011e2a03ec39d819f02ba47d45c58b6b16f22e8c11282c9077a0782149c41b01ba0644087802d09521cf409783d50b76149c2d985290c4e193c362859300aa018c03381df03f60a4c7a380fb0e8a0b5c3a083bd03391d060c8874101b91d1620d80dd03221cf457183fb0f8e1cec23083bd0e8305745d1473b833a037220dc4a901ba030c0608b7c852716cc39e812f15c6170c213819109520f5401b85bb0cf2171433d932b088e01d42698f73094e13f407680a7203a425c20d4191825e148406e873d0b662b8c2e18b2f0e76109c0cf845d164a042c03b83fb09522cac0608b31077a2ccc28a874108c21f2c3b487c90f0a06440ba8b17018e029c589825b044a0a4a3a0c4a9025e2cac29385290c4e18a459b933b16691cee06e873d0a570f4c47b44c5823e4cda254c0dd11ee067c3c3841b1666058c596441b81ba05740ad8b92833f067c06e41b581964ce20cfc19f168a0514599419f82960574593419d975205745984123818202ec58740fb807e00f45ba40dd8e7a03ec091819d0e7a2c6c0cf83d7036a07b420d80dc83db1b1c98f41b58a4e14a499940dd8e7a048c0ce8b1b033e0f5c33c80dd098a45b206ecb5316a207bc5ae80c516520444016852b0a4e)) (q (ReplayFast.packedGroup 6 0x428483f10036109c4778861243a014c0288017002a156c420834d032a04e41bd868d0d6d000643088d50002000c27e81cd11ea13dc0cd41cd91aa000c27e84ed033506866c28cb702ea38620cdc05300a20104021819b172e062c5cd418f82e2315a097c16f1b090136356929c800311f4495800307ce3ec402680470082111c30d85fb003610841c7921d1f8e23bc216800110da21c4437887316e64492000c47d1256126c000812f1122223497b8b71224904be23e892b00ae01542c990df109215c40978935224a24fa097d0df10921f843ff857108fa24ac0208697031e04bc49c418f8ba215847bb862d04c232d2097d1250a9622ba000c05700aa164c02380450082010c4478abb126e2b041b885631d5a32d475a8e531b06208c1de80b9039e07340868000809b000c023804107ce111c30d801b08420e3c90e8fc711de01344358931111624b41b88609109215c4029805100aa015c23e8fb1125624a48928aaa809b000c023804107ce111c30d921d1f8e13f4477812f1016248434b847d1f6224ac029805100aa015c0c784eb1246222448e804d1249063e449893b128a2524026c371009904be0018041008e006c7e38fe90e5e016623e84c90925006e2d885b7088d000e001891310f224cc285801b1296016448383eb025e3ec449e412f800624cc43c89130036252c0298051032a41bc0c584f905d60dfa02cc44b09ea20ba00dc00300361554483401b8006244c43c8933089613dc4174003825e2354285801b00ae063c0d0800310c60e8423f81d30a1a417c49584bb00b221ca0e9c4f710c5000e09781a110da063c46a850b0aaa21d40e9887123d221bc2868047008a015402b8485000624ac2cb41d3825e0684436855510ea1764343850b07d6063c02380450bd210841c7847f0a1a24ac439878f109215c4299855f0ac6156443741a1831e142c02381d303420fac2aa91fd1056097428684e3080610bc1dd8e0a8807138c0208c7d077724ac39542eb80820baa12ec8d5031e074c285812f089e06842aa83eb23fa20ac1bf86e5008e005c00a80410a2a05d40bb8517163e32c47d3825d0a1a12944228735077617a4210914f064a04e21ddc945210224da1bfc37f0a2a011c0208043189210bc6a1437f808e010402187971af106860d088d5031e074c227890100ae04bc00d83a111fa142c1bf850c85d70bac63c437f890a011c022892b20be240c25d868310d2157c2b1855911fd074e46a805300a2010c0ca818b1a8a015c097801b06fe0e840e988d5031e142c0ba81811f4e212c39b851f0976417a1d4c179030235121bfc50b07d647f40978555031e074c04d88d500a6014400b80150086065409c80dd08fe1434495837f170a1c9c4338d7c86ff2234837889283a72354020805300a206540c58c76834323540c7860b025e1b6c02380450036010402b83fb08960f841d0882f10b23b946528c85163a328c3df87c30a1a100c1bf83bb0606212424d81a12182437c7e983a90eea074a42cc44b105e0fec02188591aee10144218bec90b3112c41783fb00a601440ba884310b210140cd8dfe90b3014c028819b180920be020804310b1063e09788d50036015c432890d031e24442aa83a1105d215e02080431af632b40ba851c905f23c4432805300a20654421818b09ee302470683ff1c0115562858051002e00541f585f323fa4af42ad87871e2204e47bd8f0e831f20bc422873509f24202097c8d50a1604bc0c7855510ca2274344882f108a1cd480c8a5711e120be40688a88aab04bc46a84f910ae20bc46a818f025e142c02080430a1a155442ccd7b05d632b22aac55514ae226a2aac44f008e295c480855511fe3f4c765884490af20bc2858a5710c520be46a818f025e142c020804309ea112c6bd8cad0a1a0bac42a868920a6406425d88330d723b0c3c7887285d7014c02880471131063e46a812f0a16011402182eb110a13d4417886510b2423c2258d7b1c9a143442b818f05ce21cc74486c90d7120be097888511aa13d4175805300a2011c0208043105e112c6bd8cad1133066c786482f905e22f2442c2eb0a1614342428a571176229c0c7892b12051a361b7836911450bae46a812f00a60144023804105d61a344788863032a13e40c588991c0e10bc63c468d856e235409785270a1613d42ef888510ca14345fe88a90d1a1a9c1b790cb0d02243a44cc05300a201040218d7b195a05d40ca8e0c910b04bc46a82b70dd2149c28586e5211e143479f86b90e550bae2858051002a17bc95e8edd1e1d04be17588e911aa142c0298051002e00544978195027247f44428017002a04e41bc81d1025e1adc4398859031e215a35bc0410086062c22e412fa08a04bc42942eb8a160bac35b8873110b1434242892a8d6f1adc90188e88d73011c02186b890cf05d470846b785d6231c474850b10ce22e435b889890cf17b4808801900aa0d340e1854108fe124c36288e48d73121444246b786d23e9c4228ed324590bae46a850b05d62194488889d24060ccc35c86b7097a228448446b7866622a434285ed0d1e1ada35cc6850bda1a3c25d88a90d6f203417982b10d72211a175c68f0f1e211c3d782eb10aa1a1443384bb0d6d219e42a868511aa1e3c42387af0d1e142c43386b78d6e0bcc42b4867897a219c450c4850925) (ReplayFast.packedGroup 6 0x270a26cc5270cfd037e32a865f09e6136204ec5f10a8100260f187710e960274003800901bd17f610d82808b5b07f416c454d87b611da2a4c54d0f4114e628c92c30c5514de80d81311fd912fe1f3863f01963c54223442585520e32207c5ef0dce17347b68221252200a2205c5d3221e4bd2116c57f0c91070646c88cf11c60704464822d03822324467840b11961094473840f118200bc01891f711ae11f42649020881f1094473840f0f6a1ee47d6883b1f7510960f088dd097e2304212889d0f6a235c7618539202112fe0f088dd0be63fa438f88eb1fa621242b885371142235a205c1c111921a9c46780dd090a13f420588e703c22ff415784bf07d63bac8e5855b24ba049c475833310b61e0445b44bf918a233c46e844f005a11bc68e440b89fa23140158031097e230445383e10bbe112c46b840b0f7220ec41344bf805e00c41f584ff11d63f4c8fb884511ae1cd42fe422d91b222f40f088dd045a235c808871f11d63f4c42487b90fc212fc2af86c50a92175442788c08a93489c22a8897118112fe2a488cb09d212fa2a4c4fd118a22a425fd015118108b60f088dd005600bc01885d10a6e1fd43fb87bb0ef212fc7f486fd0bea17cc199887b118208b422a85ad081512fe0f084be8a731c7c7e988ea8383233c0e088d70a92228c29c853711ce078446e48a3914623043f68ec3117622f627c88e6917717cc0f08fe911ba1c7c97a88ea914713d427488e71196078446e85370ac21fb42c58ec3118a4bd428088ea8a93235c2a488c1113a237445381e111cd227629b91b30849152645388e70be607847f484bf91ba1c7c29b8b7311d5070646781c111ce17b42a484bf11d515262a49011112e13dc4604897a02a1b14427d02309da232a2a4c1e111ba4bd442487b9084a22844604425805600c445141c1919e0704465842511d63f4c42287350a9223141f885fd909e209c2fe88c0904f177c27a88968a9321243e18847104e15244604425909e109446083eb0bfb0e7c81184d10b0d15267ae91a10a49109601885df09ea14044628eef21fa209a0e0c8cf11760704460840f1e9e406a0e0c6e309d61a7406e85ef038240542de8edb073e157c46e85fd0ba61bcc44e883b118a1ffc3f083e70c3e152431585cd07461124223842500ea031c11b8f0e9177233c275847b0d3a23ac30287ab1fba167c419889783821bca207c5df081d07061998345067e0d1c44b88b710f6070476e82150be249b49394539805e00c42ec8538917315fc3ca48b388fe124a457c077027122b629e82dc8a6f174429b48a9805600c41f085d5089a102a453c02f006247da207c02b00620f8c277840e83370cfc0cd4537805e00c42b085369147115420448a1806200b41cf8d16913b13cc3798f4d0c81226e2f88215069249cc0e08edd24d914e634385388f83009c0d292710741162634e83a50c0e0f9423d87c10861147e56e851f15ed00460088588913300448d8476780221d9a449c011233114fe008853e831b00440c6489180224c22447c01124912236008924691130044907488580222bea43cc01123f521d600891d290e700448c7486b802241f2434c01120f5161e008858690cf00448e248658022432242cc0111fc1215e0088ed68e270044389484180223fea043c011010d0e2e008838a905f00447f7419980220662411c0111d9d202e0088ec087df00441f747eb80223e12202c0111f010aa600882a8880300447b943ff80223cba014c011005101b6008806c87fb0ff42008e6d07fe39a2200c40508010ff660c8c1707fa30523f1c61325711e5e04283f88f231b8c970477b802219dc15f82bd042a06323bac1db214e07ec36a44d9a026136236dc28516211ade33c866f0cea4bea346d1f91455075e310861903ad196e7d1818102f2352a07ac10d01e900d615b803484cf0d9413346098d0641021ddc61507750dfe2e4837e8ab3020c3bd4555889a23da2a5c4e90fc514ce37387908a3f13b456c4487856e1faa1d5c4870755104623e892a8807484479543bb87ce3c921bfc5b920850c3634191b685df1a6477342eb808a281a0e9c5d52531073e4bf8969067a253a0e6c347068a268a040c7351da60acc8c485a10619000e19f8b6e800301040238003000214241f884470c2a0204470419b82521042040c8d50102000c4778001008e010428483f1003607347e98849108a15c439a81cf03a610841c7918b03363ec449d41d38082011c001801b11de000428483f1088e218404081cd1fa6211439a81cf10961cdc30a85bb002e00543ce813905d6074c48242eb88fe1b9437f86f924ba19fc397825d8d7a124a0e7c4f92605073600180470082000428483f1088e186c46d4081800623bc00080470082142443083f1088e186c32a8081125a3ee44258737039a25040cd81d311fd073634381cf126a295c47f40818cb6000c4778001008e0104284886107e248740e68915111602041b8884714ca0bbc45641cd8caa23bc00088611f72212c39b81cd04ba074c479425d800214240cd891b0d0e295c48b41cd8caa23bc7dc884b0e6e21840e688c303a7115427b8856839f115427a8856839b195400188ef1f72212c39b80010a1221841f8819b00a601440ca879d024e011c021818b23f2073427c88b2839b381c6a3849d0a35066e00180470082))) (q (q (ReplayFast.packedGroup 6 0x5bc6ad4b459b4205dc6954ab593062612509c50714ea1e72508c2610ad527ae3138a13089e2842493c9eb1969165e1ee8597242a019c1de41218242249c55a4b3f8b1e2cfa5a1c261165102e606080b8818b02e406280bd180900ce1ec8497176600ca017c02d005e00ac5e94b3f850a3f642694b3b864a19fa59cc9550516253a535c3d90065266e2ed8bad092d2666227845514d515ae2b5899b0ad226621dec3cf1f9d083e1de820e966f32f4670818118752cd64ce8e7d1ade0b9c722499d933a358c1718d52933b0b941748e3c84f30b941748e3e84c309e4130456b8ad6267222cc5b92119114e22c8453130910060768400824315ac0904b2b82fa363a583cb2b1cad00ee01d8b06966716542c6820125812ca64c18974875331541d48d6e964300ec5904a558c4e04b204fc0c1013d1176310902c84c311741308c5b030234a24c8cb2919c9262e52a809e861b2aac4c5869315560c344c8410b821e042a598c0dd048e093411c8541175a1732597c3170cfd2cb60f481ef1b8d29560628a54965718a47414b2999b618a46754b2799ee18a468348039a02056460e45c78b8e200c82c4b25833a0e0c8824b21807e00f46a84b07807a00e46254afb808a07dc03645518aa20b1c1648dc8959b0b1c1648d4c957b375c6d1816f1ab924966ee8c9102ea357a478cb07189a05dc38a8c8a8cb7196c6508dfb02ea35d222bc45715790a4e08982928213044408781091a79116e02088f088af115c0b8816f186d115e65e817b18751146362873084f30984492817902ee311a061cf2d04f20dd205fc1fd04060b8205dc45b08ae114456640b9817202ec0618c1681732fec05f8dd681672bec63680b317f502d605a80b91641260e22a844f13052c6e58d8c76817302fc05c8bc4964330140598c76816b02ec06180b517912c7e154849701da247258ecd9b18fa05ec6a54b1b875237da58bccaf02ea35f2085c115021632fa40ac2dd0cfe0aa40d181a50501031e02080c700d9027e04f881519192c3e5878e6b1ce52c3e28b85131cd9281e4b48363130124e65038939186d2c360fe820305b92c1e3ab81751ab52bee05d80b5178d04b6096896e95ef25f42b5897695db2b1c28344ef94e213bc54c4ae389d620d2019c03308ed2b664768507070a1d9a568cb150d0e449a563c61f21cd26a632f89a8910f0a2c4e9487f910e0a2c43f48f7997e33740ba8c3c905320a43ccc1ef0f32043447b4abf9b7638440b78d7c904f189c145865f1392209c4e34abd9872331c0ba8cba94cb25d44b6897f12e2209c4b949d9889a2a023ccc7990521235e31389d911ae276a52ac0b718ed294e0ba8d32947b1ab43d04a29816e02f45e243b18d921cc20d6c1ad05510e262da83b10712125a504cd8702ea32e2503c17502f233024f5c17502f235ca4a5c6e3127525264d8828b1395251624792da928301540e2493f81ba1cc439686a30da6134402c86e3230524ee8c28100927305dc61f493781a611da259c4b3020924d624b8383111124c63b889d686ef17a41bb492f8dc6448a0f3c1e51cb207a471141e583d607bc70f41e383ca079c0f881e31c81079e0f28e3103ce396a0f2c1e503e607bc71b492b9b9e07946f347698b9a139493f46b7895a1ada3acc1f703a90bd608482e50ed21d6417a47f1853a057c3f84929958211542278ad08fe731c46c7817b1a7d054e0a7815317a10a763f9829c924b34bc6c8817518c10986130817f02e605f4624426188ba05c40b78c5080130984004492392b2062c50248ed8f3a23b2490d1a90931089e7388e2f1d16089c74a40739a12311466b8cc519ea0434039491d872600a248dc25b06e9245e409877c8fa31a043e849159c3205ac60649139c32054467649118baa1f843dc8407259a18aa29fc7230a7d243e2028f6c907f19ec41f490d8d86069c8a7490983fa08ec1564119834a070a089c113022e046466e45c38b8616ec223490780fa020c14149058a7a48345b6490398ba362c0ba8d2a920337e468a81451b69239600f88e483b306ac0ec48ff81e22e6c0b7817518cd23267ff88c9076923f663b8dcd04c2375a47bc111022a32f247ac2b3056a27d2479c6f90b6e1e72478c0cb00d901ce173807291d7239c982896a91cf04a40958a5a80170b2400548e5803a0b02471cbe722b2347a46eced51d7d1d4e02281fb00d910363dc8f870e6e10322f1c47b0bc50cd615983350ea5235e4f5844d13bd1f263e4836911ad1f1e3e38a55089e294a46ccda71b7618a46e148d7947a0d8453148cb8b7216c4998476181e61d82464c025004e0b02462ca29056227ea461c2b706963322375c59f0cb21bac26b44db87ea0fdc014440d87c6175422a840d09b523060c591f8917b0ae40e248bb890a1e4245bcd7d22123842454d1091ae9180e27b8602914f0fd43b348358a3a20d437948a381ba19fa450c71f200d22768ff91488fab018417f462f8ac22e9a301c3e308aa0c0e095818b0faa136a105c5d70dba082c301828b0c5e20447c393130605225e35187491fd64abc367484f8402081c16e48278bbe469c80d473b8e764bd22edc5db0925089e11382c513451fde10892a48feb080c0ff824e8f77179c30987210c911e065bb91ea881b14740a3840c81030ce404047798a06271a3b8d045265e26fa32fca770516) (ReplayFast.packedGroup 6 0x1c3438a81970c3e1b8c25d85270be2405425885411276453c0de812d048e08f4421910d226e0fbc074826f84c225b44ba897f12e62d4c80b412d8d8a1c3429386e30962453c268809d12761c7c38a81970be215040de87950a4e295430f86e3046a0d5439485cd063e0afc130886107dd02760cb8711058a09bc35e812d0a4e1b8c36284b1229e0e5c3ca90150e3e133c04e83df14aa2d4c89b84e50f2d0f7e5988355063e0fe204ec7110e2a09bc362812d096216d47818627202a11bc04e81bd0d7a149c371914f0be2134426783df14aa210c8868b77156e03a48c28b5087bf1b14258838f0f2a17c404e85270e3e1b243718333166208d41aa894b174a173440b899d07be2a444f94413866e0d1452742c584de189c362812d09621e5404e91dd0e1e465452a412d832e04b211fc965049d04b6388823f04de1c7c35e812d0c4e11bc2fb84cf08ea014437180dd10e60b14209914f07263db45ab85cc858b0374526424b82b2057461442459bb62b8c66d412d95f61c4438a823f04de1c7c35e86c9099e1b1437180dd14aa2a6c0968507233e23b48a588af042a3d0479a8f6d049627ac5c084ef058904b65aa826f0d7a03743718a9b229e12ec364871f047e1c5457d8a550d8a133c1c48f030e22189c2e8851f233e44cc47690db229622bc7b18f6d166a23f4122812c8a3f03744f2823724e2147a4f2c2e113c92d565d0826e93cb0b1c2c489e5140a27fc5008a030d0e194a5a9cb5317012bee388826f0d7a133c36286e301ba2bec5b08a4c95f709bc26780dd0e2208fc38f86bd0dc62a6c247914f15f608d412492db0b9a2ec45aa4afb8ee62d7c1d0850724ba122a54dc26f01ba1af4526c54f142f2084283496585ba2e8a439d15f08ea11bc8b880510bee093c5bf8255085206948a78393038e0aec439451f81ba092c11b85cd16ee2eb450b44ef92462e5416383450c522a6a1fccbdb0c522d721f6c26103ef2f6c08581f70c522cd2175c51f09f213ba122c18b146107de4b3856112c907660fb81d8847f1c4438a862704de133c08d91dd0e3e134435e86c90dc603745d3824503fa08fc8ca822f05d60fb42a7882107f10fb68a78bad070a451c1f6888887f3153c24b842305b612041fc801f038d091638887150c4e1b8c52a81ad81ba0344119824516ee2bec17585cd149a105c2a781ad092d2e9e06e84cf023608ec1218231048217341758b550a9e20845d34b55a29e2eb41c2882f07da2d525d3c54f092e108c16e84810f2e2e8e945835497430374268894a973333c46e58159181d09be313826f15cf454c39845518aa2134c1ea84b095b708cc12285cc959f2b3c5738acf089a2b6a5c9cb93173230940b18c309733057c0b08e989727302c6f9816b1c2d2e2e8f9809497032e045c5815b02c6348a5c5ce9902ba34425c4cdd30c5237b25c0cdf319d605a470b4b7f8b6e42c25bac5b125d52ade1548ab694ab2dfc52a8b7517a205ac6744b7f96fe057c0ad816317c52dfe93d815d02c22f625bac16924ee302252acbff24ee337a137c2850e221b8c06e826f049a08e45bb85cd012a284e1f5850693370484085c10b133636fc0a28d22933705740a58cd4821726446cc81511c2d0426085810884df189c388870d1336413c269838900ce3c0c826855d04de2df458587f684df266c3868711262e413c1c4855d0c4e413406e8a730bea2de45ba82851df21c5411d8b6704de3b6c5a8499b8e1a1c4406e931714e617d45bc8b75050a3be431387152262266c80a8a1314a9266e386871101ba4c5c53985f516f209cc371899b16fa0f548a784d300ce451c3b9879d0a0d2df624b847f0a0d266e386871101ba4c5c53985f516f21b8c11885cd0a0e11fc776899a96f31b8c8a592f296eb037438686e3023e460a5aecb5d19d6302c0a68d988fef17c43fb82528ad318a42b44b73879e0eda5b8c23521292dae8a7842296cf43d48ab84d28ad32cd44be856912cd2d9603b8b8896c308e49388b3096bf17dc2134b5d903e348c5adc15d02c22f925acc15902ba2f2a5abc21716ab22241aa4b538c522f6a5a8c261025929561308a549687385c605816719d52b8e0b38bfa936f081492a445f86d2117a443c887136d2ade7b880289563128c7814a9b9c3a39541648cf8952328ac5188a370baa1bbc27a92bb10752a0e5158455146128866b08e7705d238ea50dc94925262b8c80048c7918e113c46a4a19849647b23b9c5b70ee5285e1fc8481092d17462e985d1156d27be4e2828b135524a64948aaa8b132ac45488a830b122a6a212c425005123f66e68e0f11fa38142a389ce8aa31b148a042cb8d8a2842162c55119b233741628cde858f0b1c1658d0d0592389a163c2cb058e0b1467849e5942e288450d85891431278e4f089e313de16244f246ef8d121bba165ce211a020b2c73c403d807e00f401c8c82913f227c0fe823b20b619fa599c1fd24ae0a92508c3dd1f8100c681f83dd166500ae016803100562f72484d259037a125c8ed82a88e1f03743718909047607f40658b5903860a9482d82190c42453c3878286845309845088b431c5a30b41148e6e818b07e40ec40b9817203125a7c17702ea32725a6c4a3050a3c8255ac6db0a0611ba4c4c1ef03d233ba084c109197a043466e49838a06126c4c18ab5089a26225a2cb4502e6)) (q (ReplayFast.packedGroup 6 0xb540b0815d17a914b63138bdb0216400494984f305f1147e994820e8a1f0374313899b006300c44a28f64883f04f40a94391a4ba0d62164c15917f108a6006822900161b8c31383910ab617cc142835105924a7c1ea842709a6014c417870d0aa10e4600690a300160d6c52a42f99c1a0be45f0814719a10be60a2815917e90b865ac8c4285ab30640ac8cfa845300341428ef914aa189c006873101ba0a14388870d00161b8c1a886f716fa453c18e85cd1f6a002c1a8870d0c4e003406e86e30e2a1c445be914f057a0c742da8b3f045244c414191e28453002c1a88627001a1cc406e82851df22cfc386871500d61b6c37183d50b6a453c2698f03063e416c08f8f650451083e17082da83c72e246f9410b97b618a4085400d8d8a147c38f86bd0d92133c00586e30e2a1c442a5800d05aa47d402881e304172d9406e8497083e2de20f1c07723ca070606e8389229603be202891d084900360cb915d024e40541fd84cf0d5e1b8c31384bb06660d5c1ad86df06420c7c1618f3b24c64a1c5998b730a1e47d403180b1038a14b43e0882104162c840f18109041e07047e1879b0ea20be45838b2707220034077450fa02a1b7c79d928706ae0c7c1ad8333024e1b8c31384bb0aa211248af81c50a5a2084105c5890a1e2a845448aad13c626e427683e50415143e58a850f107a28d439b84f90a31154606e8b6a8a97147c29bceed0a0d148603c86b485c322f4170451f80160b5404b807b24a223b20afce0d1d26057c61544ef82be3062258c31b06ad116e1328e3485ab1c7c35e86c90016116c0cb8a5506b61b7c16a80dd142d106e1ab841b0b8a4ab222dc7150e3e1af436486c500161b8c06e841b0847065c52a441b86ae0d6c15b911b255a42148a789650b7221ac778894088031b8c8a5813a87fb19ec33c840087f3053c6cb43ed82a236521efc88905b50026173800886ff23fc69a41d78346075a164ca6b08450a76121891e82cb207c669814717c5054e3f8829d02a6059466342c792d20cfc4bf42c592d2062c523429192b225a419b829c84df1b14898406b80d645da11fc145028e2f9211ec16102962fca11dc20508b508de0af8bf6846b2fbc0ac8cc2813b30140b38e0c805f299456e897280170274313800b005e0374142861f0dc61cc42fa86ff16ee08e479880948467351c6fc817d1b2d07de46888cc805f002c04e85010e1a1c540cb86e30c4e1cc4539800f04e617d409e8a49046200bc1f38b5f08520f645a6843d073e48540fb412d84c204b2118c1250aa6134a017c6270016027439886e30e1a003c524850114e604f42fa86ff0e2a065c30f802f07ba44c42cb8577046608d4118844504c225f44b6897512e2152c4b94235801e17d42a1914f055e1bfc1998a4914e604f43fb82530aba0824221826112da25d44b889730a6e25a2119c5f50dfe003c30f86e316162dc41f98908805f189c005809d0e621b8c386800f14921404539813d0bea1bfc38a81970c3e00bc5b3823b046243647b28445087e07de1308f03025b15ac5ae402f8c4e002c36d809d0e621b8c386800f149217d437f827314e60a142808715032e00bc096877304a63bcc10b821306fe011c0ce82a9092d04b609e87291e8a09845c681f6805f02740cb86e30e1a003c52485f50dfe1404539813d00161c5430f85510a82019c02981bd0e522dc41f7826121b610fc8e68f0317b615a45ae400b813a140438a81970c3e1b8c36286c90e3e002c096802e835b0984430412d8bee0f9c047862701ba24fc7cb91810b9a04f411c82370466084c130812d232e153c4308b1e825b0b844ac8b53058d00be005812d0e3e134436484cf0d8a02740cb84bb005d02e629085c2805f1c5430f86e30c4e02e40179195035900be371861f0e2a02e4313893f221a24dc280802f22aa111c0ce8234805f443438a861f0dc602e4313893f126e14040178bad046b125c403826e81732cc412382390a9e125c16e88070de900f61f392448017002c096871f0d92133c04e8715032e187c3718a5501ba08ec12182310b9a0fcc1f38bad0a9e125c16e8f171745002e0cb800b14a900be38687150c3e1b8c22390db033a45142a78b8d1ffd002e38f86c90d8a02743868715032e187c371862701ba24fc00583e70bee3e5c5af842916e22de41aa843d229e0e4c3e5826110c22222005c12d0e3e1b2426786c5013a140438a81970c3e1b8c31380dd127e002c5888437087a10e403180b121b63c0c0ed8b71005e078c0848ba50666089405c8c27027a0e841a4803d172a248c377883b0ffe077c49c817916b1077e4bc897712aa48bc4ad403d807a37f412282d70f060a4412f826318d502e61308b5d12f215844bb400b8d921c7c38a86270d8a027449f819701ba0ccc09684d1099e1abc28080b90a9e125c241823505ba08fc8808b9701b601b40ef823d1732002c4918803059209265f081611a39002e4c88de30836002a11ec23d049218a45ad892714c909261fe88f112d908f65a18629048908d6280861f0dc6092411a87290b9a436c1f9843f228a04ec78183ec81730374280861f044a1b8c0ce8bad07423c0c2238027184e1ca401780b90212042c5ed8ba50c5236a45cc823d04b6097c0ee8d531b9a05dc0fb423d83e20a443cc878305923dbc68c412d8e3e1344362809d0a02) (ReplayFast.packedGroup 6 0x210c3c2419f833e0fb467242d5848249aa137c67f0d9e0b445de42378c4e14a429392a315c9067e213844082cb115c0c7815d163904be481812f02e205bc626412f98da05ec69d410981961e1205dc12f21c1006e00d80bb032e2c4c044c00b00774a5c16a401b8d46002c221850125da02ec26884cf0c4e42ac04491751e8649ac152845104b609b421684cf1fd2404400d819d092e12048f886cb021200ec277929705f205942298b9f181224ac2e340898016133c2218501215608940cb86a325da187c05d84d10c4e3fa480885b908b60a0411b808922b2006c0cf826e846f065c11b8449032e13bc4a7897312da178c4b844ef831e115c0b3815d02a22fc222dc00b088642ac05d8501032e116c8ac862717b6252494984ed0882063c22a865f12a1116e0cb8bdb12924a4c27682d4888702ec005862708861a8c28388f308a30a947c983568887002c28388f308fe189c23780bb099e1a8c1d843ff9a8a31dc0bd8d948763189c1ad83572592421415b8529076108de06d823707fe1b3a097c12f1b810f4e0b283d2888336e468e81451c19109e0ae814b19a102ee00587b301750dfe7088d1f028a36ea043c0871e3102ee00580bb0a0208960cb8224831f0dfc47f818f17350b560b28e18844b0bac6928e19028a370205dd0ab0016141c47982d50e361a8c37184271f260d5405d804104490ec6572884f0b210896283847f15b2125a05dc8f306aa0b0c313846f032e134426783b110420b4436780bb044a0904910422584223e2c1408237049a2ddc2e683f5111102ee12d8197044a1abc05d8b290f8e04a441489030532231c3c244278c4e11bc20d83b1015a3c6c98c8ae48763189c2378197175e0ec4594441b8d46208418b837487632c645a442d58d46002c148c71d25da16fc3ce427792ba257c4b389630b1625820fbc1f7119a116c731426f80662364085814511c508f69568356810f33f40a28da680673c746ee402f82ee05e4627400d82ba058c0a58ccc801700cc386800d0a02002c3718627027a00bc21b80870e3e0a1455a91f50ab617cc214831f03c703748a7408780662cf4006802f087a10e41ec85010e1a1c54005862708a23c0c313861f0dc603748a5813b227201dc9088087054a1ad492f40878b9e065c2249231027a187c3138f6103ba021c23b84190a9e0ca419981e3047a23c40c58948847b065c11e41e38c4e286c1224087827a187c7b0819708ca021c13b8a550b9e11241998627048a0bac80088351291021e0cb862714aa09141758333200225240fb8827129900be019800d0e1a1c540058627005e1c7c59f806b0a022e5c9188c270c3e1b8c06e914b027644041f789072422111c0ea85ed079e165c8f8402f8dc6002c00685010e1a00cc09680870e2a065c90c8b3d027a00bc0f18197243209bc13bcba505d605dc11a426f974a0bac10ecd47030231e2017c197027a00bc0f1c551063e2952017c19714aa0ccc017412da20202fe06e914a810f189c006873109a2133c01985010e1a0ec42288b972462309c0cb861f00161b8c05c914b02760fbc03b844701b6224c8f881f50dbe295203fcdf71a8a05f46ca40499baa05f46c5403380920f64006843d087210dc0cb87150c3e002c371862701ba01fc3988285156a134c2f9811f0b9a41e40198087073e165a043cf03202a04b203fc0dd00920f64006843d032e1c3438a861f00161b8c31386c509a21b2438f893b0836098403f82a524be13bc58480bf052101fe0cb82610c4e01fc141827d043a086402282a9092e017c043407f832e09ba024c1e300d64ca4313800d03c61cc406e90ab00162cfc142870d0e2a187c37182d50b2e44c42f6807f0092110c22282770ab901fe0cb807f084d0b56313800d03c61cc406e90ab00162cfc14281970e1a1c5430f86e30a3e01242218b131e06110490182d48883110406e8627167e1cc437b85330a1e0d42024c0dd050609f40248f610b96087410c80450dfe0d4490e82a9126a205228fc6270e62065c38a861f0dc6147c22188df00fe3c0c2f686f705a9147e0cb842784c209ba0f1c6e300161c3438a86c90e3e1b1420d800d084e1344267861f01ba078c28f8521832e054a28fd18109df479c290932483c7189c38f86c50d92003449f86e300161c3438a841b084e2c2420d819703c60984589815283c7065c0e781e302162e544ba84f91d25109e31386e30e2a1b2438f86c5032e140449f842701ba189c152819704c2460429644278c4e0a9413742cb8596109c0b184ee884f2fec0b58dda8597397c6e98161182509ee4a4900109d64a4a086cd7b1d1239346568009821a0022043c153010e4aac1ab426f96722f6a115c2cb23dd00c615b822a801b0034018800b050a02648fa8536847b2ce41224031806200343138507050a0fac94f84270be61cc2114c229047a308c0a38dae846f1d4c13d80da845305240b18236806300c4313800d0452002c03587310dfe17b428f4031806208a4006862723b61aa429485070e6211fc37b834b091609ba018c03116f909be388850716f21d9c3ce4031801a0f54269812500d608a400586270e6200c4901820e8063189c006873107aa08a4704834b0dee0f5413786e30e1a1c442838b790062467c3ce455396b6348c0ac8c308a97058c0b08c2085ab04845c94245848a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134402783d90036189c01e80d90236080c1558c7f1966140457e8142807b0374005801b0d46013c36786e30112093c3fa81a7091e138c3138507007a070658880d781ae29520d3c6cf05a62ef2044c6270016006c351804f0dc60224271850122be09ba044c627009e0f6400d800b0d461b3c84b86e325da1c7427185010b6217042dd867f092e11bc08d8253073e069a027c6e300361a8c12880dd229622bc351801b0dc603748a58251009e01dc22b404f8112006c128804f07ba1a8c00586e325da1c7427185010b76461c8a588af00ee494415e8f0f00a20702044c6a3009e006c37180dd2296002c1288627011208a44108325115d08a6351801b0dc603748a5910304a1022626886cb07ba1a8c37192ed0e3a138c2dd86210452461c24b914b09de484c100808884ef4a5c6194251832e094400d800b04ee051c8028b5f0962295213bc2510e36013c351801b0dc609dc271849701ba452c8a78403064a14ec1a9d283235909de0cb8251003604f418d8a5484a3013c36586a30036002c37192ed0e3a0ffc27185b10b7618848c3914b0016006c8ae84e3092e14047f5819704a20d4c814855f250604e48d6801f1f222cd432d827686a70d4c5944391857a00a21a9c7c711ae0d945d2425189ca497452a4073a48647d2027c6a30722006c1a9807701ba013c38d845d0415013e351801b0dc603748a5800b0d9e13441c89015171e40141a98077032e457431392ed0e3a12a441085b10b8218840278b25121a08a42778251088203bc15e865b00e5110643f844089df01dc18f813887231a8c00d835300ee1b8c06e914b072222bc22ec6a30dc6452c22bc325104204ea1c8c6a300361b8c06e914b00160d4c9768821115e0adc89d806317810d4e005801b0d460e441ff8147032e1b8c802855116be1b3c1928a5505a20d4a211cb171c210e46211800b0d461b3c5c784530e36006c18d86e3027a4a0c27184e501ba125c33f8b7907420b442f685f10721114e0cb8a5500161a8c367801b25da1c742dd88210b623fa418f82d106a909ee1ee8595040247ba138c169001a05446c7409f9fd61172043c09f010e34940a58cd6846f05140ad8db0828f0fac85440ed8bee08e42e640c78dc63e54156917f25a2141a05cc62704f5022629e889680e7073c4ba8e951bea145474d401b80e61144142801b1dda141c1f3861f0dc6189c05c83d9169a134c08f808900be107406e854f018e120c076408980e6428c04440b980e601ac2b0800b028e02e4109c6e32302237c1388236817301cc00d8eed0a0e02e4851800b0dc6189c1098b6722fe2cfa109c627203e115a0a3c073214601ac142801b1dda141c1f3800b0c4e2d7c15681470b2e0e7c954414791b200cc0a384ee818f45bc5bb907904261092039c5610e32006c7768507001601cc063846509a2065401d42ff903e0f4c0a58161179d03060608a28818f11941f3861f0dc6107406e8b771e1e3cd42bb409f810e05140ae8dc0810f244c6cd4073832e158438c801b1dda141c1f3861f001640143718087018e01cc855809f0172111c023816505fe2b1c8bf81cf07fb148468942ff90d2444a039c0c709a2133c2b0871900363bb428383e70c3e002c37190ab013e111c023851f00363bb428383e70c3e1b8c06390ab013e111c043819709a2133c2b087190016114c57e807311921b2c17f81f9250d027e020918100ea0ff2039c00b0ac21c6436786e3003640147768507032e021c06390ab08a62bf41f3861f085a02e4223809f02ca45fc79e81cf00e614866fa81451b61114e85585610e32006c77685070c3e002c80288df15da02e40b28f97167239846ee81cd1729031e2908087832e158438c801b1dda141c30f800b200a1b8c2c485510b161b8c2a8800b0c4e42ac04386cb0efe114a043c6e30aa2134426790050c4e1b3c16e884f0a5a4654063835702ca2bf459c80868b170f9c30f835506b62bf42fb8f3511be02e22c4c3e70c3e1b8c33d831706ae15de8b18ac68ad3059c0b48bf28ac3006c776800b0c4e3fac97686a3215644c480a86272262428c287856b1a4e370c0a28e1a89534804254871c8abb16c48d7409f813e262a296c24704720b7433d92710a9d110673a8ddd02c639821ffd1650e390436736810d016e32b21fbc3ff07ee05c452943f798ca05bc62a42f993b229c2148cc7b1b3205ec6a4422981a23d6c02a8784844b0154155419f84e23c6a0b5cc0502d637b20a9c19f0881006e005801b0dfa054c3718285214608943ce8fd10b6e16fc9378229122a37d2112c2eb1c323a6c0a48dc082a7002c17c82910036089423f879d07ee0fd40cb849716da455404b8152844b002c00d86fd044904360868e6c85230a4400582f98d46006c2688f43099e0be40a9451f81a21e12148c00b0d46133c00d86270dfa065c148851f126e11bc28082eb0452438228fc19708a5143e22d8d9b1a9605f46fd44ef983630d43148c2e859319b4976423f91f6048411f82c919ad116e22d8db702ee34da22dc1732091114602b805309a5109e2288cfc8037006c005842721460b5401d44278016109c313801b0db6428c80884578b2e114e46c83ed029600ca228cd270c52347a221c1711941109e00d800b050a109c3ce90a307ee025401d4427801608921f6ceb71cea18a475e42f981a2) (ReplayFast.packedGroup 6 0x401480882d503f612941d7830d047d0a1e06384c9083503b613080ec818f046c06380330942129418784ff061a477414382d5044d0a1e37086270be60a1c8788226861f046c06380330c4e12ec26491dd0e5e404480282d50782189c494830f1d922b3a1e7cfb504d50f066178e1102b2347a084c0410211046e31384c90e6200cc8ee811b04ed0ec60918b2f06a90a1e310933522c90766310821b03b20a1a187c30f079e113c569411b8f0e021a063c62700660f6408d9175018e140c80284c90e5d031e313803307b2046c281872d2322031c13b430f88aa0f3a115ce4904be098c6444207840e08ac0be817f18b108ae63481811a6d081e6508d7502f636da0d8c207228503de3b89327126103b64b48959130225e40d88954819b033463a8d4302f6364a066c0cd18c605d469840cd82e205bc629403381ba00ca063c4a70936034c8b88937083a033421684fd07ce10ec06380ed16962da45a080f71645033621e80cc8427038c881405f890a3baa019c213032e132402f8627006608ac0438277027e44ec1f691d7078100ce109805f200a131c23e80330dca3bac1f584a507620c3c5af403388fa4154264805f032e084c3138415006607ee87281fb0b19105623e90550992017c10986270456165c285422b832e00ca109c62700be065c11583d9084e04fc13b841522e210ec109422b87b2189c11541fb83f63e62213c197010d08ae49b827680bf037402f84c90c4e13fc397405f884e1aac23e830d00bd042e0ae893880bf109c02f87150dc61aac2658197044e4604211405f80be1324085842708fa1aac0cb86270e620c3437b8497044e054c4c186e30456415420b861921ca018c076410b884e1aac23e819700be0c34085442789920be2211d30704c1017e264847d032e189c39786ab061a125c02f82268837189c2b242938cf61dea0b5d0a702d5043e08782928833176456843ff91ea23121fcc5d30ef90fb607484ee87d30804482439587d20e520ebc1f503ad0f5619287128513181c14440fb8d0a03ea1e9c6e710f10f3e577844d15bd0e2696c8757189a05dc63642ff86d20bfa187c67f229613ba186c2f5027903b65bb80ec85ff2374187403f807e00e465342f98c4e1cba066c0cd253d0bd637390ce85a72fa40b38cbc85932f140b38c3a855744140d491f084e30b941718d5481db03b478742518a1214341f8879c83d72cb46e281eb1ba1092e125825082af44cc46f910d16260f9c779400d855609c40068ce90292334a006c00d02ae331a138c2ab04e2056c1fc42ab8556337c0068d0e855709c46f881451b5d09ee2e992d682d745140ee82b905b1057e0af854b02d509d64cc82f884df486452a425389b61e72128cbdf02c2346a113c3d305fe089c5f88167198d089e0aa815117a10276113809d19c9092602281ab01dd089e124815902ba30aa109c0ed24c9042e0858152841f05442b4408986ae0d5412382dc809f013c0448cec809f057402741c19c520bd20a1c55316850306060812505b5030616d903905bd02ce0908ebc80e71d341aa403d818202ca00dc33b067e26e2005c01b00161b8c01e814300e6487c899850100d6460410982c880e7189c005801b007a01cc0a186e301ba070413d8feb0c321aa4107822700ee0a1478742278bee100a107c6e32295082e38b867e806700cc1f6815d084d01ce0a1801b0c4e03740e0814700e60f648b8861f0a02031e129926480e7070401e80dd050a050c00d82510e321c6c06380730415031e128871b0382051c01e9015001603740358285003645743138507212e111c1e783bd22c2049412982ad041e0fb40e58033018e089c28a897484a717dc79a813c84a300f40e090150016006c8ae84bb1fd612a41c783d522c2196c2b5830d1d7a386c28a8eb8838300f40e04229833a2eb422341c180360a1489d8142834f04845048e1a828700f4851800b04ed035e38c8b3a818f00cc50489250c52108a044c1631a25013e0b48df4807b006c01e800b0c4e013c1ec91710a021a8c30f871d0dc6037449b841d22de0c9c93f403d818e00f402783d90d46006c00586e30c4e050c38d80d70112138c280849708de11d48af80dd07121064028842b112209d43b440898c4e002c00d86a3009e0f6406381430e36069c57e8088834f013c283843901ae189c005801b018e069c802854d262a48c491241a78a0e189c005801b0d46013c1ec80c702861c6c044803d0c4e035c005801b0d46013c1ec80c702861c6c371831b064e189c21b80dd0b9a07042fc40d7809e006c31380d709c6140482a846e81af013c31380c70d46006c00583d90286141c21b86270d461b8c38d80890c4e149c18d83270b9a17bc06b854c82873fac976871d0a0211bc23a855d073e4c52063c6a30036013c1ec862708a6031c0a181a70383119477c8a54834f1c6c283847509c6014424b8419112202220a1c6270381031e229871b009e189c351801b0636022609e84e30a02037424b846f08322de201ec03d0d96013c1ec800b0c4e02248ba80d9040a031c15540898c4e002c00d804f07b200f436586a30dc602242718501092e11bc8af80dd073e4b4444b841b10e50226313800b0036013c01e85070c3e10e421b8089049e080409e8afd1ebe451421540898016006c351909725d900f600586a30d9e)) (q (ReplayFast.packedGroup 6 0x20d689d882f850a124a3a9c17702e634b20b7cdeb1ad205bc6d6424b8316174c41a420f993235a40bd8dac835306a40ea4155841e2f640aa8ccc82cf1d4c1258ce302ce300a414c15d179907ae08990a083d312948a7414583d607bc4c481e9028a3672004c1f70012255a413c03300151f5e28392070a151e5687183e71e2a0eba3b6c6130c2a142a0e5c2a92041046608c8f670395178e126892f0ffa051c93745798bc613b427c898e8a63210419844418a622bfa171c85d0af21a9c23e83a709921f5a0d7c815035e28144e58a3108822a9a11bc2e3144235a41738e42829f08dc0a78d9a8293052466b438799fa37740ae8e74845709345bb87fd070e00a20eec22b1cca38e41328c9083ab07740ea457d8b721db20eec57d03b90b8e51082e505c6353a319c5e70dc218ca20bcfc91d1d04363ca84ed102900260868009022109e620b927484e309e41388d6482c305840ae8bc2801314442dd85171afe393c0048e8c904b411c94a81dc903f07e40c846338c661e060698780903b160480a48178c66171a40acaab103a28123b5c47d09711bbe3b5825f0ddd200e37392ce8ffb08e412685cc8fef1a9c45147f5910e2b020e0cd0f1cf607046b6414d984605346d7476b937e464c4e94151860205440fb8271137d05467318c9f1cfe35c40048e46807f36440a88ce0805b054c01f85bb04c600b428b8d21028a36f2016ce0719d2384c3b5802d244504562fa85f324a1044e06e8f3e822331e46e78d471bce00246ed410f821e044c6f28111022a339a3f8ca05066e291a182c05500a60c12377c26319011b1673d8ddf02ba33fa1e3c6c50ddd012e1e3804a87830f04543414d829a343a3eac0630fa919ee1aa835b2516446c33d82bf121d1f2e93884988f933d742cf89168f8f1f1c565845515c11f1e2278ad4891b301c0b38ce6841b3d4410688250b3e1232206c4ed08191f0634786810e79157688c855d13ed1e7e9498a9c8b371cbc80245298dce14a22c2d0152386407a294c5290c361a9494e85848ac313b42b0422d8bca08b2209c41313ee0cfc506440d90922114206884a8b0b1a94799831d10d619fa1cdc585073511ce23d84728297166c3cf815d0296332a3cfcdab1a09166e6c68de702a233720acc59b1a0a379c0ac8c1e8b37166c0ae816117ad1e66113831b17491e565018a2f05e62a7a3c2c5df14ed1dfe19d89ae8efb0a2c4e3477b83f61b4208ec11d23051dce15990b510663eb441c86d908f613cc94447718e3e1a8c38e85b11fd119a614d8ff90cd248dc88687a10ee51da62d090248ce319c43684679869a156a336c38f20bd0a261d28288878b01cc37e43978cda19e21c6c397071a4ba41d1855f07891d9e35291aa8eaf026478785c724e217a403d84208ea7092c70345058c2a1412359c6810d6643ea3a8c21b261d1d3609290888e53185c14d924e8e2725245544587873e161a1b3ced506cd1c3e7e388428db70d541ab82b903760b722b5c6db044d013e027856b1d351bd642188a68de319f434f4009816e0022052cf4901491bbe13a8aa88dd74bfc41b46db8dca16dc2df83eb24dd1b1613a91168d830a7410192548d6b0aa4249469f90d60cc2090c1211566325c56046798cf619e4451465f80d2018423a45f192fe25c44b9896d0f3e256203fc5f100fd149e293914a8b03160c2c0806c834b069498546298d8219fa30cc5b90b821932303cd9b18fa05fc6fd45f18be205cc0b78d6e8be336cc0bb8d328bdb05c40b78c4e81eb0b9407a45e3932a13cc4c6441ba3ea295210ec41b043a4b2a2eec681246517463e48a6312d60dbc51343138d120acc18945c781a6171c8ac45bb8b7632c22e1c5c31755171e83c91508b8b3aec6c2849d1d5d170e28b8bb48b7732b428b8c78892319bc248436786ce3c9a29ac5350f3916d623f8eed25c5165e030926e8ad7013c70c815b1a491446587911f0a22375a19ac3350ad5164653489fb067e288a288c5111bb1162e35d867e8b13034c89d457780ca40ca2b5ca3314ce267a26fc5b9050111ce2ff847309bd15a6518808b01e647e45f5816317dd159627b84ed14dd15862ff87fc8abb446419d89a28a2711bc277c4ef0a250cd619a8a4a8aa7179c37f454b8a964a3a28ac3451409086610c8c9283f70bf40fd41cd839a26e41a08a0c8037006c4d38347149d144e74b8df10a2e3a4a008c0110d9911ae236846b00d913be27785130a2a3a422a8c8b30a11153627c84f714f1152e7598e150a22384229ec6e51f6d14ee87a902e8a5b13e42768aa08a4318cc8a844ef9bde14446f644158c66105226dc5eb1f3912a62db85bf0c9d0ebe30a8463075e2e4211ac2351a8d128652581311539123e54c84f31559115e5d282e104ca115a22ecac114660bcc50542e185c231e222cd1510c9d115e6088cf302b2373a229c6ad21b91106158836d0d3d10e62f485cb04421164214846d1e1d10ae39890d6883b184c92744158c761732119c4150465106e20d817702ea327a20dcd7102f2315a20ac41502ee05bc6da44159a6a05cc6b843c1945a0bcc4ff43afa40a111a14fc29f054201b219ac36314650c3e27c90b4850f1bcc37586f0847f2e4436285e9236907ee17d806c82373e2477486f08047007c01140c78bba0cd2019c0dd0066189c08d80c7099211f48ee84fd050e) (ReplayFast.packedGroup 6 0x1bdc39788170002070407d83bb24160c740cc84ab0a1107063738097256a06bc110876d090a0b820d7d2b525c61db2088c60702f205cc634404b800a012c016404d8bd21b9c22c864f042a171a025c00502ce003c373918106b608541208247049a044404881210e624c3439587111fee482c791867b22a249c42f18043008a011c0268305009504860cb8005010d04460b3835b049a091c120800f042a001437391811086109c398930d0e561c447fb911b25163cd43c08b7724de0afc149882500c20c24115802901fa48941c283f50097150c025410d8c2617a42e390f10c9d03ee285800980be1432002c167000a045400780090dfe1b9c1a692510be6166c80287110e1a0b4a004c0050aa600142f38167001e1b9c1908787069a494400486130e421162004c00f000a1b9c190831f0bce07ac1704005832e00140048731009d0026002819702ce003c373918101f64c3439591e50c260024088921923ea073403181c3021a0c24277410d832e457418082850d8a20dc27f810d03ca0702088c5eb1e6a421c074822881f7001412c40098dce49942c4821522a100160cb816700ee003c373918106660c6c1ad8247000a02440048731035e03ec088854b1db61cc47f5819712ea196c071822923e60e3c090823081f7059c00786e7230200240d78731000a0d6c12381970222152c76d8aab140a03ec556411182ce003c3739181001204440d7c731001e0c6c199819722ba196c4ac897d12f61a1441381970e62196c4bd897f12fa06444c084f90d1e1cf2004c167000a003c19086e7001206bc39586130f9506be004800f0dce0014190816706b6093412387870666065c22c8613035e1944217854b071e3b6c20c41af801204460b380770b39002600786e7000a0c8490581670f0e460418d8ff706b602441268247032e457400483c10e56184c32692430bc644d491884a3104a114c76d804a816307dc4aa404b809614b40cb821d04f60442025c197102a25d447b821d02ba1dbc3a740099fee1b9c22c86130cb60c041798e8112aa26041b6895a800b059c1ad82470f0e003c18d81970dce460489d858900c202c418480090e620014076810f0a9625d455688cf14e2196c27d90eb03ce3aec75b849b009503b68ae82850066196c4bd400982ce44ec03083090b120d6c1268787001e0c6c190819700ee1b9c8c08ff703d203b43958613049e200c272923105d6209400440ed8dce46047fb81970c9e03b4328854b0c22157c0d741e9863e1b9c0f48bb3092d10be7c1842109ca142a1e0c5210b11093e07190eb09fe04ea0e3cb75049e2dfc7af81c682cf059c1cbc197044d0bce4ac897d05e6256a170c5091eae1432024cb45009234ea0b3c00f0dce0e5c0b3427b972a062c4aa897d12f225dc3fc895a82cf065c0b38a5484f31b9c3a8863d0b99059e00786e702ce09e413d82c90e1a1bdc38882d3a29608a440142c9832e09da13dc1970e5e09da13cc167032e1cc413b4229810a139409d40fb955e2a9407d8aa882cf08a496e800f063e1b9c0b381eb0a11059e00782290bce139440186150a1a4b5409b80af06420c7c0cb86e70df210542558166801308740044167860201cc04e816702b210bc1e04229801e0c7c1ad85eb0452184c40184e5172e48c41c582790f22141a13cc35b0bd6003c37382290c26484440184e50276038c18d8321032e4a04281844502a217c2114c1970e5609da0e0cd6d193606040e0416f82de13dc27c898683b72e94039815102f245742468e1283232aac32d8993132a09ec4cb416f930a13ec4ca4161886e10520abc6310c72200a0a8c073174a05e40c082d3043901ce17081610591003e007835100e505160b78753165634fa098c01f002a007410b818c824704c44b940ed8bd6184c93780d30acd003e0078073832200b60cb800c801f01cc0a8872f0e2203b41aa85f5001e048c0c88197044e1ff45bb802d0a0609e4295402d82460d5400785f500e61c440cb8191044e08e43c0824117b61ff40ab82470e1a1c5407685070bc610fc0308309050a460c0a5810f028a09840868815005a24020a8c0ed06aa01cc390850908fa142c3b6800f024606440cb82270bb6125c24982410472055c3198b6124e208a42539135237a160c1bc814b0cd2076c130810d02a103b61aa8073001e06440cb879d08fe03b439784ff09260a142b540ed88fe124c1aa807303221e741f887210a1a11fc776800f02460ccc0cb84c7094e089c24b87d30482055c8cf91bd06f219a407643fd832e00ea0c8c13d03220ff4293872e832306441a8855307fa04f4395852789fe06441a8855d032e29548fa926506120a14277c4ef102a1b121fec19106a209660cb804e8323065c1fe819115ce013a0c8c3fd22a621e409e819707fa2954272930d0e5613fc280870d0e2244cc7fc8197082617ac4578077004604fc06e852715b609640c884990b3a0e3c32684ef0833157c118caad08322a920c8c197106e08c403586c503221bba43cc197009e0ff61aa800f0bea0ff4039872f10e71c343888b7887fb0d54007813d09ca04fc039872107fa0fb411c84db03d614321fec13f027a13941aa800f00e648dc390837b032e03dc5d2414f8c6a18f4979414987fa053c0a48cec82eb34b40ba8c5e906f342c747815d1bd507a606e81e90509))) (q (q (ReplayFast.packedGroup 6 0xa721fac0dd08010f7e06e8a1887ab03745b843cf81ba2de21e4c0dd121d0f0606e92da8777037449d43ab81ba22ea1c2c0dd081d0e0606e861c86db0374938434f81ba14ca1a6c0dd17090cf606e8790863b0374878431381ba2ff20c6c0dd03190c2606e8f96860b03742ba430381ba4b52170c0dd24210b5e06e92d285a7037496842d181ba45fa155c0dd25190a5606e8f228527037491b428581ba3e92141c0dd248509f606e920a84f70374842427981ba2dda135c0dd04d509be06e863684d303748e840e781ba039a127c0dd2301093606e9162848f03741ea424581ba208211ac0dd104508c606e8f6c845f037479a422b81ba100a111c0dd0b99082e1b58a3883ef226c0f341f3856e14c20f7c5e923b1074e1f081d3089a1ed43de843283db19c419840d781ba1b8c06b410d821a048e091896883d317ac0f441eb8bca19320f4d07f0fc62e1a0f3c94f068e25fa0f2cfa10cb5076e0018a3283ab473c25b41c3879625b20e0cf050005032e78d80dd01960f3a0d7c2a524e614ea0d4cfb925ea1a6c4b0419f87ee067c03f40a5813249ac03180a4834b0cfc525419d8efa26b2052d10d012e026413e801f014906664bf834512b106461b789be82230d74088416f8eb207520b3c3390625058610a843882b33f8c925407184d201c20abc4812139053e11781a482870adc44c414188ca12fa08ac26f0019041e276830281b303641ec888481871e3416c40b5867a07b2051c05700a211c2050c87f11c1022639191a480e7002c55d406f80ae014423b404b822a1bfa01ec0e3115d00e601c8007001900e6025803d007101ae3f18f40807b001c00290990dce0adc03b8f170079012e01c8077000e001409f813d02724a0c271801705760f7c01ec4930bb604940b34039800e2952015d12b05b9001e06e81970096001c3708ffc800f001c025802b1626089a015c02b007a001423e8039056e0d2c3c8872a807300140158007007a012c1ab86f7007201ac23e87110f224ad45bb82b90576153c1c992bf1e1d01ae2da847d000a1cbc2858817035e1db41d5870f24162ddc44480888073001c113402b800e00f4025800500560adc1a58731261a1cac30992ad0e1a43cc2e590850d3e11fc02a8043008a0144283827904c2214c7e3816f03ed00ae01e804b06ae1bdc00382510e221c3439082270b8e4ad45bb8f0f0b6a051c7d8806500a20a142bb850708421ad48bd82ab088d001e01e80050056001c020807d00d60d2c395803909fe48c442c406b807a00ac003918100960d5c09e86f709ca13fc06184c31749001e01e8005005611f401c834b0dee21cc39783790c4e0d2c85081eb22ba0aec16883ed02a2053c003402b807a00ac03e9181243e01040028f1700720d2c37b813d250621cc27288890e5e02c424985db092e4af403584d307421ccc30c8125115900e602583570e561c3417a402b800a00ac1a5803d0dee21cc397806f009600e441791f480730014015834b007a1bdc439872f00de124c002802b069600f437b804b007101be07584e30a0a050201cc873027a138c2ed849709a604940ac8073027a1394941802308a2457425d80050e5e14340588627085a1854940808307422224111852f05ba096c1f4814303e60de40ed80070c8e111c05a809d1546028c1e485450e961eb42b64007800e0562015c04b06ae001401e872b0e1a4214271914b06421cc4258850724b608a45cb813b085a0584905922b031a201c0ab806f0bca18f40ce80b500e61e640a1824509320274015803904c602841e481f1077a1d2c08382d6821b04ac0948a44813f027c4be40ed896a12b4842409f92ea12f44b8403d807a021a026cea30a2e3a9201ec0ed009a0644025800506ae0adc13b8b130f0e49448fa9265021a018c04f83870e2600f42a5404d809a03b67f4811504ed01360c8804b06ae09dc589878724a247d4932838700c6013419980ed0a962aac4d88713155e2ab455485d71ec2188c375404d809a194430887a92401064602590970962401427192e304ed059e79f84d281eb0dac1b28a26816324bc170405d8bca17a48a683810ca100f679f8284800f01cc5d2824504c600f40f7800700b902262e585c10b9203ec869850880e316e40d4403d848a07bc5d2803d02a201cc14a805d0f0601c43aa80f517d220a411a404b832e00141a7804b0e561cc430985eb06921c345bc816704822f6c37182390f021ff40c8921b261a4604141808905a2187433f82610af224040cc81471e7e02c20ccd18124de2ecc058c97512aa098c2dd4089a302022436d82bb208e02c4130804301fa10142cb40b18af202c20c8cf2309c21bd20b3c005069e012c39587310c2617ac1a4870d16f2089a090c52d091d012e0028349069e0b24025915b256e3ebc044404b800a0b24126823902420d2404383ed0dc6012c09e914b0e2e003a090c197059200141a7808700ee090411c824d06920ccc09f8023027204f48c083ed01c603ac8a584e5001e022409083790322059c86384fd0c4a447440f901c82cf143421d854b106a1d34210412185c21294249404b8dc604f497984e30415003e3728f28800b0374002802d0332012c0078197069a00140b386e72302048437b87110e1a1c545bb8f0f00c20c240a5842305e50666007804b000a059c090834d0dce) (ReplayFast.packedGroup 6 0x430982b70bd21b8c00c80438d560eac19e886500831224170813a803300043098b910bd2192c32783db08da010400c87491fd643e4418866f22d242645ce83950ab21f5a00cc2b70dc6006438c88a2803300043098b910bd2192c32783db08da010443380188083000415b86e30d4609ec3bd811310ce141a00bc001056e40ac2f480410d4615ec13d814702d6219c00b404180020adc81586130bd201048be9273065e05bc93e80c30b961e342b682d903fa0a8c235863f01f21922020c04100021b8c30985e9111e0b8438c83f480831e4c15b902b20fe0adc93e878d05b500662f486e30a0e051c5c883af04fa0d3411080190632024c7f5845280331b8c13e821f00e21e8c1e8861306122e442f480190d5200ee13c845280330adc3718fff0ada030a00bc6e30d461c8c56b850716f63ffc1d7401586122ce2000c8610076014c0288017002a0104021805500ae0654066800103a2006423a843b086e01bc280823102760a9c050812e8033014c0288195002a006478780a2803300040298051032a0104021804501f61c540b280010e321c6c0668051002a006402a8b9709c60c6c141827b012a071a07dc0cd042a0004373805300a2065400b80150082010c130822901462e2c421836d0e22196a022c0cd00020744028803b04490006066805300a2065401d80150082010c02a805701f62e5c000847708ea10ec1418f0f055a056c022887f07120c6c1654045808a01042fe415b80a2015c01d80fb172e000423a84fd024e162c4a3891923f222c207dc03b11c200ec020805300a2065402181650e5a056c09780fb0001056e02880cd0076015453982ac81f7033401d805100ae11d421d843700de08c42f9834f10fd033600b8015027201040298051032a010c0b2805300a20654020804304c21c5412840a3802e005411381390082010c023c22714aa0c6c0a8403b9056005c00a80cd0276166c01d8039008e13e427d88f91f8e104428640478072033427286e501f6028c0ad817b008e06dc2cd8627000221bc2c184490d2e181428682d709761ae20adc0a3008e010c01c81b7019a139407d8127002e0054020892d11f21a5c09c89751f8e0d3410e890b1116063c0c3809b02b6310a051c3fb0dca033427280fb007605ec0238039036e166c00b80150272028c43782850d2e18145db885082f703342cd8017002a0104021821d034204e40008327081d03ee2cd88ee819b166c07d80cd126503ee0208043019a2184130835d0076011c01c81b7125a1c14422873501f623e40bd84fb222a220207dc59b1f8e03ea0bdc59b04220df2066c0390b3a151401d84f90b36014c02880410086015402b81ad10ee22d4066818b02f622542a382110c2e0a44441857f127a1a1c7ef88bf0436064c7c541ad835a0d742ce803b09f2166c02080430d2e18146f48f69108a1cd418791150b4e03340c5817b06fa151c10882910afe26ca2d3c86d10aa22e442841ad8082010c0d6459d8072011c0db88da8b37014c0288041008621840ca80390e4605940298051032a00e43c986a3002e005409c8b970b2f0c94122458b831623520c9c64302c905ee0228041008605ea01dc8e9002e00ec00a813900a2014c0c98041008621842c5872502c9162e0288053032600e22a9c613044500ee01d834b0aa500ee029805100aa015c01d8a73264500ee01d805300a2064c020804302a2218201dc05300a2064c00a80050e821c94876831b1e1e00ea2c4cd571c96127472842518a66094216bcef70e0505ee69c8c6b02f63622108c2110536185c7c541d186e6074446582d68b0721c47e38862819b011c0208043019915de30092288aeb1a8c38f86d0872303a41c881388adb15cc943456b9112228a2b3c7f50a41153e30982948847451c21144d796e645a436640258bd21c8c35186e30a0e051c2318025075d00de3ed8849006e135a26ec65909b90ea658d8b4f07510bfe09482fe8a7b0de46f5404d809a37ea221cdfb088636da299c02d2142132400345319baa322c0b88da08a5f1c7c003452b92f60d8452545278e3e0012051c0a30001148615283868a2f291c3588aae8a0b065c01c44ef8bce2aa2270c4c90015136e27f800a89a71c8437c44cd87c611ca23bc05100ae11dc0004387870e065c6ee44bf81c6424a25bd10d049a2c4a1c3c189070d04c62f58130831f063c18d8f7e84f317a41f38615172209e420c91e68963132450e443f8c421c721daca0706de0d84528432381e63602012c72323b2184c5bd87930dc610fc1da8fff04460094013832305810fde60083f6895740d495040e781ce04121b4c47d06790c4e353831286730df4196408186d20ce42d380811066211476844a589d616ca251c71f21d9125e38f8ec684d31a9c13441558d461c7c976414d82aa0532247c635044512363408742845f17ac11740c3a4fa4c2c06144598d4e216413d42898d3a0a2206ec0e31ea640d4266400f81ba003a076c0dd01d904c606e813088a703743ca411981ba0462058c0dd016100e606e803888a30374401411d81ba0472222c0dd0ead10e606e8628885f0374360421981ba0862211c0dd0b150ebe06e83ae8833037456d441581ba171a207c0dd0829100e06e853c8803037426d43b181ba0ec2186c0dd06190bd606e82f487ef03748c1429d81ba)) (q (ReplayFast.packedGroup 6 0x2212c29f048900ee2f4803a84630fac11884d12045108635186cc882f10b424d850686f71ecc12942d586f62e9201fc0f706f600fa129c3fb04a6062416a8253031209da16ad251010d094e1fd82530116065c96f8086859325cc51780f31519094e12984f71361094e0cb8e18814b094c0528fe90bce40140cb82971c3213dc53b4253814a13bc7f440a58592029437e834b200a40441bc882704a50b2600386fc814b3fa42f386fd200a09cc052858f05aa3d0c13b40a5882e3fa42f386fd069640141398387014a03dc3898ea709ee26a2052d00504e6029416444179fd216c437e871d0d46001a208c19d1525074e30081d286c70d8c44e41d583aa105a202c79914a90f061e0889e87931a0c77143bb8dce0eea1cec5e709a50c162f58304817702ec11941d986e607621c6c4810719068602181a084e30874138845712a50e4626784d100310cfe2f48420864b0e7410892e885cf12fc192427184e20b9a19ed07908890c9619582bf2125039607e81030912039419e40a98e46199c1c84075872e093c37186e50a120e5c1278b470dce1b941928075015223ac00384c90b86065c5b14325872e2c4c1929111049e1b940868b46864b0e5c452824e85cf391c1388d7105ce39fa185c3db08ca0062171c5ef073e478480a83e708523e0c1bb80d307b64c8c2ca826789a212620ead31102ba05a46f5419b832e00fa091c3811e1503d635589750246066c23e84ff03aa099c002800704f603d44738dad199e05a46da426788fa1aac133813c83ab066c23e86ab03aa099e13d800483ab246c091419b89fe066a0e0c5151559066e371819b0e46140c785838105c5066e091825b03360e540e08a9903aa04f41338713092e0f12133c1970a06096c4ba82671b163c6c62d809b1501099e4ba82c515020f2413385cf08090756091819b072a065c12d897521da1c4c1528bdb032e140c35586e3205207547eb8389095a0bd20eac32504d107062128974833725d42128aad15522a64091897509e6174c0ea8a4703360cfc1b284dd2015048e4ba830b0246272c27f850515521c8c57e81c1148d048e4e58aad072a141457e8122861713fc4e5819708220c2c4ba843d058a239c09e8a61072a366a21ec6ab1f260e545564411861613fc52386e912ea10940908410884b04ac54c4411953207563558a1503aa1a2423e827b1409070619f86e902522a6409081c114610b0605f82c086170c2c091440586660cfc37d8aac87ff0a6c2f586170e4622ac394864515ea0f6c7ea43f585c20fd21f9c27b06f10fbe27a82d70caa414a153c71f032e0a9c413854a87930d941f281330f4a198c32b865d0cca3dd2179c61f0611050e7d5814282970c04179814a8777120c15f88a2875f0f9c1a743ab8256206a0f5c57f03d50e9e27b8ff0872b1c7c28242539242124a008c25300d200421c8c47d1e1613241c0833789723d1c1d341718d0212f4829404d824e06240b8845b02e63284855843d00990b460418eec850f13ac1434187825613cc339412389fe04f42994009801228e43138679001226041ff8379032e294455783ab076a04a484d818b1b221e9c09e87630722275c4028185151603cc27e8a96801319e4370818712d2256c4ac869b06c60cdc3a2889d12aa049c09182d10011061e2ff867906f2189c22f83950d363dac4228ed3030e0eae199855a830f1a6c0cb8b6f058a291c6fc84ed148a3bb41c8812713823b7c0c38a4309fa29021cac9f3144a0cdc17fc2b305fd0e4637082d1200a1cbc02c850c86cf0d9c384403f92023f2c01f438b817e22ba10bc21707e6088a1c2c0f31acd0db61b980cc859732bc88380ff20522afa156c16323f10aa627483e308aa2442153c71f0df907a630981e885031e7c29040538c2e0adc10d86e70bd608bc14d90cd247a41dc029806d2266228c51e8280823f047c1dd4161832a0e4c0b0429f9dda04dc8ef800083d349cc37185eb002e0b840f483f4841b13ac340820c845717a41154117822e43ba000c00107210a56000856a8523000422c41e9800207a206cc00101b1094e000877a839700040e5424780021ad211ac001103908c60008586844b0004378421180021602008c001002107ee00081fa840b000414f41fd8002094a0f9c0010a3d0746000842481df000407741ad80020f220d0c0010709065600085588327000441f41438002050a0c6c001114d05ee000853e82df00040c6416b800222420adc001111d04be000888c81f7000444440cd800221d201ac0010069030e000886a8147000443440a18002219a04ac00110b1024e000885680e30004123406f80022102036c0010715015e000823480ab0004405405380020fba022c0010fd5010e0008404808300041544029800200a200cc00100d9005e00086e3002e1c54386827b0bd221d4020800110ea21ac00c4041800209ec30986e3008207ca00bc0170c26010c231804506321c6414a827b08fa141a022c045002d010e15b86e300aa044c00b80430c2617a432780170dc63fac0294055856e0da400b85e90c261b8c02a8319028e088a02ac5e90c26193c32482050f261d247f5866f0f521252029c5e9063a051c22984510a6d014615b8368808b1e4c00340438c261b8c18c8295003309f4283401780020adc2f486130dc6006402180168033) (ReplayFast.packedGroup 6 0x25ec30986e3006e02d44b8847d09961aac07489770bca150432683c1040a477408a40e992fe02d44b884c912fa003c25d89730f1220e43d783c9156225e205ac97f002a25ec309800f013e25f439184170d4605ec4b789770d0e00ca04fc00f12e60834807896d202a25dc3c48563107225e43e6849f1e0500de00a897b001e25cc0328069098e0f641ee84cf064a25c44ba897d12ee00dc82787bb12f225fc2b1820c806f131c0078508806713244b8801512f606e426884cf0066027c0f9803712da17a40f78452806f25fc007803712e5027e264897112fe00544bd800f12e608fc4b6803783ce42fa019c205249d005600a800f0066002c2844033802a027c4ba803712de12ec0078973099200cc4be855b12da13a455c8496813f25fc007897309e600dc4b7801501d220cc761809f09c213240d48980813f25fc00a897d0f822604281800a806f005425d800f12ea00dc4b884c912fa027c4bf85790fa1027e00a803712e200cc2648975089e003c4b986010976156c4b685d509d214e428c8af705521f9a01bc975001e25cc00a849b00162604276882c802b027c01b897f001e25cc42f885b12ea15e4074883b106620f43e187e11f5a3b0c39b80b712de005405a8980816f174c1f2860107f2113c2bb8641086610c428c851d03e202dc1df811681d3003c2bc897f0ba603a437940159f5a027c4be86a3001e00dc2bc897f12e61b74281897108f6206433985a9002a1c540a589590d121a844ad414b824e0434063c22504f500560078973006e15e44ba8fad1032169480d896d0ce6187c04f897d0d4625fc2e986cd0abe18b40868afd0029027e01b86270d5e1cc40038258806f027c063803712da401438f8250806f003c4b9809f12ea13b42ea83e306f6115438f89810bfe00dc1e587b912e2412c203409f818e003c0a5810d001e25cc4ba84ed1b7a14cc04f414b818e230c0cb814a818f003c09e80c713020e5480290ed04a625b2063c00f027a049c063831f000e1b84007897304d225c42b08974818f003c4b9855b12da25d420680b59f3e256a007c05b001e116c4bd400f80b611fc0ab896902c21a8c0bd87930e4625dc1ae800f0f3a3bb40c6837512b20ffc063894e801f016c0b087930d46184c37280bf001e08ac4b6400f89ca049c02d839d12fe05840bd89770d0e176429186a3048a0abc3c9835d02ae25a44ba86d90c2614044b786e507c213d405a894f0bd60a4c00789550412183c2d78f2682c3055c02d84ff12e225d41ce897f0c2614044b7897d013e05c44b68eed20ae17a44bb860912f21aa41e7415780b613fc4b88975073a25fc280896f02ae1e4c4be817112da3bb40b0854e82af016c23f871902ae165c273415780b61c642728055062e0912045c19904f60b1a02dc05b011625ec4c0897512fe13e40ab87c112e201644be408b831225b4049896f00b625ec23f825102ce454c045894e82cf0ccc02d897b02ce25a41b189808313059c4b4805b12f6260477684750ab5059e539894f012625bc02d897b08fe022c4b6829f0a19022e1fd808b089a4b8c4ba846f09ee30aa049c98100b625ec2ff8975012613f44b892f50d3221243dc87ff02ce06244b48a73129e06544b6845509ee022c16b8409097619b20cac55b0be608c429483af03bd06260b3805b12f6260427e897125ea211476983f108fe139c093818912b209cc4a792fd12b50626159836712aa3bcc23b416789fa25c402d897b12ea26044bf84f902af25fc97a88450e6a102c074d08112ee07dc163409392fa024c4bf868112ea016c4bd898109fa25c404f873b1d9213d44bb905712d9024e02d872f12fa25ec4c084fd2022027c764897680b7016c4bf85e70dfe024c003405b81261ba402d896d01d225f44c0896f0f1e211439a847f0d021a3c42387af20c225dc84084f912e903a637292810e5609e202dc0931302016c4ba84f5031206da02dc09312fa26044b7805b12e9024e0f0897f02ce25bc4c0847f012625b4249860b097625d422583ee812707844bf816713021b9477685e90a1a049c264826902ae024c15780e912d20d9c4aa82190c2e0b8401441678c2a11fc37281ab12da3bb42f4827d06ee16f409382e104120e4c1cc8977032a17644b481670926256411f84d101f645cc5868018835706ac0dbc4fd12e106ae4c089750dd20fc423f86e50d320e344bc86a5036e2b5c12283ad0356073c4198ec30e061c1c306835d12aa0a4c4ad83b504360afc01481372559073e2ef86e920324c6c2f0868912ee256445c827b039d0e362ef898112ea1ba41f886150dca3f4c42488450ffe1cd480c931b0bc21a24199897712b217941c688b90446073c15b81952105125e2818980892b1a544ad44898a0625c20fbc1f703310c6637385f31142055418c822288ef42444a7447586660d8e093836312b511ae7e989788313126c04f897512fa1a04349906d0a36062401c44238b62137a0e3d1e5038d0ba672e8d5905d238ca131c2010dce09ec21140bd8dc6154a046c0bd04c61d1c04641819d1e35b40c08c9a88cb033413d44638e4e0962123c07d2462091a1edd015073e17bc7d8842907b645c222fc27925010a7e802829f06261cba22dc4ff08b3002c459445786ae005c1ad44458d3211ec7ee88330de616642cf87aa887b41cc171442d91ca)))) (q (q (q (ReplayFast.packedGroup 6 0x29c42cf83e50fda203c2f980090ab62a044d885290b0a2a9c3178aa4823700ec08d812704a1046e02c803b02221c94554811502361af48b3411b951e2abc007842504a209145398a7124a20c7c7d085691361045e26488b2822b2abc161800f0fe20bfc523411180764014088837b14e10446802800f03160dec53d805914da142447981270d1900ee01d82c3000a1c7c1e2403b807603e4351871f048a23cc18f86fc80770b0c01d81e1000900ee3808037022204545608aa9153a1c7c25189b5068200ec8028a76822b1c0401b81110dc2045455580f5151e2a641ca86a309462bf409583f702aa26c438982a514620d040798d59212e34aa08ac2c3000a1c0401b818b0e3e2bf425186a30e0200dc0888115022e046c4f784ed0256140c976819d06ba19cc3ef8765030a03cc80289a514560d0401d411b89461c7c57e8520822f065c38080370dc229fc54f818b0a061a8c38f84a315fa0fdc1529293059234ea08ac1970e0200dc088844f022a2a7c0c5871f09462bf415289c92526026c6eb913f18d904561f2844f0e02041c01b41118d5e03e6161800481d30bcc53f40e1801e062c54c40db89e604ac8128672818716343548556818310441c3406f857201ba05ac6211ec102a60bc817318b9028e14192310359028609584f31b2d022e09286cb228101ae1b8820a80bb06444eb40318d920b6a00bc6310c72088a008c053056e01743288011006201ac033808b05be428424c8551002e0fa2035c2b700a60174328884f00620044035808b856e014c2be832f0ca212a444d85eb249e3d545ba90770c2203e403b859322520f440e8406b80a600c403582b700ba194442780a1011613c42a8408b80a600c4008805d0ca2164c1eb808a814301ac15b805300ba15f41978651095217941088b83060640a406d82b700a601742be832f00ee025c52b850a80d70adc029805d0ca2213c008857d065e3d04254841d017a179415b80e1003e3c5c06b4031856e014c02e8651109e0b6c8a1801180a6017415b865100221b2c16d40118146014c02e806b0c9e17a492780310afa3d0415b832f0aa21a8c06b80110142091c06d406b80a601742be806a81470adc373826881173c042a8405d856e0b6c054805300ba184c815808b01460c1c890927d113617ac05a86491e26164a051c2b700ba40ac30982db0152014c05182a303f617ac3e740a380ba184c15b902b011602a416d80a31e82035c2718053045a0b7c150923b0389028e3a883270f264472045c2b705be0b6c054805324e6022c197405d856e0b7c16d80a900a60174939832f0b82086c045c14f24fa022a02ec2b705be0b6c054805300ba41fc7a0924d24fa17040a7808b845a0c1a02ec05d2142017415b86e70225017615b82db0aa204940da832700a61b9c05885090a1a16c42db80a1088e228c36183bc80a7014c02e8509018222ca02ec05d0e1a0174045871920fd022e045805d056e0b6c88e82df20561aa406092790e323d0486880f90921017615b801701821b9c45180a10146030c24080e9022202f4137805d0931044621b879681d3184c31d83f481c307142b74053856e0da402940b5856e08bc036806f837615ba029c0e100a616dc15b806f065e3d043f1843702d6142a029c6e700de09bc15b832f1e82022c3f1837d0446487c21180b500a615ba037c0c1056e459c0374053856e0cbc7a086e704da068c3d092ef0d5a071405f805281c3022c31d894281b31b9c0b782210051022e04582fd2131022e04582fb2131022e15b86e704d20adc373808b0032119c28380a111461a8c286408b81820adc37384690a0e028404588a281830adc37383d905b60b7c09280d903fe006423480c10d861b2c36488a321a20cbc27181130a0d030615b80c0816b07e40fa82d88153080c2d6409f8222110a045c6a30aa100ee1d5875b20c9003e04f8037006600544bd800f12e614140458971105a25bc0548667037225e401d8605038502a60458971001e25cc00a897b006e141404f872512ea25fc05a84448117003c4b9801512f600dc282809f08fa1a9c070872512fe022c08d8739015225ba070c5050d4e11f404f8033002a25ec0078f0b10ba06e478f84390abe25dc230838f062a25fc3a0830d0a6502a6385846a813f003c4b984ed12e900de4c08025802a25ec01292dd12fd00960128033002a25ec00785070a0a1aac37180a8804b122400a897b006625d40078973093600dc4b68025013e25f2012c5e90c261c8c35180250cce2e440a08010806f003c4b9801512f6403c4be900d02f61a1c4bb403392ea003c01b857912fe25cc0198981032e02d42228971099200e205ac2c703ce0664939907f024e0d744264037802a25ec01b87250a0900de00a80e112f500ce00a897b25ba00544bd800f12e625fc01b897702f625f40198971013f027c2af820c806700dc4bb803312fe12ec00a897b001e25cc265850312de494c4b6846d046900de0198449001e15e44bf84bb12e63f343c4403392fe00544bd8613001e25cc01b855f016a25dc2ec86870f1220e43d780e912e23d44329897d12de1c8c35f803281d3003c4bf80b512ee176401b855f0af212ec264897d092a123205ac0370abe003c2bc897f097600544bd897302f615cc4be8979041a1a444b886b308fa1aac0454037802a) (ReplayFast.packedGroup 6 0x279c3c983da82971a1c6d2918a81ef03dc351843f01ba05fc0058feb0d9a157c4e7844f05121f2429240f78d4610fc0a580dd02fe002c38e861f1fd61b8c26b86d101ee04740ddd0271d3d052e06e86a302964bb20b0c55f0841052e0bf80dd0d461c7430f843f1fd6081c0dd8161089e07b427b84250295081e0bf86a30e3a187c21f84f9040e109446b420782fe1a8c06e800b0e3a187c2df87931fd63adc32f83cd1e6e17120f6ceaf079a3ada0bfc6a3087e1e4c4e840dd801e13fc06e817f0d4610fc38e861f00be441c09e820682ff1b8c09140dd84aa129c351871d0b8203740bf81ec84ab095412e8feb09921a8c38e861f0b820cc433e833684bb1b8c01142578096003a12ac4ff0d461c7430f85c11fd643e41948c270cfa132436683b30971094e021834c814f0074053410181c6040432f854a84a32a4c1d28a8483631b2c0d841758fe617b40ba423f84061b442bf8198846b08d40ca423d8b1e40c407284b1136e098211ac27b00d508b62758f870e6a1b5c7bc422b893603cc45442259a8a35ac0b18d7a841b189c10640fb9f0e1cd414340ef85760ae407d838301dd088e1b28a4a82ff40dc39f9034815314c40548d8b0a6202a40bf8c6c8433067405c81b70f3e469c3394211860228cc22e838483cb079404f420d8352159a105c6a30a0903060d480c0841301ac12c4205898614f206ac0d522d5080e36981110d9907fe27c8e1883f7201c2494143856e050a0fcc379069a0df2000c00108ad07de0008462838300040e041f5800214b20f9c0010a9907c6000841283df00042c84121800204820e6c0010399079e00083b083c3000421540b9800202e20efc0010479074600082ea839f000494541c380021b7a0ddc00124d106e600092ac836f000480041b580022e520d5c0010e5506a6000873083470004393419980021cb20cac00106ad064600089b8831f000453c4189800228da0b8c00113a905be0008a4e82d700044f6416780022a220b0c00113c1055e0008a9482ab0004564415380022b0a0a7c00106b1052e00089dc828300042fc411f8faa4cb4238411b80020d5208bc00d07162952088c6c91165043600085010e59006e000801a81f3000455640a5894e047a04cc57d00f242da035c00106b5012e0c7821c80630e8c3b5400995420006018804b00020adc00486e10a1209a412b404b81320002018c197001204f40188009021900c60358009009600c43bf80e11b36363c29782508063003c000806b006226c419d851701330e540524031831600c2025c009148e2914162803189da365a000c00500621c7c000403180620942000c03100020ff2018c031001204f4370800500960c6c18f826902a900c6000819714aa002400286e10a1204f4011c31f04d100060888009004602646138077000204ec07580310e5e03e4284409984a200c62938023832e00c40358009004615741a8813d021a363a011c009000a045c28485070c3e008c03587d50132051c18c411780b20012011c0051e16001408880090a1215d400580228223078428240c1854a0302035c06b02220024284406b898201aa08ac48f04a90446004853314e604f2011c023141503e637087f680d709cc00240098012003c0888115022e046c1e3846f00d629ec0cb818b09ee3832035c117001e062c0cb81410012044408d846f078e045403580f91bee143424286a707e50506088800902360f1c08b800f004603e44fe8a0b1d7e212c39b83a6823707840354117822a2abc0048a810c16003c0888023140a01ac23f81e104e60f1c23789b114621a6c0cb92e31dfa057c1a58a46822b01ac088802300121c7c0528a050e3e008c0f080a508de0a9c50541118222001c2ad4111822217cc37f800907d6472c8fe819701f2143418983ed06f22e92088c5f300120b3400291cb022e143207cc0f909860d743b8806b800e01aa07cc06b000e0d743b8835d019a01ac004850d0d4e0bd4128409380fe003a035c5350097065c0258a5480bb01ac02e403f8a5628ca018c0231245002628084fd0046024c0048031091609cc23f8251007e2a3c5238aaf05de26c201fc03f000e3f1201fc18b024e02940cb80310dc20de47d080f900fa00fc10e84f714f61a3453640f984ba0a52004ca05141e280400281e114164bd4425873720d227f42ad9005001205041a84031814a095c1a582b70062154207bca41138a0d7c5164071a0fe01c493940838f4e03cc094818b2335017e32d90290a1d00ee27c86f2804703e401d800f022a008c04185090d4e14cc01d850b0a12003c0c581970dc204f405f8a73027644044d7803f0682159402f8df08107062c0cb86e109da04ac6cb85090d4e02fc09d910100ee295402fc13d06360c34256821c807f1b842f9926108760b82011c05f02960b0c088803b023614341f88197004600341a88ef3007d008e24581970dc2008c05f8029115e020c52a86f7055603dc16a405f82221c9427e8197029e017c1e3846f02a5053e161814b0d4e0c4c37080230581052e088803b022e0506539825108fe065c08d842505ea4b8c52a411b8d7a154208ac03b02221c945548115155e17fc08d8a9902822a3c00786e104d228c477f88451f0e0eac538855b063e14ca0a0c2c3001e2a64095803b02221c945548115155e17fc26684730b56)) (q (ReplayFast.packedGroup 6 0x34da00ac00f002a0d7400185030082059c0c8843509c2048c018404184b60a9400185d305020e1c4f7844f045a1efc857400b8086003c039825b24e6002c28186e71e16048c3ea8f090081002e02f8043002a1c6c283830903a2000c005800f00e6082c36892730faa472478480ba80bf010c00a807900e61c6c001825b041613fc28084db0106017c1c381af0da1017e007825b0006017c4f7844f01360b2c212811f0da1017e007825b00060a0c23782750116017c516408b800609d4237800f04b6022c53e80f3116e3d64165408b800609d4237800f04b6017a03cc0730086005438d825b000625d403c8713011613fc2808283150209d4237805e811728c49398a05056203e42e989751532023c15e82bf035a29c407a808a811f03e49398a050d12085419780f50666036c547407980e6096c03c8a0524e61482041c20b08fe09ea03cc25b0a42010c00a807900e61c6c041408b81f200541ae800b151e19c47de82f105da1f62041c0f90d120b0c00185d312ea065c07a8105151e070406d8a990a020a0c2378275033e2af203cc20b077501ce021801500df0c6c12c4051802a0c6c87a8f43009d010e00280030086082c13d80510016096c35b820d01820064007838705161c4c19189a480870adc10580510006096c3738349113649cc0378fa1017e44b401280430a0e187c18481d100e6448488e92391e1240f494381a680e7000c10582b7069201bc896889b090e155c06180b280a301440024033826600ca034c6bb04c5016e83f81c6809b082c0f440438692050a01bc373016900ce78283110b423c1a00cc20b03c1000e00c8043001e000c0a984f30256292c78281da803300645628aa9001e000c0a984f3032e28cc373804309aa062c07d87e50a3612ec87480a121c237c47d7836b000e27441348033006d010e001815309e6054c1a38345001e000c095801900862b1450589b50416226c13d8ab308f23df2021c1a502a500fe09584f3218500de123821c8033003c519869b06de000c0a984f32171000e01f8975008600fc5788a9d006e3bb423f80031f4200640d48211009a082c13d40199466010c54e80371dda3e8401f8af101e6049c00c80031582054c0d18b051b0a0ab42ee404d807e00640a9800315821a04519805b14bd00fe00c815300062b0434080431466003c01f804d14b2016e15a836120a101365198043153a00dc776800f1f42000c0a980f3035213e46c2403f801e2a7401b803f0416109201bcaa9006e003c01fc00302a60064560868109f21bb441e873710663b0c0218a33101a41ac57940378006054c5548a9d00322b040218501001e1a0427c87b709f241ac3e38ff2803300643c281528033054c2ec80191565000e54e847f001e000c3728043146600dc3518425077609140738197007e0bd4280846f15260f1c0798224807f0af40fe4037953a11fc0218037024e1ec201bc00f008628cc5628a9311822aa2001ca4b00862a4c0268701006e054c519803f00062aa2026c335153a0de402d8aa90332010c5198a9301e608ac6ba8dfb1f4214340268db68007020c0014043953a13fc0cc8aa902a6065c14b81fe808302b40b2401980e6006450983db003300641f380411db64054100804305c6186c03c404380e6006482b83e71db6405410085ef037a023c03485950c360c2409e808b0942010c1ef821707aa072c8b0841e808719d433b8042811f3b6c0de901504020e7c2f791410616072c04792c680333b6c80a8201073e17bc1cd843d04ce00641858091258d022e33586a907aa07da03cc1190dce1b8c0a781f680873c4c45181a31695010676d81bf202a08041cf85ef20aa126433a848300820f740218fb10852034c03c839100322844799865e80e711f482a40339fc63e84879402784163e4a00ac02701ba1a8c38e861f0f2629f400a800b15250056013879301ba2a4c01380dd0d4610fc4e3802701ba1a8c38e861f087e1e4c547844f002a00cc02fc09b059500ce38e861f0cbe10fc00a90091fea017c080809e804f009c12c803301ba1a8c976871d0b7e4974122403380661e4c351871d0c3e03dc03980dd00163fac5b9822304a23a7a039cfeb0f2603740398027804e1a8c368808b01ee037438e861f087e1e4c7f586e30eea04740dd80ab070e097c2c440ab8d9a12bc06a854a804f03dc06e86a30e3a187c21f87931fd602ac1dc83b722d2009c36a926722ae0772045c0dd0d461c7430f8feb09ae3fac04587931606037400586a320ce03dc06280dd1fd61e4c0458b0300161a8c38e861f15d203dc21f89750136032c7528ca1093a03fc6ba40cb86d628ea062c6a30e3a187c2d886e31d3e0314725825f04ca0e1c0658ca8818b3ac47f586a3087e4be2045c0dd0d461c7430f8feb09ae0374351808b11664bb2045c0c501ee0374351871d0c3e10fc3c98feb00162bac1d28e9f1d62022c1ee8f8d02124be472540c581ee0374351871d0c3e1e4c7f5855f02960e940b58e9f02c21b3c00586e30d46187c2af816b0b6204945c781091c9603140eb81e30a8638ac2208eaa8213097c1328387021232a20b5cb8f076d052e2af8aeb0016108207bc0dd02fe002c35180f7087e1c742d885bf02d63fac4f4861f13be058429287fb0fde0e9440087c50aaa276c2fd85d31eba204c31584490296) (ReplayFast.packedGroup 6 0x2bc019836113e902be0f784f3001e04ac34480af1e0a19843b484a4815f174400781ef09e600ca056c1130a11000e2d180028013189c00440ab84a6000a054c33f0005029e0fc80028147189c08640a1822a000a04cc0990005014e029800280030004001409f8a9e000a00bc0170005027606c8002813702f400140118022000a049c45f000501360268002812307ac001408f845e000a046c1310005022e058800281134b940014083867a000a03fc619000501e6207800280eb100c00140738802000a033c7e30005017e0bd800280b70c14001405782b6000a028c2850005012e91f8002809309f40014045a436000a020c793000500de2bf8002806b189c0d440298c4e0662013c7230005009631e8002803317ac00140158bd2000a009c29b0005002e32880028013004c00580290012000c4e589c31392180c00740138016009401486e706e6188400a833300260a6414e81d114ea003c0cb804b0032038c114401986e600540098025032e09041134013804a163c1b98f43002600640074013804a009c0d4800306e6005441386210016082c3738013006e16dc020842f00690106014802500160dcc00a83330b1e3d0c08181d104ad00de373820b0cfa43cc05f850704520d3a009c3730026005201ac9b70da5002e012802904161b9c001800b06e6009c02b836d002a06a408884db0486050426c876703b226dc101400b8092009401480090006140446b915722ea4294152820b09c609ec0028051006a1c54005403584820272012c045005200240018049006a0dcc0124035806a00a4022804903a2082c281800f032e08cc7f18040806b00a4022804903a200d403a80368093065c014820b0a0211bc02484ff08ca073c7f183c70125012600483730052000c23788d70e2a065c1bf4045808a0c6c018c19700910096018802480931c5402740458052003c00a80090006082c37382f5017e033488080370063272c4e48603138500a610586e7008a00a40248031025a00da018c0450092065c1b98015066600a4018820b00b608d42c780eb08fa43ac880825680b70114024800306e6005441380290c421b9c126925b00da124a024c21b0c420dcc87981b90bee064a022c20b084a00240b88031006a187c1848009001e272401a8009134244544198fad030e1de201ac009139600244e48003001227141f2844f020e003a018c20b084a0482014c20b06e60b4c1b682350029006600c80150dce008c1528019253608f200ac00b0052421c15f8015032e04ec03b8a54801700a400a802523ca082c37381370a0201140cb80310e3a002c27f81a901120f1c7d083a902be12dc0574029805249340e6803480873a3c6b6818102ee03246f84035805240ac15f802703520054012820b0006065c01a8043024228c407c80f5022204dc26d820309f63e8411b8f3d049229c2021c20b000607d427084250a02144a01ad02b057e3a3c6f8817902ee326c6b6910109fe3e82014c009134205c41a38003001226842eb89bf054a0054093802523ca082c018802908ca0adc01a912d02b20864174402982e226fc4d091e5137a0ac43448ed9107620e441e85710f161cdc01481c9139a06cc317868b1c4a0b3c4e782e5159a489407184b280631c4412c40298dce082c05f89cb034241a44e14015804a47940048b0921764444196832b0b72088415f80291f7e44444d090bb137a05c41a191e5039227340d98d9f1c4a05cc0be8dc905ce3532005d1e5210e0afc0d6400984b60024152801524e614ec00590a522ae43d40d48003008600c400740438e2a002a018d2732222073c018882704764a82018c1cf04c20afc07e401580161c54004825b00160a9400a824304161b9c3888451017e08a200ac00904b643d400586e7054a41fc90b90a5042a000c8f283290eb23d4c29d82bf0e2208a420c80a304e2116c0e84009832e002c38a8031002a1b9c1c080090092010c8888f5300ce084c02d404380060a2c4d7825b036e1c4c0079099039a04ac4d180431376140c4d54049a60213fc082400980161b9c0d48381014a000c00786af0e22096c19980090a0213fc06680ff00260a0c044827500922a040b381f304950126087828d051e026c64e8cab1882325463b836b05ee062c0ae879b11a629c41e181d28027082c11a40098666000c007800b03521abc078828d0516096c0048713036e21ec43e80b9135e004c07d88330f7e1f944088fad016e26ac281818713590026199800f20fe002407a8a0501f22a6454786890ba6036a004d25b001e1c4410580490012180c0c783bb03590126090800f002620f439b80491fe641a422780e914dd01260908013107a1d74419875f001e062c301812b02da060c04681848087000c0db85d3043100c6007800b006206a4001820b00861404212827501120ea2021c121043900c6001800b04b6082c373913f006201fc02082b7008644440e681448087082c02082bf056e446c388806b035a2a0c1b5819a8083031c0e740158016096c10586e7001e005438a819707120124018d0290a0204b200ac00b0e2a003c0cb825b098a00540548fa11ea6140c07a865f0a21005600a8503015a018407240158206041403080a6801701e4039804304b6082c3738003001e017c00582a5002a0a041c3828b033a269407983f70256))) (q (q (ReplayFast.packedGroup 5 0x11400781972642467202bc5d3066600ec4198a391df6294426190ac80ab049c199835d063642b45284053955e01340048827116604f2026c197009a22cc2708052809b065c026800900a700a4027404d827a0032025c0590a11001627f84590009010e06684ad0a1100be0178043043901167d090fe807f01ac52a403d80ae4942002c20b000a017c2824005807a001401e8031007e11fc02081e700a900fe01e8031032e00e42cb80408007000c018403d8eee11fc0c6879d08fe1b8c451803d04f60d4c01f80270a0900fe371847f114600f401f802107423ea45c78038807f11fc37188a3057609ec09c403d81de0b4404f400380060822019c26103f6054200bc3ed027e228a009c013001200a2009c0030dce00640138017063e00cc6139231015a004c071809d0a15004e00985088067085403a801700060c7c01386e704d2143200bc03f0066038c09d84e500061b9c01980e3007a085400b808f0956019c194403d8dce0292019c003004e00cc264803c807f006410a86e7010a01dc050403d842a006404540338006009c00c82150116000c01382150dce00cc024850b0d4e1b9c09a813707d6121403c84b907a602a2019c0030d4e009c00c821524da00cc0888485025e08fc034805b254246e2019d23b0027000c35382150dce142c0468073012a43da001c005042a1b9c93983491e8200cc01a801900a6004c044804b20ee01c4127803f011e0114036803d07e61524001403f842a0d240338f40802700cc01a8013007b08541a48f41009a0df2019c34900660adc84f40338692013a017c02f015d00c60cb803f027a046c01881f1006600f405182588087058c0b48b368067020408d81f10066081201ec13f001e29540ea803d049e010c08580afa3aa34fa040c03100820012018c11b00620de201fc11b005900ce007818b036a00cc00787f1148e04a4040803f0236096438a811b001e291c09487f1016202bc6d640b1807e00143519283085a0912057c3611461020609e811b032e03846c7403f8066003c01f80af14b6020457c40af8fe200fc344800f015e0acc04085d120a217642ef8b0120ae2b7a057c00f14c6001434480af147e02c44228735162a08c452e40b1901a289a057c5df2466289a01fc00f13f23b1450f4033815e1fc4007812b01be00cc07a84f3007e248c1628a8f0d121dca01fc4d5027a003c095803e815f003c0c584d5027a04ac0f8803f8236065c6c7403389e6003c0958033007e02bc92087e90fba203441e830f13e102be0078033007e04ac3f889f90d1213cc06f8808806700cc0f7800f14c6062c08d8197040900ce0f784f3001e) (ReplayFast.packedGroup 4 0x21c013800900b2022a000c397000e003400481df00ce14140ca86e7082a020c068809100c6019403582b704d2000404b8021003e0e840e2849905ba1b240054001800e051c00080a6801706c4005400d8012008c85e800d00360532006c009000e00348858015227a01ec04d801d21262c4c0078023217a006c05384c3041d008e0048031065a008c01481490dce001c0678067010500a60e6814c804707340a680070062002419782bf22fa0cb438a83390156073403386e7001e2c4c8858083238e05d2004c197001a008c0358023032e14140038029032a087c15b8009044e17042e485b9000e105418e807e8053008c2e085c9000e0ff420a80988047065c0168239044d002636380370055001e0cb8023000e013c014813f00460be4004870d022d00a60118029006a0522014c0070047008c007803b032e00a43718715008a09841278226808b1a8c371805901cd00a6014803b884e008e02680230e0200a40cb908b027e003c13b824f00b20792011c023001200ec27f813c8047013401d8045027e008c2614045809a00a40078197211637ec0c58aae807700ec0aa803b036a003c0048127009a0ccc0b7818902ae0d843b08b6e807700ec0048005800a04f201dc0530ba60134199803b10663bec093802914722a5c02a80570642)) (q (ReplayFast.packedGroup 3 0x5418f84e502220c4c352824f001a070c04587a1080a16c413f805c802b000400580030356006c00883210026003c003804724a200cc00a84c90115006e001800b0002004c7a98fa1008612d4030823508350036000813f000e485c012826a8017001c0338001000606ac009800106ba001c025803d0809000e000806f0016000c02c800c8023000409f800f14aa0754127802e801b002c000813f000e14342848093026e014404b803e801700040038011064241fc15b803900120c4c00080070116005492882768013001c01c8001027e003c285850924620124076829103a201f410e4001832e001c00080190072) (ReplayFast.packedGroup 2 0x2828005032e000c003800100820d7406b8807080900160048005000100260cb80038006000409e80070072138c00484c303aa2e940ca8239002e0064353808a80130de4001c0010006004c09f800f000e06ac005801b00220c84035800908ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27139 : (runProg 6 (evenMask 217) (s27139,get4 s27139 0) p27139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h74 h78 h79 h91 h96 h106 h110 h111 h112 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27139 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3791,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1012 68),(R (R Z5343 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,Z6784,Z1939,Z1939⟩,⟨(R u53 Z2809 53),(R Z7464 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4164 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6961,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2947 57),(R Z7704 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4500,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5842 u112 112),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u111 Z2441 111),(R Z7122 u74 74),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3211⟩,⟨⟨Z722,(R (R (R Z4990 u32 32) u79 79) u96 96),Z722,Z722⟩,⟨(R u1 Z1668 1),(R Z6490 u64 64),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2704,(R Z7286 u64 64),Z2704,Z2704⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),Z5410,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1971 u110 110),Z6842,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2847 117),Z7516,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z304,Z4308,Z304,Z304⟩,⟨Z1224,(R (R Z5630 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u111 Z2216 111),(R Z7008 u64 64),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3015 57),(R Z7783 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4632,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1481,(R Z6098 u64 64),Z1481,Z1481⟩,⟨Z2507,(R (R Z7163 u74 74) u110 110),Z2507,Z2507⟩,Z3292⟩,⟨⟨(R u1 Z823 1),(R (R Z5060 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z6630,Z1761,Z1761⟩,⟨(R u53 Z2725 53),Z7334,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3880,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1116,(R (R Z5510 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u111 Z2018 111),(R Z6895 u74 74),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2902,Z7586,Z2902,Z2902⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4421 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1282 u91 91),(R (R Z5647 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2266 u42 42),(R Z7044 u74 74),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3087⟩,⟨⟨(R Z650 u78 78),Z4704,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u14 Z1517 14),(R Z6232 u64 64),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2608 u122 122),Z7193,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3355⟩,⟨⟨Z908,(R (R Z5222 u32 32) u96 96),Z908,Z908⟩,⟨(R u4 Z1831 4),(R Z6712 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),(R (R Z7394 u64 64) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R Z5570 u112 112),Z1135,Z1135⟩,⟨Z2056,Z6923,Z2056,Z2056⟩,⟨(R u57 Z2922 57),(R Z7651 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4456 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1340 u74 74) u122 122),Z5721,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u111 Z2332 111),(R Z7073 u74 74),(R u111 Z2332 111),(R u111 Z2332 111)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u14 Z667 14),(R (R Z4957 u79 79) u91 91),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1565,(R Z6334 u110 110),Z1565,Z1565⟩,⟨Z2667,Z7238,Z2667,Z2667⟩,Z3462⟩,⟨⟨(R u4 Z973 4),Z5266,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),(R Z6742 u74 74),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),Z7437,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R (R Z5347 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1946,(R Z6789 u110 110),Z1946,Z1946⟩,⟨(R u53 Z2819 53),Z7472,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z228,Z4224,Z228,Z228⟩,⟨Z1182,(R (R Z5606 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z6970 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R Z7719 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4520,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1446 u96 96),Z5864,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R u111 (R Z2450 u79 79) 111) u112 112),(R (R Z7127 u64 64) u74 74),(R (R u111 (R Z2450 u79 79) 111) u112 112),(R (R u111 (R Z2450 u79 79) 111) u112 112)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z758,(R (R Z5005 u79 79) u112 112),Z758,Z758⟩,⟨(R u65 Z1700 65),Z6510,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2709,Z7294,Z2709,Z2709⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R Z5430 u91 91),Z1088,Z1088⟩,⟨(R Z1975 u110 110),(R Z6865 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2878,(R Z7527 u110 110),Z2878,Z2878⟩⟩,⟨⟨(R Z329 u79 79),(R Z4328 u91 91),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1232 u96 96),(R (R (R Z5634 u32 32) u96 96) u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2224,(R Z7021 u64 64),Z2224,Z2224⟩,⟨(R u121 Z3036 121),Z7801,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4652 u112 112),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1495,(R Z6110 u74 74),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7173,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z3312 u96 96)⟩,⟨⟨(R u65 Z849 65),(R (R Z5115 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R Z6658 u110 110),Z1789,Z1789⟩,⟨(R u53 Z2731 53),Z7347,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3884,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1120,(R (R Z5515 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2030,Z6902,Z2030,Z2030⟩,⟨Z2906,(R Z7604 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4433 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,(R (R Z5652 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u106 Z2271 106),(R Z7056 u74 74),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3097⟩,⟨⟨(R u14 Z655 14),Z4724,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1531,(R Z6290 u64 64),Z1531,Z1531⟩,⟨Z2634,Z7200,Z2634,Z2634⟩,Z3382⟩,⟨⟨Z915,(R (R Z5239 u32 32) u96 96),Z915,Z915⟩,⟨(R u4 Z1837 4),Z6725,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),Z7401,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3694⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4092 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1156,Z5586,Z1156,Z1156⟩,⟨Z2066,(R Z6931 u64 64),Z2066,Z2066⟩,⟨(R u57 Z2929 57),(R Z7663 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4464 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5733 u112 112),Z1358,Z1358⟩,⟨Z2350,(R (R Z7078 u74 74) u110 110),Z2350,Z2350⟩,Z3158⟩,⟨⟨(R u14 Z671 14),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1569,(R Z6348 u64 64),Z1569,Z1569⟩,⟨Z2671,Z7248,Z2671,Z2671⟩,Z3475⟩,⟨⟨(R u4 Z982 4),(R Z5293 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),Z6749,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2782 117),(R Z7443 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),Z5352,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1950,(R Z6814 u110 110),Z1950,Z1950⟩,⟨(R u117 Z2833 117),(R Z7478 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z270,Z4244,Z270,Z270⟩,⟨(R Z1203 u32 32),(R (R Z5619 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6981 u64 64),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u57 Z3001 57),Z7754,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4548,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1471,(R Z6014 u110 110),Z1471,Z1471⟩,⟨Z2465,(R Z7135 u74 74),Z2465,Z2465⟩,(R u111 Z3245 111)⟩,⟨⟨(R Z783 u32 32),(R (R Z5036 u79 79) u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1734 u42 42),Z6544,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2715,Z7298,Z2715,Z2715⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3868,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1104,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1104,Z1104⟩,⟨(R Z1998 u47 47),(R Z6879 u110 110),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2890,Z7567,Z2890,Z2890⟩⟩,⟨⟨Z334,(R Z4356 u91 91),Z334,Z334⟩,⟨(R u57 Z1239 57),(R (R Z5638 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2232 111),(R Z7027 u110 110),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3072,(R Z7832 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u14 Z609 14),(R Z4660 u112 112),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1499,(R Z6146 u74 74),Z1499,Z1499⟩,⟨Z2576,Z7181,Z2576,Z2576⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z873,(R (R (R Z5120 u32 32) u96 96) u112 112),Z873,Z873⟩,⟨Z1813,(R Z6672 u64 64),Z1813,Z1813⟩,⟨(R u117 Z2737 117),(R Z7361 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4052 u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1124,(R (R Z5520 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2040,Z6908,Z2040,Z2040⟩,⟨Z2910,(R Z7626 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1315,Z5660,Z1315,Z1315⟩,⟨(R u106 Z2284 106),(R Z7062 u74 74),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3101 u122 122)⟩,⟨⟨(R u14 Z659 14),(R Z4909 u79 79),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6302,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2658,Z7220,Z2658,Z2658⟩,Z3417⟩,⟨⟨Z938,(R (R Z5243 u32 32) u96 96),Z938,Z938⟩,⟨(R u68 Z1854 68),(R Z6733 u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z7423,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4108 u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1163,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1163,Z1163⟩,⟨(R Z2078 u112 112),Z6936,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2938 121),(R Z7677 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z493,Z4472,Z493,Z493⟩,⟨Z1394,(R Z5798 u112 112),Z1394,Z1394⟩,⟨(R u14 Z2357 14),(R Z7089 u74 74),(R u14 Z2357 14),(R u14 Z2357 14)⟩,(R Z3181 u64 64)⟩,⟨⟨Z707,(R (R (R Z4982 u32 32) u79 79) u96 96),Z707,Z707⟩,⟨Z1573,Z6412,Z1573,Z1573⟩,⟨Z2692,(R Z7261 u110 110),Z2692,Z2692⟩,Z3501⟩,⟨⟨(R u4 Z989 4),(R Z5313 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1911 117),Z6764,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2786 117),(R Z7449 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),Z5388,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1962,(R Z6825 u110 110),Z1962,Z1962⟩,⟨(R u117 Z2843 117),(R (R Z7485 u64 64) u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4264 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1211,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1211,Z1211⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),Z6992,(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122)⟩,⟨(R u57 Z3011 57),(R Z7764 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4608,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1475,Z6034,Z1475,Z1475⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7152 u74 74),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,(R u111 Z3256 111)⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R Z5042 u79 79),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u106 Z1749 106),Z6577,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2721 53),Z7305,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3876,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1110,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1110,Z1110⟩,⟨(R u111 Z2008 111),(R Z6885 u74 74),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2896,(R Z7577 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4372 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),(R (R Z5642 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,(R Z7036 u64 64),Z2239,Z2239⟩,⟨Z3076,(R Z7842 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4684,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1507,(R (R Z6168 u64 64) u74 74),Z1507,Z1507⟩,⟨Z2585,Z7189,Z2585,Z2585⟩,Z3341⟩,⟨⟨Z890,(R (R Z5125 u32 32) u96 96),Z890,Z890⟩,⟨Z1817,(R Z6694 u110 110),Z1817,Z1817⟩,⟨(R u117 Z2741 117),(R Z7384 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4068 u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1128,Z5555,Z1128,Z1128⟩,⟨Z2047,(R Z6916 u64 64),Z2047,Z2047⟩,⟨(R u57 Z2917 57),(R Z7639 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4449 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1336 u122 122),Z5685,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2318 u47 47),(R Z7068 u74 74),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u14 Z663 14),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1551 u78 78),Z6318,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2662,Z7228,Z2662,Z2662⟩,Z3428⟩,⟨⟨(R Z967 u91 91),Z5247,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1862 68),(R Z6738 u74 74),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),Z7429,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4120 u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1169,(R (R Z5596 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2083,(R Z6942 u110 110),Z2083,Z2083⟩,⟨(R u121 Z2942 121),Z7691,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z517,(R Z4488 u112 112),Z517,Z517⟩,⟨(R Z1420 u32 32),(R Z5822 u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u14 Z2364 14),(R Z7108 u74 74),(R u14 Z2364 14),(R u14 Z2364 14)⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z713,(R (R (R Z4986 u32 32) u79 79) u96 96),Z713,Z713⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z6434 u110 110),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2697,(R Z7274 u110 110),Z2697,Z2697⟩,Z3534⟩,⟨⟨(R u68 Z1004 68),(R Z5333 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1919,Z6777,Z1919,Z1919⟩,⟨Z2805,(R Z7457 u110 110),Z2805,Z2805⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3794,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1013 68),(R (R Z5344 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1941,Z6786,Z1941,Z1941⟩,⟨(R u53 Z2810 53),Z7466,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4188,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1179,(R (R Z5602 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6964,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2948 57),Z7710,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4504,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5843 u112 112),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u111 Z2444 111),(R Z7123 u74 74),(R u111 Z2444 111),(R u111 Z2444 111)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z727 u47 47),(R Z4991 u79 79),(R Z727 u47 47),(R Z727 u47 47)⟩,⟨(R u65 Z1689 65),(R Z6492 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2705,(R Z7288 u110 110),Z2705,Z2705⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,Z5417,Z1070,Z1070⟩,⟨(R Z1972 u110 110),(R Z6844 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2848 117),(R Z7518 u110 110),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z306,(R Z4316 u91 91),Z306,Z306⟩,⟨(R Z1229 u96 96),(R (R Z5631 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2220 111),Z7010,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z3026 121),(R Z7786 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4636,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1484,(R Z6100 u64 64),Z1484,Z1484⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7168 u74 74) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3295⟩,⟨⟨(R u65 Z840 65),(R (R Z5075 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z6638 u110 110),Z1765,Z1765⟩,⟨(R u53 Z2726 53),Z7337,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3881,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1117,(R (R Z5512 u32 32) u96 96),Z1117,Z1117⟩,⟨(R u111 Z2021 111),(R (R Z6897 u74 74) u110 110),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2903,Z7588,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4424 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1288,(R (R Z5648 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2267,(R (R Z7049 u74 74) u110 110),Z2267,Z2267⟩,Z3088⟩,⟨⟨(R Z651 u79 79),Z4708,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1518,Z6234,Z1518,Z1518⟩,⟨(R Z2611 u122 122),Z7195,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3357⟩,⟨⟨Z911,(R (R Z5235 u32 32) u96 96),Z911,Z911⟩,⟨(R u4 Z1833 4),(R Z6713 u74 74),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),(R Z7397 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4076 u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R Z5571 u112 112),Z1137,Z1137⟩,⟨Z2059,Z6925,Z2059,Z2059⟩,⟨(R u57 Z2926 57),(R Z7656 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4457 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,(R Z5725 u112 112),Z1346,Z1346⟩,⟨(R u111 Z2334 111),(R Z7075 u74 74),(R u111 Z2334 111),(R u111 Z2334 111)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u14 Z668 14),(R (R (R Z4959 u79 79) u91 91) u112 112),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1566,(R Z6336 u110 110),Z1566,Z1566⟩,⟨Z2668,Z7242,Z2668,Z2668⟩,Z3465⟩,⟨⟨(R u4 Z976 4),Z5283,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),(R (R Z6744 u74 74) u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),Z7438,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R (R Z5348 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1947,Z6791,Z1947,Z1947⟩,⟨(R u53 Z2820 53),(R Z7473 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4228 u112 112),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1186,(R (R Z5607 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u121 Z2126 121),Z6973,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),(R Z7722 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4528 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,(R Z5958 u74 74),Z1447,Z1447⟩,⟨(R (R u111 (R Z2451 u79 79) 111) u112 112),(R Z7128 u74 74),(R (R u111 (R Z2451 u79 79) 111) u112 112),(R (R u111 (R Z2451 u79 79) 111) u112 112)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u14 Z762 14),(R (R Z5022 u79 79) u112 112),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u65 Z1703 65),(R Z6518 u110 110),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2710,Z7295,Z2710,Z2710⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3862,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1100,Z1100⟩,⟨(R Z1976 u110 110),(R Z6870 u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2880 u64 64),(R Z7551 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z330,(R Z4340 u91 91),Z330,Z330⟩,⟨(R Z1233 u96 96),(R (R (R Z5635 u32 32) u96 96) u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2226 111),Z7022,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z3037 121),(R Z7802 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4654 u112 112),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1496,(R Z6122 u74 74),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7176,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u65 Z851 65),(R (R Z5116 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,(R Z6660 u110 110),Z1802,Z1802⟩,⟨(R u53 Z2732 53),(R Z7349 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3885,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1121,(R (R Z5517 u32 32) u96 96),Z1121,Z1121⟩,⟨Z2032,Z6904,Z2032,Z2032⟩,⟨Z2907,(R Z7617 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4437 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1305,Z5654,Z1305,Z1305⟩,⟨(R u106 Z2272 106),(R Z7057 u74 74),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3098⟩,⟨⟨(R u14 Z656 14),Z4732,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1533,(R Z6292 u64 64),Z1533,Z1533⟩,⟨Z2635,(R Z7201 u64 64),Z2635,Z2635⟩,Z3385⟩,⟨⟨Z916,(R (R (R Z5240 u32 32) u96 96) u112 112),Z916,Z916⟩,⟨(R u68 Z1848 68),(R Z6727 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z7405,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4096 u79 79) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,(R (R Z5587 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2068,Z6933,Z2068,Z2068⟩,⟨(R u121 Z2935 121),Z7673,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4465 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,(R Z5734 u112 112),Z1363,Z1363⟩,⟨Z2351,(R Z7080 u74 74),Z2351,Z2351⟩,Z3175⟩,⟨⟨(R u14 Z672 14),(R (R Z4972 u79 79) u112 112),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1570,(R Z6386 u110 110),Z1570,Z1570⟩,⟨Z2677,Z7251,Z2677,Z2677⟩,Z3488⟩,⟨⟨(R u4 Z984 4),(R Z5294 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1905 117),Z6754,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2783 117),Z7444,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),(R Z5356 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,Z6819,Z1951,Z1951⟩,⟨(R u117 Z2834 117),(R Z7479 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4248,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1206 u32 32),(R (R Z5621 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),Z6983,(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122)⟩,⟨(R u57 Z3002 57),(R Z7755 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4552,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1472,Z6022,Z1472,Z1472⟩,⟨Z2467,(R (R Z7136 u64 64) u74 74),Z2467,Z2467⟩,Z3246⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z5038 u79 79) u112 112),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u106 Z1743 106),(R Z6554 u110 110),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2716,Z7300,Z2716,Z2716⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3873,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1105,Z1105⟩,⟨(R Z2001 u47 47),(R (R Z6880 u64 64) u110 110),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2893,Z7568,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z335 4),(R Z4364 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R (R Z5639 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2233 111),(R Z7030 u64 64),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3073 u64 64),(R Z7836 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z615,(R Z4672 u112 112),Z615,Z615⟩,⟨Z1500,(R (R Z6154 u74 74) u110 110),Z1500,Z1500⟩,⟨Z2581,Z7182,Z2581,Z2581⟩,Z3319⟩,⟨⟨Z882,(R (R Z5121 u32 32) u96 96),Z882,Z882⟩,⟨Z1814,(R Z6674 u110 110),Z1814,Z1814⟩,⟨(R u117 Z2738 117),Z7364,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4056 u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,Z5521,Z1125,Z1125⟩,⟨Z2042,Z6910,Z2042,Z2042⟩,⟨Z2911,(R Z7628 u110 110),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,Z5662,Z1316,Z1316⟩,⟨(R Z2293 u112 112),(R (R Z7064 u74 74) u110 110),(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R Z3102 u122 122)⟩,⟨⟨(R u14 Z660 14),(R (R Z4922 u79 79) u91 91),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1548 u96 96),Z6306,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2659,Z7221,Z2659,Z2659⟩,Z3418⟩,⟨⟨Z943,(R (R Z5244 u32 32) u96 96),Z943,Z943⟩,⟨(R u68 Z1857 68),(R Z6734 u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),Z7424,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4112 u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1165,(R (R Z5592 u32 32) u96 96),Z1165,Z1165⟩,⟨(R Z2080 u112 112),Z6937,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2939 121),(R Z7678 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z512,Z4480,Z512,Z512⟩,⟨Z1398,Z5813,Z1398,Z1398⟩,⟨(R u14 Z2358 14),(R (R Z7103 u74 74) u110 110),(R u14 Z2358 14),(R u14 Z2358 14)⟩,(R Z3182 u64 64)⟩,⟨⟨Z708,(R (R (R Z4983 u32 32) u79 79) u96 96),Z708,Z708⟩,⟨Z1594,Z6416,Z1594,Z1594⟩,⟨Z2693,Z7263,Z2693,Z2693⟩,Z3503⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),Z6769,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),Z7451,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3837,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),Z5395,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,(R Z6828 u64 64),Z1963,Z1963⟩,⟨(R u117 Z2844 117),(R Z7488 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z301,Z4268,Z301,Z301⟩,⟨Z1212,(R (R Z5626 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2189,(R Z6997 u110 110),Z2189,Z2189⟩,⟨(R u57 Z3012 57),(R (R Z7765 u64 64) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4616,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,Z6042,Z1476,Z1476⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z7154 u74 74) u110 110),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,(R u111 Z3257 111)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z5044 u79 79),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1750,(R Z6600 u64 64),Z1750,Z1750⟩,⟨(R u53 Z2722 53),(R Z7306 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3877,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1113,(R (R Z5489 u91 91) u112 112),Z1113,Z1113⟩,⟨(R u111 Z2011 111),(R Z6886 u74 74),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2899,Z7578,Z2899,Z2899⟩⟩,⟨⟨(R u4 Z345 4),Z4376,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),(R (R Z5643 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,(R Z7037 u74 74),Z2242,Z2242⟩,⟨Z3083,(R (R Z7845 u64 64) u110 110),Z3083,Z3083⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4688,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u14 Z1508 14),Z6174,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2598,Z7190,Z2598,Z2598⟩,Z3351⟩,⟨⟨Z895,(R (R Z5126 u32 32) u96 96),Z895,Z895⟩,⟨(R u4 Z1822 4),(R (R Z6698 u64 64) u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),(R Z7387 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,(R Z5559 u112 112),Z1129,Z1129⟩,⟨Z2050,Z6917,Z2050,Z2050⟩,⟨(R u57 Z2918 57),Z7641,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z384,(R (R Z4452 u32 32) u96 96),Z384,Z384⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z5687 u112 112),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R Z2319 u47 47),(R Z7070 u74 74),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u14 Z664 14),(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6322,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2663,Z7229,Z2663,Z2663⟩,Z3451⟩,⟨⟨(R Z968 u91 91),(R Z5251 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1863 68),(R Z6739 u74 74),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),(R Z7430 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4137 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1172,(R (R Z5597 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u57 Z2095 57),Z6944,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),(R Z7693 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z518,Z4490,Z518,Z518⟩,⟨Z1435,Z5826,Z1435,Z1435⟩,⟨(R u14 Z2368 14),(R (R Z7114 u74 74) u110 110),(R u14 Z2368 14),(R u14 Z2368 14)⟩,(R Z3206 u122 122)⟩,⟨⟨Z716,(R (R (R Z4987 u32 32) u79 79) u96 96),Z716,Z716⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6448 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2698,(R Z7279 u110 110),Z2698,Z2698⟩,Z3540⟩,⟨⟨(R u68 Z1006 68),Z5339,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,Z6781,Z1924,Z1924⟩,⟨Z2806,(R Z7460 u64 64),Z2806,Z2806⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3795,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1942,Z6787,Z1942,Z1942⟩,⟨(R u53 Z2817 53),Z7468,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4196 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1180,(R (R Z5604 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u121 Z2121 121),Z6965,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2950 57),Z7712,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4508,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1444 u91 91),(R Z5849 u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R u111 Z2448 111) u112 112),(R (R Z7124 u74 74) u110 110),(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z728 u47 47),(R (R Z4995 u79 79) u112 112),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u65 Z1692 65),Z6494,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2706,(R (R Z7289 u64 64) u110 110),Z2706,Z2706⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1076,Z1076⟩,⟨Z1973,Z6846,Z1973,Z1973⟩,⟨Z2857,Z7522,Z2857,Z2857⟩⟩,⟨⟨Z310,(R (R (R Z4320 u32 32) u91 91) u96 96),Z310,Z310⟩,⟨(R Z1230 u96 96),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2221 111),Z7016,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z3027 121),(R Z7790 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4640,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,(R Z6102 u74 74),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z7169 u64 64) u74 74) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3301⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,(R Z6652 u64 64),Z1782,Z1782⟩,⟨(R u53 Z2728 53),(R Z7339 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3882,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1118,(R (R Z5513 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u111 Z2023 111),(R (R Z6900 u64 64) u74 74),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2904,Z7599,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4425 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,(R (R Z5649 u32 32) u96 96),Z1299,Z1299⟩,⟨(R Z2268 u42 42),(R (R Z7052 u64 64) u74 74),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3095⟩,⟨⟨(R u14 Z653 14),Z4716,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u14 Z1519 14),(R Z6278 u110 110),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2613,Z7196,Z2613,Z2613⟩,Z3359⟩,⟨⟨Z913,(R (R Z5236 u32 32) u96 96),Z913,Z913⟩,⟨(R u4 Z1834 4),Z6716,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),Z7399,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4080 u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,Z5575,Z1146,Z1146⟩,⟨Z2060,Z6926,Z2060,Z2060⟩,⟨(R u57 Z2927 57),(R Z7659 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4460 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,Z5730,Z1347,Z1347⟩,⟨(R u111 Z2336 111),(R Z7076 u74 74),(R u111 Z2336 111),(R u111 Z2336 111)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u14 Z669 14),(R (R Z4960 u79 79) u91 91),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1567,Z6342,Z1567,Z1567⟩,⟨Z2669,(R Z7244 u110 110),Z2669,Z2669⟩,Z3467⟩,⟨⟨(R u4 Z978 4),Z5290,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),(R Z6746 u74 74),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2780 117),Z7439,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R (R Z5350 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1948,(R Z6792 u64 64),Z1948,Z1948⟩,⟨(R u53 Z2821 53),(R Z7475 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z251,Z4232,Z251,Z251⟩,⟨Z1189,(R (R Z5617 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u121 Z2128 121),Z6976,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2999,(R Z7723 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z554 4),Z4532,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1469,Z5970,Z1469,Z1469⟩,⟨(R (R u111 (R Z2452 u79 79) 111) u112 112),(R Z7131 u74 74),(R (R u111 (R Z2452 u79 79) 111) u112 112),(R (R u111 (R Z2452 u79 79) 111) u112 112)⟩,(R u111 Z3243 111)⟩,⟨⟨(R u14 Z771 14),(R (R Z5029 u79 79) u112 112),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1706,Z6526,Z1706,Z1706⟩,⟨Z2713,Z7296,Z2713,Z2713⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3864,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1101,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1101,Z1101⟩,⟨Z1977,Z6872,Z1977,Z1977⟩,⟨(R Z2881 u64 64),Z7555,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4344 u91 91) u112 112),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1234 u96 96),(R (R (R Z5636 u32 32) u96 96) u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2228 111),(R Z7023 u110 110),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z3039 121),(R Z7828 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4656 u112 112),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1497,(R Z6130 u74 74),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7178,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z859,(R (R Z5118 u32 32) u96 96),Z859,Z859⟩,⟨Z1803,Z6666,Z1803,Z1803⟩,⟨(R u53 Z2735 53),Z7353,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3886,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1122,(R (R Z5518 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2033,Z6905,Z2033,Z2033⟩,⟨Z2908,(R Z7619 u110 110),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4438 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1310,(R Z5656 u112 112),Z1310,Z1310⟩,⟨Z2278,(R Z7058 u74 74),Z2278,Z2278⟩,(R Z3099 u122 122)⟩,⟨⟨(R u14 Z657 14),(R Z4904 u79 79),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1535,Z6294,Z1535,Z1535⟩,⟨Z2648,Z7205,Z2648,Z2648⟩,Z3413⟩,⟨⟨Z924,(R (R Z5241 u32 32) u96 96),Z924,Z924⟩,⟨(R u68 Z1851 68),(R Z6731 u74 74),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),Z7417,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4100 u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1160,(R (R Z5589 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2072,Z6934,Z2072,Z2072⟩,⟨(R u121 Z2936 121),(R Z7674 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4466 u32 32) u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1364,(R Z5736 u112 112),Z1364,Z1364⟩,⟨(R u14 Z2352 14),(R (R Z7081 u64 64) u74 74),(R u14 Z2352 14),(R u14 Z2352 14)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u14 Z676 14),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1571,Z6394,Z1571,Z1571⟩,⟨Z2689,(R Z7253 u110 110),Z2689,Z2689⟩,Z3489⟩,⟨⟨(R u4 Z986 4),(R Z5296 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),Z6758,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),Z7447,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),(R Z5366 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,Z6821,Z1954,Z1954⟩,⟨(R u117 Z2835 117),(R Z7482 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4252,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1207 u32 32),(R (R Z5623 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6986,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u57 Z3003 57),(R Z7758 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4596 u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1473,(R Z6028 u64 64),Z1473,Z1473⟩,⟨Z2469,(R (R Z7141 u74 74) u110 110),Z2469,Z2469⟩,(R u111 Z3247 111)⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z5040 u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1744,Z6564,Z1744,Z1744⟩,⟨Z2717,Z7301,Z2717,Z2717⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3874,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1107,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1107,Z1107⟩,⟨(R Z2002 u47 47),(R Z6883 u64 64),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2894,(R Z7574 u110 110),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z339 4),(R Z4368 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),(R (R Z5640 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2234 111),(R Z7032 u110 110),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3074 u64 64),(R Z7838 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z644,Z4676,Z644,Z644⟩,⟨Z1505,(R Z6162 u74 74),Z1505,Z1505⟩,⟨Z2582,(R Z7184 u110 110),Z2582,Z2582⟩,Z3331⟩,⟨⟨Z885,(R (R Z5123 u32 32) u96 96),Z885,Z885⟩,⟨Z1815,(R Z6676 u110 110),Z1815,Z1815⟩,⟨(R u117 Z2739 117),(R Z7366 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4060 u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1126,(R Z5525 u112 112),Z1126,Z1126⟩,⟨Z2044,Z6911,Z2044,Z2044⟩,⟨(R u57 Z2914 57),Z7633,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1319,Z5676,Z1319,Z1319⟩,⟨Z2295,(R Z7066 u74 74),Z2295,Z2295⟩,(R Z3104 u122 122)⟩,⟨⟨(R u14 Z661 14),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6310,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2660,(R Z7223 u110 110),Z2660,Z2660⟩,Z3425⟩,⟨⟨(R Z964 u91 91),(R (R Z5245 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),(R Z6736 u74 74),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),Z7425,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4116 u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1166,(R (R Z5593 u32 32) u96 96),Z1166,Z1166⟩,⟨(R Z2081 u112 112),Z6939,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2940 121),(R (R Z7684 u64 64) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z514,Z4484,Z514,Z514⟩,⟨(R Z1415 u32 32),(R Z5817 u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2362,(R (R Z7106 u64 64) u74 74),Z2362,Z2362⟩,Z3183⟩,⟨⟨Z710,(R (R (R (R Z4984 u32 32) u79 79) u96 96) u112 112),Z710,Z710⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6422,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2694,(R Z7264 u64 64),Z2694,Z2694⟩,Z3506⟩,⟨⟨(R u68 Z999 68),(R Z5326 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),Z6773,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2788 117),(R Z7452 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3840,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R Z5399 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1966,Z6833,Z1966,Z1966⟩,⟨(R u117 Z2845 117),Z7502,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z302,Z4272,Z302,Z302⟩,⟨Z1218,(R (R Z5628 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2198,Z7003,Z2198,Z2198⟩,⟨(R u57 Z3013 57),(R Z7778 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4626,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1478,Z6077,Z1478,Z1478⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z7159 u74 74) u110 110),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3259⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5048 u79 79),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u106 Z1752 106),Z6622,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2723 53),Z7309,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3878,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,(R (R Z5493 u91 91) u112 112),Z1114,Z1114⟩,⟨(R u111 Z2012 111),(R Z6890 u74 74),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2900,Z7582,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z346 4),Z4380,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R (R Z5644 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,(R Z7038 u74 74),Z2248,Z2248⟩,⟨Z3084,(R (R Z7851 u64 64) u110 110),Z3084,Z3084⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4692,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1509,Z6210,Z1509,Z1509⟩,⟨Z2602,Z7191,Z2602,Z2602⟩,Z3352⟩,⟨⟨Z897,(R (R Z5195 u32 32) u96 96),Z897,Z897⟩,⟨(R u4 Z1825 4),(R (R Z6700 u64 64) u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),(R Z7388 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4070 u32 32) u79 79) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1132,(R Z5566 u112 112),Z1132,Z1132⟩,⟨Z2053,Z6920,Z2053,Z2053⟩,⟨(R u57 Z2920 57),Z7643,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,(R (R Z4453 u32 32) u96 96),Z387,Z387⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z5691 u112 112),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2320,(R Z7071 u74 74),Z2320,Z2320⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u14 Z665 14),(R (R Z4954 u79 79) u91 91),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1553,Z6326,Z1553,Z1553⟩,⟨Z2665,Z7232,Z2665,Z2665⟩,Z3456⟩,⟨⟨(R Z969 u91 91),Z5256,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),(R Z6740 u74 74),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),(R Z7433 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4139 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1176,(R (R Z5599 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6945 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2944 121),Z7699,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4492,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1436,(R Z5838 u112 112),Z1436,Z1436⟩,⟨(R u111 Z2438 111),(R (R Z7117 u64 64) u74 74),(R u111 Z2438 111),(R u111 Z2438 111)⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z717,(R (R (R Z4988 u32 32) u79 79) u96 96),Z717,Z717⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z6470,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2699,(R Z7282 u64 64),Z2699,Z2699⟩,Z3542⟩,⟨⟨(R u68 Z1008 68),(R (R Z5340 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,Z6782,Z1935,Z1935⟩,⟨(R u53 Z2807 53),Z7461,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3797,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),(R (R Z5346 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1945,Z6788,Z1945,Z1945⟩,⟨(R u53 Z2818 53),(R Z7470 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z225,(R (R Z4204 u32 32) u96 96),Z225,Z225⟩,⟨Z1181,(R (R Z5605 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u121 Z2123 121),(R Z6967 u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),(R Z7714 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z546,Z4512,Z546,Z546⟩,⟨(R (R Z1445 u91 91) u96 96),Z5858,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R u111 (R Z2449 u79 79) 111) u112 112),(R Z7126 u74 74),(R (R u111 (R Z2449 u79 79) 111) u112 112),(R (R u111 (R Z2449 u79 79) 111) u112 112)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z729 u47 47),(R Z5000 u79 79),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u65 Z1698 65),Z6496,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2707,(R Z7292 u64 64),Z2707,Z2707⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1087,(R (R Z5424 u91 91) u112 112),Z1087,Z1087⟩,⟨(R Z1974 u110 110),(R Z6852 u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2859,Z7525,Z2859,Z2859⟩⟩,⟨⟨(R Z328 u79 79),(R Z4324 u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1231,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1231,Z1231⟩,⟨(R u111 Z2222 111),(R Z7018 u110 110),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z3028 121),(R (R Z7793 u64 64) u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z599,(R Z4650 u112 112),Z599,Z599⟩,⟨Z1487,(R Z6106 u74 74),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7172 u64 64) u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R Z3311 u112 112)⟩,⟨⟨(R u65 Z845 65),(R (R Z5102 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z6654,Z1787,Z1787⟩,⟨(R u53 Z2729 53),(R Z7342 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3883,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1119,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1119,Z1119⟩,⟨Z2026,Z6901,Z2026,Z2026⟩,⟨Z2905,(R Z7601 u110 110),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4428 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1300,(R (R Z5651 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u106 Z2270 106),(R Z7053 u74 74),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3096⟩,⟨⟨(R u14 Z654 14),Z4720,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u14 Z1520 14),(R Z6280 u110 110),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2623,(R Z7198 u110 110),Z2623,Z2623⟩,Z3373⟩,⟨⟨Z914,(R (R Z5238 u32 32) u96 96),Z914,Z914⟩,⟨(R u4 Z1836 4),Z6719,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),Z7400,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4088 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1153,Z5583,Z1153,Z1153⟩,⟨Z2062,(R Z6928 u110 110),Z2062,Z2062⟩,⟨(R u57 Z2928 57),Z7661,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4461 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,(R Z5732 u112 112),Z1349,Z1349⟩,⟨(R Z2346 u110 110),(R Z7077 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u14 Z670 14),(R (R Z4961 u79 79) u91 91),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1568,(R Z6346 u64 64),Z1568,Z1568⟩,⟨Z2670,(R Z7247 u64 64),Z2670,Z2670⟩,Z3469⟩,⟨⟨(R u4 Z980 4),(R Z5292 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),(R (R Z6747 u64 64) u74 74),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2781 117),(R Z7440 u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),(R (R Z5351 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1949,Z6800,Z1949,Z1949⟩,⟨(R u53 Z2822 53),Z7477,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z264,Z4240,Z264,Z264⟩,⟨Z1192,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1192,Z1192⟩,⟨(R u106 Z2164 106),(R Z6978 u110 110),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3000 57),(R Z7737 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4544,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1470,Z5982,Z1470,Z1470⟩,⟨(R u111 (R Z2453 u79 79) 111),(R (R Z7133 u74 74) u110 110),(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3244⟩,⟨⟨(R u14 Z773 14),(R Z5034 u79 79),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1712,(R Z6532 u64 64),Z1712,Z1712⟩,⟨Z2714,Z7297,Z2714,Z2714⟩,Z3569⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3866,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1103,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1103,Z1103⟩,⟨Z1984,(R Z6873 u64 64),Z1984,Z1984⟩,⟨(R Z2883 u64 64),(R Z7556 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4348 u91 91),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1235,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1235,Z1235⟩,⟨Z2230,(R Z7026 u64 64),Z2230,Z2230⟩,⟨Z3052,(R (R Z7829 u64 64) u110 110),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z607 14),(R Z4658 u112 112),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1498,(R Z6142 u74 74),Z1498,Z1498⟩,⟨Z2560,Z7179,Z2560,Z2560⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z864,(R (R Z5119 u32 32) u96 96),Z864,Z864⟩,⟨Z1808,(R Z6670 u64 64),Z1808,Z1808⟩,⟨(R u53 Z2736 53),(R Z7358 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3922 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1123,(R (R Z5519 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2038,Z6907,Z2038,Z2038⟩,⟨Z2909,(R Z7623 u110 110),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1313,Z5657,Z1313,Z1313⟩,⟨(R u106 Z2282 106),(R Z7059 u74 74),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3100 u122 122)⟩,⟨⟨(R u14 Z658 14),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1544,Z6298,Z1544,Z1544⟩,⟨Z2649,Z7217,Z2649,Z2649⟩,Z3415⟩,⟨⟨Z935,(R (R Z5242 u32 32) u96 96),Z935,Z935⟩,⟨(R u68 Z1853 68),(R Z6732 u74 74),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,(R Z7419 u110 110),Z2753,Z2753⟩,Z3726⟩⟩,⟨⟨⟨Z175,(R Z4104 u79 79),Z175,Z175⟩,⟨Z1161,(R (R Z5590 u32 32) u96 96),Z1161,Z1161⟩,⟨(R Z2077 u112 112),Z6935,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2937 121),Z7676,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4468 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1367,(R Z5737 u112 112),Z1367,Z1367⟩,⟨Z2356,(R Z7084 u74 74),Z2356,Z2356⟩,(R Z3180 u64 64)⟩,⟨⟨Z706,(R (R (R Z4980 u32 32) u79 79) u96 96),Z706,Z706⟩,⟨Z1572,(R Z6400 u64 64),Z1572,Z1572⟩,⟨Z2690,Z7259,Z2690,Z2690⟩,Z3498⟩,⟨⟨(R u4 Z987 4),Z5305,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),(R Z6760 u110 110),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2785 117),Z7448,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1059 117),Z5371,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1957,Z6823,Z1957,Z1957⟩,⟨(R u117 Z2836 117),(R Z7484 u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4261 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1208 u32 32),(R (R Z5624 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R Z6991 u64 64),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨(R u57 Z3010 57),(R Z7759 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4600,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1474,(R Z6030 u74 74),Z1474,Z1474⟩,⟨Z2472,(R (R Z7148 u74 74) u110 110),Z2472,Z2472⟩,(R u111 Z3254 111)⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R Z5041 u79 79) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u106 Z1746 106),(R Z6568 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2718,(R Z7303 u110 110),Z2718,Z2718⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1108,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1108,Z1108⟩,⟨(R u111 Z2005 111),(R Z6884 u74 74),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2895,Z7576,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4369 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),(R (R Z5641 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,(R (R Z7033 u64 64) u110 110),Z2235,Z2235⟩,⟨(R Z3075 u64 64),(R (R Z7839 u64 64) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z645,Z4680,Z645,Z645⟩,⟨(R u14 Z1506 14),(R (R Z6166 u64 64) u74 74),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2583,(R Z7187 u64 64),Z2583,Z2583⟩,Z3337⟩,⟨⟨Z888,(R (R Z5124 u32 32) u96 96),Z888,Z888⟩,⟨Z1816,(R Z6688 u64 64),Z1816,Z1816⟩,⟨(R u117 Z2740 117),(R Z7369 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4064 u79 79) u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1127,(R Z5535 u112 112),Z1127,Z1127⟩,⟨Z2046,(R Z6913 u110 110),Z2046,Z2046⟩,⟨(R u57 Z2916 57),Z7635,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4445 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1325,Z5681,Z1325,Z1325⟩,⟨(R Z2316 u47 47),(R (R Z7067 u64 64) u74 74),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3105⟩,⟨⟨(R u14 Z662 14),(R (R Z4930 u79 79) u112 112),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6314,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2661,(R Z7226 u64 64),Z2661,Z2661⟩,Z3427⟩,⟨⟨Z966,(R (R Z5246 u32 32) u96 96),Z966,Z966⟩,⟨(R u68 Z1860 68),(R Z6737 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z7428,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4118 u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1167,(R (R Z5594 u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z2082 u112 112),Z6940,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2941 121),Z7688,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z515,(R Z4486 u112 112),Z515,Z515⟩,⟨(R Z1419 u32 32),(R Z5821 u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u14 Z2363 14),(R Z7107 u74 74),(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3199⟩,⟨⟨Z711,(R (R (R Z4985 u32 32) u79 79) u96 96),Z711,Z711⟩,⟨(R (R Z1601 u91 91) u96 96),Z6426,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2696,Z7266,Z2696,Z2696⟩,Z3531⟩,⟨⟨(R u68 Z1002 68),(R (R Z5327 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),(R Z6775 u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2789 117),Z7455,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3841,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z5402 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,(R Z6835 u110 110),Z1969,Z1969⟩,⟨(R u117 Z2846 117),(R Z7508 u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z303,Z4303,Z303,Z303⟩,⟨Z1221,(R (R Z5629 u32 32) u96 96),Z1221,Z1221⟩,⟨(R Z2210 u47 47),(R Z7005 u110 110),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3014 57),(R Z7781 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4628,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1479,(R Z6086 u110 110),Z1479,Z1479⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7162 u64 64) u74 74),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3291⟩,⟨⟨(R u1 Z814 1),(R Z5053 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1755 106),(R Z6628 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2724 53),Z7310,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3879,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1115,(R (R Z5509 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u111 Z2014 111),(R Z6892 u74 74),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2901,(R Z7584 u110 110),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z347 4),Z4420,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R (R Z5646 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u42 42),(R Z7042 u74 74),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3086⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4700,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u14 Z1510 14),(R Z6218 u110 110),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2607 u122 122),Z7192,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3353⟩,⟨⟨Z899,(R (R (R Z5209 u32 32) u91 91) u96 96),Z899,Z899⟩,⟨(R u4 Z1828 4),(R Z6710 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R Z7393 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4071 u32 32) u79 79) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R Z5568 u112 112),Z1134,Z1134⟩,⟨Z2055,Z6922,Z2055,Z2055⟩,⟨(R u57 Z2921 57),(R Z7648 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4455 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z5692 u112 112),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R Z2321 u47 47),(R Z7072 u74 74),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u14 Z666 14),(R (R Z4955 u79 79) u91 91),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1564,Z6330,Z1564,Z1564⟩,⟨Z2666,(R Z7237 u64 64),Z2666,Z2666⟩,Z3460⟩,⟨⟨Z970,(R Z5261 u112 112),Z970,Z970⟩,⟨Z1871,(R Z6741 u74 74),Z1871,Z1871⟩,⟨(R u53 Z2761 53),Z7434,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4140 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1177,(R (R Z5600 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6958 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7701 u110 110),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z541 u79 79),Z4496,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5839 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u111 Z2439 111),(R Z7118 u74 74),(R u111 Z2439 111),(R u111 Z2439 111)⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z719,(R (R (R Z4989 u32 32) u79 79) u96 96),Z719,Z719⟩,⟨(R u1 Z1663 1),(R Z6478 u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2703,(R Z7283 u110 110),Z2703,Z2703⟩,Z3545⟩,⟨⟨(R u68 Z1010 68),(R (R Z5341 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z6783,Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z7462,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27139 ok27139)
