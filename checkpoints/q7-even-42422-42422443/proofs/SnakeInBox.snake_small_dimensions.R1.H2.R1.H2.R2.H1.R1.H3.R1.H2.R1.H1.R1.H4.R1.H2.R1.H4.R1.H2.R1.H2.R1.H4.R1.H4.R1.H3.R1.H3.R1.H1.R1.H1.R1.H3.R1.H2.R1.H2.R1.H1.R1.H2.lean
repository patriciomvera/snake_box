import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s35026 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1153035863212032012) (lf 90117)) (node (lf 1368103) (lf 126452763590758) (lf 1153029268558086192) (lf 1368103)) (node (lf 7822338331541218279556) (lf 1144013269854765108) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777063) (lf 983152) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1384593) (lf 3457393) (lf 7010438369321756573716) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 954849990474891294) (lf 1153049060707205182) (lf 91277957943849737030778894)) (node (lf 130306155323533) (lf 14227767350) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484301) (lf 828743703551475732) (lf 16980484301) (lf 16980484301))) (node (node (lf 1204243) (lf 810743599364210734) (lf 747680007824130070) (lf 1204243)) (node (lf 6936804533563976614036) (lf 963872580610506796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385299) (lf 1026922977138868282) (lf 5973385299) (lf 5973385299)) (node (lf 16443547829) (lf 140749837197368) (lf 16443547829) (lf 16443547829))) (node (node (lf 102264984453258) (lf 954875280114745420) (lf 7674593222366639472676) (lf 102264984453258)) (node (lf 68723570810925) (lf 1135002771930923054) (lf 68723570810925) (lf 68723570810925)) (node (lf 977398781112287384) (lf 1144027563506466894) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3211529) (lf 5682272791614206427148) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3260743) (lf 6936651389728249266190) (lf 1204359)) (node (lf 7046766631) (lf 810734797835304990) (lf 7674692312553558081592) (lf 7046766631)) (node (lf 127008023109831) (lf 8265105214304626065460) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755017) (lf 1144039658134372452) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624270987) (lf 3375485) (lf 6789149498030877360148) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 9298167906335885885470) (lf 140750776680518) (lf 8781505959783715618958)) (node (lf 100949364581849158054887438) (lf 983094) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718383) (lf 1022435872735952918) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 95666572230702) (lf 7305757412386998288406) (lf 1220629)) (node (lf 1515577) (lf 113257751363628) (lf 1515577) (lf 1515577)) (node (lf 972894631594852500) (lf 7896161338824648720460) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 139654554501334) (lf 140754334220348) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 52231030431771) (lf 113258624057422) (lf 140748494979108) (lf 52231030431771)) (node (lf 8523341879) (lf 113261375242286) (lf 8523341879) (lf 8523341879)) (node (lf 69825364418639) (lf 1026937270790029396) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326229) (lf 7010456379322219577356) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1351813) (lf 3277145) (lf 7674593210272011567118) (lf 1351813)) (node (lf 15637881001) (lf 6862999530218191224862) (lf 7969930289725995352120) (lf 15637881001)) (node (lf 7047159881) (lf 1144013269855240244) (lf 7047159881) (lf 7047159881)) (node (lf 1007725) (lf 1022408384273760268) (lf 1007725) (lf 1007725))) (node (node (lf 43433863667727) (lf 837756401035460638) (lf 828743701605318676) (lf 43433863667727)) (node (lf 1466419) (lf 927837185984806956) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 1144052852273938486) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 1022424878559035428) (lf 679987) (lf 679987))) (node (node (lf 118208171548823) (lf 1144013270325116980) (lf 1153040261929697302) (lf 118208171548823)) (node (lf 1531963) (lf 15435874348) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 1008918474234003532) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606975724) (lf 1044959922079203408) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15100797081) (lf 1144030862511161428) (lf 8560136018197622521894) (lf 15100797081)) (node (lf 139650796044446) (lf 963865985822670894) (lf 139650796044446) (lf 139650796044446)) (node (lf 140752589619408) (lf 14362214486) (lf 140752589619408) (lf 140752589619408)) (node (lf 3162407) (lf 7969741114352389636108) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204817) (lf 3457383) (lf 846754801579950094) (lf 204817)) (node (lf 33538393350157) (lf 1144001175226859550) (lf 1153030368875036732) (lf 33538393350157)) (node (lf 13893198019) (lf 13690830902) (lf 13893198019) (lf 13893198019)) (node (lf 1859755) (lf 1022413881966198798) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 113258757996588) (lf 936830092662407188) (lf 1140973581)) (node (lf 33538661720085) (lf 98964099989548) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085556937) (lf 9298113878533520130106) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056518695862450) (lf 1130506872374657072) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393367) (lf 138547391594550) (lf 7969822186842263846938) (lf 12416393367)) (node (lf 4094124077) (lf 139646433427500) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769431) (lf 963883578008715342) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153061709118554302) (lf 7674485122781442850828) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 8338730055520019054755) (lf 1106040) (lf 8560118009296671146032) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1035923579323858990) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644037) (lf 1144031961552978006) (lf 134705812644037) (lf 134705812644037)) (node (lf 3391797) (lf 828739303558807564) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 1153049057351761932) (lf 155659)) (node (lf 88859811120682653817520134) (lf 1135033558861054054) (lf 1153030368069730352) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 9371783757939645825076) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 17046683768) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1646761) (lf 3391859) (lf 6789095454835348815892) (lf 1646761)) (node (lf 97318524477583) (lf 8265105202209998159902) (lf 936856480941473860) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 1135023662652096566) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211023) (lf 1022431474555158548) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570207763) (lf 918829990421299246) (lf 7010555464011580047382) (lf 5570207763)) (node (lf 9002857884217955877012) (lf 102262634922028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385285) (lf 9298194943326812946490) (lf 5973385285) (lf 5973385285)) (node (lf 8121147495) (lf 1022421581634715708) (lf 8121147495) (lf 8121147495))) (node (node (lf 221197) (lf 112159112429644) (lf 7674638258362913259556) (lf 221197)) (node (lf 12685099188) (lf 102266258800686) (lf 12685099188) (lf 12685099188)) (node (lf 794709) (lf 963886876543598676) (lf 794709) (lf 794709)) (node (lf 3326217) (lf 6789077436038792790028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3457359) (lf 1153003977508569102) (lf 1335435)) (node (lf 3825606697) (lf 1008893184392396830) (lf 1153024871048380472) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 125356405981236) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642313) (lf 1135033558257041510) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155085) (lf 3473789) (lf 6936768486617095995412) (lf 1155085)) (node (lf 62125695688749) (lf 1026907584512950302) (lf 1153040265822011472) (lf 62125695688749)) (node (lf 114912858267791) (lf 1135030259721961526) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 846761398985261082) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117110136316053) (lf 1135002772535476270) (lf 1153024868766679062) (lf 117110136316053)) (node (lf 3825655833) (lf 1008922871206674476) (lf 3825655833) (lf 3825655833)) (node (lf 1098997070629994644) (lf 8486457149184428113996) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 13872496543863466164280) (lf 1022425980218163268) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 52231030431759) (lf 113258758340686) (lf 7010555472807673069606) (lf 52231030431759)) (node (lf 34638576148527) (lf 9298086850338686091310) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393488019486) (lf 1035944470044786772) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277079) (lf 7969687071156861091852) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3277151) (lf 7010555459613533536270) (lf 188423)) (node (lf 3959791659) (lf 810734802398773278) (lf 972878680890736696) (lf 3959791659)) (node (lf 15638012103) (lf 918836583665713206) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 1022424876948422668) (lf 811051) (lf 811051))) (node (node (lf 96217938927759) (lf 963857190736281630) (lf 7969840197942238478356) (lf 96217938927759)) (node (lf 3557187603) (lf 1008901980485435436) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192781) (lf 8265060181606887161914) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 1044959919126413348) (lf 2007267) (lf 2007267))) (node (node (lf 963853893275631750) (lf 117653515976709) (lf 7010510430214329516058) (lf 963853893275631750)) (node (lf 105016045559979) (lf 17046683692) (lf 105016045559979) (lf 105016045559979)) (node (lf 118211661586583) (lf 9371972922318135263308) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548161054703804) (lf 140752723837016) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15033680024) (lf 1035945571099918422) (lf 891803991993270310) (lf 15033680024)) (node (lf 4228325425) (lf 126455514972206) (lf 4228325425) (lf 4228325425)) (node (lf 811043) (lf 1008923971792142422) (lf 811043) (lf 811043)) (node (lf 3309863) (lf 7231916387398939181068) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598041) (lf 3228009) (lf 7305793436785970806798) (lf 598041)) (node (lf 90673421238059478307651596) (lf 8412553054010376405022) (lf 972880879913992252) (lf 90673421238059478307651596)) (node (lf 5436448843) (lf 112158239719478) (lf 5436448843) (lf 5436448843)) (node (lf 1941613) (lf 1130507969604599822) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 125353251864620) (lf 1153040261795479572) (lf 5435957261)) (node (lf 93091568025198314593222676) (lf 112155286749228) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1008921229322190992) (lf 9298122885732774887482) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121131093) (lf 1044959919931719728) (lf 8121131093) (lf 8121131093))) (node (node (lf 14563877013) (lf 954865384510095418) (lf 1153024869035114522) (lf 14563877013)) (node (lf 4094124085) (lf 810743597954924590) (lf 4094124085) (lf 4094124085)) (node (lf 103972048137830297584074776) (lf 126457662455886) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17249059068) (lf 5682263784414951669772) (lf 17249059068) (lf 17249059068))) (node (node (lf 88253503491431971867082756) (lf 1026943869269082208) (lf 7305757426680649449520) (lf 88253503491431971867082756)) (node (lf 55531042021443) (lf 1144009971320356910) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229124) (lf 15033368672) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359031) (lf 7674692288364302270476) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 6789068429939049660430) (lf 548883)) (node (lf 8486285992611741450374) (lf 139646903238768) (lf 972874282844225584) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 9371864822732938641460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 9298185957018279116896) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812045835) (lf 3375481) (lf 693635712783958036) (lf 1812045835)) (node (lf 96218744414351) (lf 123155906297886) (lf 140750642462788) (lf 96218744414351)) (node (lf 1695823) (lf 117655261069366) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 1022401787874983958) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 963865983540641797) (lf 6936804516513626652694) (lf 12013707411)) (node (lf 31339772698647) (lf 1008918473160097836) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530437) (lf 1144016568390189114) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 1022425979681292348) (lf 8523800663) (lf 8523800663))) (node (node (lf 499725) (lf 954876379626373198) (lf 7674674287159932289060) (lf 499725)) (node (lf 16912982196) (lf 837765196256067630) (lf 16912982196) (lf 16912982196)) (node (lf 8389304397) (lf 14227996756) (lf 8389304397) (lf 8389304397)) (node (lf 3211535) (lf 7674521151578461880332) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3260753) (lf 7010456380421731205134) (lf 1597603)) (node (lf 11879653543) (lf 1144001175226777630) (lf 8560145035292481929272) (lf 11879653543)) (node (lf 5436416071) (lf 138550545711156) (lf 5436416071) (lf 5436416071)) (node (lf 128108541542600) (lf 1144052852273938544) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5167751181) (lf 3408255) (lf 792714904586289172) (lf 5167751181)) (node (lf 7583703085) (lf 9298194927933650157598) (lf 140751984640088) (lf 7583703085)) (node (lf 936862535504150670) (lf 126451354222646) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577312605488242360368) (lf 1022431474957811738) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 954862087250813060) (lf 954862082686615559) (lf 1153025968278323222) (lf 954862087250813060)) (node (lf 8120639541) (lf 1144030862041055276) (lf 8120639541) (lf 8120639541)) (node (lf 52232775721031) (lf 963882478497087564) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 1044959921273897028) (lf 1007675) (lf 1007675))) (node (node (lf 12819095707) (lf 1026937272199315540) (lf 8560081975002093977638) (lf 12819095707)) (node (lf 34638307647519) (lf 954858786031042606) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510338137) (lf 116556286525524) (lf 6510338137) (lf 6510338137)) (node (lf 3490077) (lf 6493992581253686394892) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1237127) (lf 3375461) (lf 8560081961807954444302) (lf 1237127)) (node (lf 11745452195) (lf 927828389891850270) (lf 1153049060304551992) (lf 11745452195)) (node (lf 14564335817) (lf 1008908577555300406) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 1044959917515800588) (lf 1941731) (lf 1941731))) (node (node (lf 113810124955787) (lf 86869471903749) (lf 7674701299961603538964) (lf 113810124955787)) (node (lf 12148170899) (lf 1144009971319816236) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298487312) (lf 113262180548666) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 846767996055027750) (lf 2023635) (lf 2023635))) (node (node (lf 1677910037) (lf 1105974) (lf 7010555466210603302938) (lf 1677910037)) (node (lf 103916399583387) (lf 1144039658134208556) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108004270019068054) (lf 1144026463994839116) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14093884496544902398014) (lf 5460875833932270125068) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1335331) (lf 15033171973) (lf 1153049059096592422) (lf 1335331)) (node (lf 175926021685296) (lf 139649654702126) (lf 175926021685296) (lf 175926021685296)) (node (lf 1859747) (lf 9298185951520720978006) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 8560081960708442816524) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253511) (lf 3359083) (lf 1153030365788028942) (lf 1253511)) (node (lf 26941189349391) (lf 112160789856286) (lf 7969885257028256448574) (lf 26941189349391)) (node (lf 7315529805) (lf 13825065014) (lf 7315529805) (lf 7315529805)) (node (lf 7584194605) (lf 1022431474152505358) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456911) (lf 7516553223) (lf 6789095455934860443670) (lf 11879456911)) (node (lf 99517816152213) (lf 442412) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 126456320278586) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 1022420481854636088) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 1026922978548154426) (lf 1153025968546758682) (lf 1269787)) (node (lf 8389107771) (lf 927837185984872494) (lf 8389107771) (lf 8389107771)) (node (lf 119311441764505) (lf 139651802185806) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249042656) (lf 6936642381429482881036) (lf 17249042656) (lf 17249042656))) (node (node (lf 125905424130211) (lf 125353251962980) (lf 8560136023695180660784) (lf 125905424130211)) (node (lf 97926681115941660810297348) (lf 837768490630168628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 15301738596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522871) (lf 1153024868095590412) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 666610816484802574) (lf 1204357)) (node (lf 1384489) (lf 139646903238776) (lf 140749300285488) (lf 1384489)) (node (lf 127007486189767) (lf 116560312827956) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755045) (lf 9371981942711529554020) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476770955) (lf 3473785) (lf 6936714443421567451156) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 138549069316126) (lf 1153035867104346182) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 15033172022) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 1022420479572934678) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 1026916381478387758) (lf 828744801116946454) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 963883575726948396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 927853680941187148) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 103360737558588) (lf 7986667575) (lf 7986667575))) (node (node (lf 34636696870935) (lf 1008919575154917454) (lf 1153024869706203172) (lf 34636696870935)) (node (lf 4228341791) (lf 112161863598126) (lf 4228341791) (lf 4228341791)) (node (lf 53332690001999) (lf 8412724220483030745172) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178773) (lf 1153003977374351372) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3473751) (lf 7674584203072756809742) (lf 303109)) (node (lf 12416524453) (lf 783713204097630238) (lf 1153029269094957112) (lf 12416524453)) (node (lf 5973286981) (lf 9371972909123995729972) (lf 5973286981) (lf 5973286981)) (node (lf 128108541313192) (lf 675616916563476492) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 112159649513604) (lf 116557158711303) (lf 7010591491709087449108) (lf 112159649513604)) (node (lf 97318457376912) (lf 1144001175227400222) (lf 97318457376912) (lf 97318457376912)) (node (lf 1071970524325265550) (lf 138546787516470) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958515) (lf 1044959918455324698) (lf 958515) (lf 958515))) (node (node (lf 84023517438318590189256710) (lf 98964972896308) (lf 936831192174034966) (lf 84023517438318590189256710)) (node (lf 12416614552) (lf 1135024762163740716) (lf 12416614552) (lf 12416614552)) (node (lf 52232641372183) (lf 13691125836) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072701) (lf 124807858077766) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031895) (lf 116557159006292) (lf 7674674288259443916838) (lf 105014032031895)) (node (lf 140200551866543) (lf 117659421818926) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345441489) (lf 9372081013107238862932) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227941) (lf 7674584201973245181964) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335879) (lf 3539301) (lf 7674674275065304383502) (lf 335879)) (node (lf 12550758539) (lf 1026907583170396190) (lf 8560172059089269456956) (lf 12550758539)) (node (lf 5302231115) (lf 1135009369000722486) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 1022401787338113038) (lf 2056431) (lf 2056431))) (node (node (lf 7600770206283894702214) (lf 98964972404780) (lf 1153025968144105492) (lf 7600770206283894702214)) (node (lf 1482805) (lf 927840484519739436) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 7896161328929044070458) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056371) (lf 936839988602601510) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 7516635143) (lf 1153018271965249562) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 1144040757645852716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777753) (lf 117661569302606) (lf 1777753) (lf 1777753)) (node (lf 141304358887615) (lf 6493893502061884063756) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013838499) (lf 1089648) (lf 7305739412282139934768) (lf 12013838499)) (node (lf 13356277955) (lf 8486529190285791756334) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 117655798153302) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440943) (lf 7231952416195958210572) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1253509) (lf 3285391) (lf 140747018584078) (lf 1253509)) (node (lf 34637770743823) (lf 113260301500446) (lf 1153035866567475262) (lf 34637770743823)) (node (lf 114912724082829) (lf 113257751363638) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 140752723230734) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940557) (lf 138547391594540) (lf 1153006177068728342) (lf 14026940557)) (node (lf 134702591025317) (lf 139646432886828) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134467) (lf 139650460008506) (lf 14430134467) (lf 14430134467)) (node (lf 16980549861) (lf 972878681226281016) (lf 16980549861) (lf 16980549861))) (node (node (lf 102815008776331) (lf 102262634921991) (lf 972862188216320026) (lf 102815008776331)) (node (lf 499757) (lf 1008901980485500974) (lf 499757) (lf 499757)) (node (lf 123709622493337) (lf 9371981930616901648462) (lf 123709622493337) (lf 123709622493337)) (node (lf 3416479) (lf 7969660049559096819724) (lf 3416479) (lf 3416479))) (node (node (lf 1026913085091496068) (lf 1135032459349426276) (lf 855780692532379696) (lf 1026913085091496068)) (node (lf 117111747322053) (lf 1008905279020384308) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798886) (lf 15435956326) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440955) (lf 1153025967607234572) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 972854491634925580) (lf 155653)) (node (lf 56628540203047) (lf 126451354222599) (lf 7674737344151785357360) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 102266661453876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288199) (lf 16912449648) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1646737) (lf 3482023) (lf 7969669061156398088212) (lf 1646737)) (node (lf 97318524510375) (lf 9298113863140357341214) (lf 7674737355146901635140) (lf 97318524510375)) (node (lf 130305886822541) (lf 1008922871206674486) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 846758100450377748) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 95666437537838) (lf 1153012774138593302) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 12482723884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369477) (lf 1026922977675739194) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443416757) (lf 140752723574840) (lf 16443416757) (lf 16443416757))) (node (node (lf 1812111373) (lf 13691297868) (lf 6789194542823244169252) (lf 1812111373)) (node (lf 8389107765) (lf 1144009971319881774) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905540248) (lf 117661971955796) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227913) (lf 6051207673089068548108) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3293511) (lf 7010438366023221690382) (lf 1335431)) (node (lf 3288670245) (lf 86865042833438) (lf 7969840217733447778360) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 963869283820683316) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 9372081021903331885156) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476885643) (lf 3391869) (lf 7010510426915794632724) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 9371954882630858309662) (lf 1153049061244076102) (lf 8781505959233624260750)) (node (lf 100949364644900102929432590) (lf 16912449590) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 124804636852246) (lf 16040714415) (lf 16040714415))) (node (node (lf 5704687637) (lf 95665565057029) (lf 7674692293861860409366) (lf 5704687637)) (node (lf 3825655861) (lf 1135020364117164076) (lf 3825655861) (lf 3825655861)) (node (lf 1098997070630109332) (lf 116561923440716) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 66528305946681) (lf 1022424880303865918) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 34636696838159) (lf 113257214492679) (lf 1153049058962374692) (lf 34636696838159)) (node (lf 4228243487) (lf 8265069182209072152622) (lf 4228243487) (lf 4228243487)) (node (lf 52232641437727) (lf 1026937271326900308) (lf 52232641437727) (lf 52232641437727)) (node (lf 3162391) (lf 7231817308207136849932) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1613957) (lf 3293529) (lf 1153012773601722382) (lf 1613957)) (node (lf 8560118009301034123428) (lf 7822230222052832739358) (lf 936849883871707192) (lf 8560118009301034123428)) (node (lf 13490512069) (lf 1135006070466347060) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 1022418279878557708) (lf 892971) (lf 892971))) (node (node (lf 81604190059559036492267526) (lf 927828393717252126) (lf 1153022669609173012) (lf 81604190059559036492267526)) (node (lf 3691421747) (lf 954858784151683116) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192783) (lf 7600977394952135344186) (lf 62128917192783) (lf 62128917192783)) (node (lf 111830139851395718072385586) (lf 936838889090973732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118208171532435) (lf 102263507337270) (lf 1044917583902130198) (lf 118208171532435)) (node (lf 94905178124558541550665770) (lf 917548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804250415303) (lf 8486529206778466173004) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345131196) (lf 140752723771472) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15100797073) (lf 14362386518) (lf 1153024869840420902) (lf 15100797073)) (node (lf 139650795946142) (lf 9298122879135705120814) (lf 139650795946142) (lf 139650795946142)) (node (lf 827491) (lf 14362280022) (lf 827491) (lf 827491)) (node (lf 3211559) (lf 6789194529629104635916) (lf 3211559) (lf 3211559)))) (node (node (node (lf 335889) (lf 3539303) (lf 1153024868229808142) (lf 335889)) (node (lf 33538124849165) (lf 7527109338470707314718) (lf 936852082894962748) (lf 33538124849165)) (node (lf 13893197963) (lf 1026932871938015286) (lf 13893197963) (lf 13893197963)) (node (lf 2056395) (lf 1022418280012775438) (lf 2056395) (lf 2056395))) (node (node (lf 3288473615) (lf 116557158711340) (lf 1153035863748902932) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 1135006070465789996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556881) (lf 117660227125306) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007157) (lf 1022421580829409328) (lf 2007157) (lf 2007157))) (node (node (lf 14563877015) (lf 139646903238710) (lf 828747000140202010) (lf 14563877015)) (node (lf 499771) (lf 1144052852273938476) (lf 499771) (lf 499771)) (node (lf 66526963769429) (lf 9298122896727891165262) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555360443678910) (lf 639588119208902668) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1351717) (lf 16912523388) (lf 1153022671488221232) (lf 1351717)) (node (lf 14161633475) (lf 1035923579860729902) (lf 14161633475) (lf 14161633475)) (node (lf 134705812644005) (lf 125359358771296) (lf 134705812644005) (lf 134705812644005)) (node (lf 3424565) (lf 8560117989505461846028) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3522881) (lf 5682263785514463297550) (lf 286731)) (node (lf 127005338443943) (lf 1144040758115811430) (lf 936845485825196080) (lf 127005338443943)) (node (lf 56630151028807) (lf 7600977391653600460852) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805189808295) (lf 139654889193596) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7379454317793767374980) (lf 3424627) (lf 6936669407425293664276) (lf 7379454317793767374980)) (node (lf 131403519221927) (lf 963857189192777758) (lf 8560226106682844512324) (lf 131403519221927)) (node (lf 1062963875027697804) (lf 1144030862041055286) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584210991) (lf 1022435872601735188) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812127763) (lf 927837189676056622) (lf 7674638250666331865110) (lf 1812127763)) (node (lf 9002857885867424645268) (lf 1135009369000722476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385237) (lf 1135009369001164858) (lf 5973385237) (lf 5973385237)) (node (lf 8121147479) (lf 882808887701962812) (lf 8121147479) (lf 8121147479))) (node (node (lf 499739) (lf 112157702848519) (lf 8560081973902582349860) (lf 499739)) (node (lf 138551150198964) (lf 8264979110216524578862) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389402701) (lf 123159530176596) (lf 8389402701) (lf 8389402701)) (node (lf 3195149) (lf 7010438364923710062604) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3178833) (lf 6125012664882062114830) (lf 1597579)) (node (lf 7046832169) (lf 86868935147550) (lf 7674701319752812838968) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 126455917625396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 1144040757646000230) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1140957195) (lf 3539325) (lf 7010555462912068419604) (lf 1140957195)) (node (lf 7583703087) (lf 9371972897029367824414) (lf 140751447769168) (lf 7583703087)) (node (lf 113813078204559) (lf 125351842578486) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992432) (lf 1130507970409906202) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 810731505810817156) (lf 1144009971790233646) (lf 7674701301061115166742) (lf 810731505810817156)) (node (lf 8120639543) (lf 116555749425196) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 954875278705459276) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466033208) (lf 1022431477776384068) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10551960982613777367054) (lf 1135020364721520718) (lf 7305703377987562766374) (lf 10551960982613777367054)) (node (lf 69823216705591) (lf 7896161322331974303790) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932668993566) (lf 1035944470581657684) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3293463) (lf 693631314737446924) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3318163) (lf 7305703364793423233038) (lf 319495)) (node (lf 3020251147) (lf 9371756724247253647390) (lf 8560262128882793775160) (lf 3020251147)) (node (lf 14027399365) (lf 927843783054671926) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 1022425976460066828) (lf 614443) (lf 614443))) (node (node (lf 113810124972175) (lf 10604306462) (lf 846758100114833428) (lf 113810124972175)) (node (lf 3959873587) (lf 95665028186156) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418129) (lf 918836586081779770) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007251) (lf 140752723410980) (lf 2007251) (lf 2007251))) (node (node (lf 963857191877664902) (lf 117656670355510) (lf 7674593216869081333786) (lf 963857191877664902)) (node (lf 105016045559963) (lf 123152819290156) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804116066455) (lf 1035940071998275660) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 127558583386206) (lf 2089087) (lf 2089087))) (node (node (lf 15033680016) (lf 117655261069319) (lf 1153035864956862502) (lf 15033680016)) (node (lf 4094107697) (lf 11677859886) (lf 4094107697) (lf 4094107697)) (node (lf 1876195) (lf 8486529212276024311894) (lf 1876195) (lf 1876195)) (node (lf 3375405) (lf 7674638245168773726220) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598057) (lf 3260777) (lf 7674728318260832927758) (lf 598057)) (node (lf 90673421238059478307602444) (lf 837756399626174494) (lf 1153040264479834172) (lf 90673421238059478307602444)) (node (lf 44535388921869) (lf 1144026463994478646) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 1022424877082640398) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219409) (lf 125351036813319) (lf 140747421237268) (lf 5436219409)) (node (lf 101716973740181) (lf 113254932594732) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229322158224) (lf 9371909862027747311674) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121131061) (lf 140749300326448) (lf 8121131061) (lf 8121131061))) (node (node (lf 1515673) (lf 963872583764852794) (lf 7674701303260138422298) (lf 1515673)) (node (lf 68723570860085) (lf 9297969756748374245422) (lf 68723570860085) (lf 68723570860085)) (node (lf 103972048137830297449857048) (lf 13825343566) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 141304291885280) (lf 6051198665889813790732) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 88255274378863047984037892) (lf 1026943869403299936) (lf 7674692308155511570480) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 1135002771931463726) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 138553498501216) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408183) (lf 7969840193544191967244) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548899) (lf 3227973) (lf 6936642382528994508814) (lf 548899)) (node (lf 1035920284480454790) (lf 139646433361927) (lf 8560262124484747264048) (lf 1035920284480454790)) (node (lf 98531217821732469624815622) (lf 7896134304032744914996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 1035951067114553440) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812062219) (lf 3408249) (lf 8559982885914686996500) (lf 1812062219)) (node (lf 105015105904783) (lf 126454441230366) (lf 1153049061109858372) (lf 105015105904783)) (node (lf 44535523139655) (lf 117655797940278) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523735119) (lf 1130488178931875862) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161191059) (lf 963865983540641799) (lf 7305739397988488773654) (lf 14161191059)) (node (lf 34638307680279) (lf 112157702848556) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311307530389) (lf 113263388508236) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800631) (lf 936852083230507068) (lf 8523800631) (lf 8523800631))) (node (node (lf 1279055281267048460) (lf 963883579015348302) (lf 8560118002699601379364) (lf 1279055281267048460)) (node (lf 1564735) (lf 9297996778346138517550) (lf 1564735) (lf 1564735)) (node (lf 696397) (lf 14228062292) (lf 696397) (lf 696397)) (node (lf 3244303) (lf 7969669056758351577100) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7674539167076483022862) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 783713200205316126) (lf 1153025970560024632) (lf 12416524455)) (node (lf 5973286983) (lf 139650057355316) (lf 5973286983) (lf 5973286983)) (node (lf 128108541542568) (lf 1144052852273938552) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 8560081965106489327636) (lf 81000834017446539126980612)) (node (lf 7583703081) (lf 1134993975838375966) (lf 1153049062452035672) (lf 7583703081)) (node (lf 8781587041621250719886) (lf 126451891093558) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312604388730732592) (lf 1022435873004388378) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237015) (lf 12080685108) (lf 7674728322658879438870) (lf 1237015)) (node (lf 94300641405253634983526424) (lf 14362001452) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 52232775720983) (lf 123158993305676) (lf 52232775720983) (lf 52232775720983)) (node (lf 2072827) (lf 140752723673156) (lf 2072827) (lf 2072827))) (node (node (lf 10671546511) (lf 1026937269984591879) (lf 1153018272770555942) (lf 10671546511)) (node (lf 69823216672815) (lf 954858786567913518) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338129) (lf 1135023662652325972) (lf 6510338129) (lf 6510338129)) (node (lf 3359007) (lf 6789140486433576091660) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1368199) (lf 3391845) (lf 1153018271159943182) (lf 1368199)) (node (lf 12550791339) (lf 954849988058726430) (lf 7969849227131725791292) (lf 12550791339)) (node (lf 15638077641) (lf 1026922976333217846) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 140752723214348) (lf 1941707) (lf 1941707))) (node (node (lf 113811198697611) (lf 1134993976442454046) (lf 7969849205141493235732) (lf 113811198697611)) (node (lf 12550824099) (lf 98959670804524) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298454544) (lf 8265069188806141919290) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 1022420480646676518) (lf 2023603) (lf 2023603))) (node (node (lf 3825410071) (lf 125353251864630) (lf 7674638252865355120666) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 126451354222636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076770979996205891734) (lf 7896161339924160348238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544365527102) (lf 5534662810227242549260) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2617548835) (lf 15033475168) (lf 6936804530807277813808) (lf 2617548835)) (node (lf 175925887434800) (lf 8486511175887282241582) (lf 175925887434800) (lf 175925887434800)) (node (lf 1876069) (lf 9371972927815693402198) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 1153018271025725452) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384583) (lf 3391851) (lf 1153035863346249742) (lf 1384583)) (node (lf 34637904994343) (lf 918821193455861790) (lf 891817186132803646) (lf 34637904994343)) (node (lf 5436448781) (lf 1026933971449659446) (lf 5436448781) (lf 5436448781)) (node (lf 8389501029) (lf 1022435872199081998) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 9060614188) (lf 7010456384819777716246) (lf 14026940559)) (node (lf 103916265447589) (lf 126450682740780) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 12483166266) (lf 14430150867) (lf 14430150867)) (node (lf 7852564565) (lf 1022421581366280248) (lf 7852564565) (lf 7852564565))) (node (node (lf 3959676955) (lf 102263507779642) (lf 891797394923503642) (lf 3959676955)) (node (lf 4094074925) (lf 954858784151748654) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509769) (lf 9298167932724164952142) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162371) (lf 7010429357724455305228) (lf 3162371) (lf 3162371))) (node (node (lf 125906229436579) (lf 125351842578439) (lf 1153024870511509552) (lf 125906229436579)) (node (lf 117111747289283) (lf 927840484519755828) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 15301804132) (lf 1892455) (lf 1892455)) (node (lf 3178809) (lf 7674701295563557027852) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1153002877996924942) (lf 1335429)) (node (lf 2751782949) (lf 139646433427463) (lf 1153049059767681072) (lf 2751782949)) (node (lf 127008023060679) (lf 954862085102796852) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 1135032458745348196) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3539321) (lf 7010501419716539875348) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 139648580960286) (lf 972886377472131142) (lf 8781505959783715651750)) (node (lf 52232238784527) (lf 15301640246) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911055) (lf 1130507970141470742) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 1035923580733145134) (lf 8560117995003019984918) (lf 12013756563)) (node (lf 93696104703966975552176150) (lf 13825065004) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771093) (lf 927853681478058060) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783975) (lf 124807186989116) (lf 17114783975) (lf 17114783975))) (node (node (lf 52228882915351) (lf 1026933973664432206) (lf 7674701308757696561188) (lf 52228882915351)) (node (lf 8523341883) (lf 8265060175009817395246) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701911) (lf 8486511196778003169364) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 6493947545257412608012) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3178841) (lf 1153011674090078222) (lf 565253)) (node (lf 15637749925) (lf 783713204634501150) (lf 7674737348549831868472) (lf 15637749925)) (node (lf 7047028805) (lf 1035926877858742324) (lf 7047028805) (lf 7047028805)) (node (lf 128108407095464) (lf 1022399588180606988) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 112159850864772) (lf 8926396423) (lf 7231952420594004721684) (lf 112159850864772)) (node (lf 11879694480) (lf 95661135872044) (lf 11879694480) (lf 11879694480)) (node (lf 1712209) (lf 139646433361974) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 140752723329050) (lf 974947) (lf 974947))) (node (node (lf 84023517546404981246148614) (lf 98964972961844) (lf 1153035863883120662) (lf 84023517546404981246148614)) (node (lf 101716906541208) (lf 1144031961552699436) (lf 101716906541208) (lf 101716906541208)) (node (lf 103367511432038939215151126) (lf 13691191372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675347516) (lf 140752723689542) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014032031887) (lf 116556286296071) (lf 8560118003799113007142) (lf 105014032031887)) (node (lf 140200551866527) (lf 8265105211006091182126) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101272273) (lf 123159664394326) (lf 15101272273) (lf 15101272273)) (node (lf 3260709) (lf 1153011673955860492) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598023) (lf 3359079) (lf 828740403070435342) (lf 598023)) (node (lf 837765199679471754) (lf 1035914782559354910) (lf 1153029269363392572) (lf 837765199679471754)) (node (lf 13893214411) (lf 1144016568389681206) (lf 13893214411) (lf 13893214411)) (node (lf 1958091) (lf 1130488178395004942) (lf 1958091) (lf 1958091))) (node (node (lf 7600842263877932630150) (lf 8925921324) (lf 7674728321559367811092) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 12080021548) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858316945) (lf 116560715481146) (lf 114912858316945) (lf 114912858316945)) (node (lf 1859795) (lf 1022418282294476848) (lf 1859795) (lf 1859795))) (node (node (lf 5973155865) (lf 9060614198) (lf 6936804518712649908250) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 138546787516460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287348821) (lf 8412679181188222074958) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153061709118619886) (lf 6789041407241773760524) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 11476983971) (lf 1106032) (lf 7674674293757002055728) (lf 11476983971)) (node (lf 13624713411) (lf 1026916380069101614) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 1135024762163953750) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457327) (lf 7305739392490930634764) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384581) (lf 3375473) (lf 1153049057485979662) (lf 1384581)) (node (lf 34637770711055) (lf 927828392710619166) (lf 8560262132181328658494) (lf 34637770711055)) (node (lf 112713566560397) (lf 1135020364117164086) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 140754333843470) (lf 7315497005) (lf 7315497005))) (node (node (lf 1450129) (lf 139646903238700) (lf 738672808569372694) (lf 1450129)) (node (lf 134702591025301) (lf 918836583665713196) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 1008908578629353530) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 972878682836893752) (lf 16980549845) (lf 16980549845))) (node (node (lf 86871821664394) (lf 1135009369605242938) (lf 1153040262198132762) (lf 86871821664394)) (node (lf 8389107757) (lf 1035923578652377134) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905638600) (lf 1135020364117442638) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3547567) (lf 666609716973174796) (lf 3547567) (lf 3547567))) (node (node (lf 8412526037914533249156) (lf 1144039658134208517) (lf 8560145030894435418160) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 1026919677798301748) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563297027211302) (lf 15436021862) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473723) (lf 1153029266142167052) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 1153040261258608652) (lf 155655)) (node (lf 88858040197222780681601030) (lf 126452897808486) (lf 891809489551409200) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 837768494254080052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805324288167) (lf 17046683760) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1384601) (lf 3539313) (lf 1153003977911222292) (lf 1384601)) (node (lf 97318524510351) (lf 9371900839435329765406) (lf 891820484667686980) (lf 97318524510351)) (node (lf 1062963875027697860) (lf 1035944469373550646) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584211047) (lf 1022424877485293588) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 95666571755566) (lf 6789194535126662774806) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 1008908577555300396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369429) (lf 9298185936127558189114) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 140749837393976) (lf 2023543) (lf 2023543))) (node (node (lf 4093861909) (lf 1008918475643289676) (lf 6936768495413189017636) (lf 4093861909)) (node (lf 8389107757) (lf 7600896323561772761134) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627771322520) (lf 8486466160781729382484) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3260681) (lf 6124994649384040972300) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3342663) (lf 7305586271203111387150) (lf 1597575)) (node (lf 3825541157) (lf 837756396002181150) (lf 846777891324133432) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 9371909858729212428340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 1135033558256975974) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624369291) (lf 3416479) (lf 7674593213570546450452) (lf 13624369291)) (node (lf 1450033) (lf 8486529181489698734110) (lf 972891875030270032) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 17046683702) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856716849) (lf 137998776385558) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840614172431630340) (lf 95666438078510) (lf 7969840199041750106134) (lf 83418980840614172431630340)) (node (lf 31339772813353) (lf 1144027563506122796) (lf 31339772813353) (lf 31339772813353)) (node (lf 9002984002601856041108) (lf 8265096220299510841420) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66527500640313) (lf 138001460740158) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 52228882882575) (lf 113258758275150) (lf 6789194543922755797030) (lf 52228882882575)) (node (lf 8523341871) (lf 8486430111093989425198) (lf 8523341871) (lf 8523341871)) (node (lf 69825364418591) (lf 9298185950421209350228) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211543) (lf 7305604284502109274124) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3342681) (lf 6789194530728616263694) (lf 1105927)) (node (lf 1400875) (lf 8264952079822667284510) (lf 8560226100085774745656) (lf 1400875)) (node (lf 14027399367) (lf 1144013269855305780) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 846753702403866636) (lf 909411) (lf 909411))) (node (node (lf 81605370651179753903570950) (lf 954849991347306526) (lf 7010609506107596963860) (lf 81605370651179753903570950)) (node (lf 3959857203) (lf 963865983540641836) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434513) (lf 7822338323837052616762) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023669) (lf 936838890701586468) (lf 2023669) (lf 2023669))) (node (node (lf 711652314142883974) (lf 113258757996598) (lf 140747555454998) (lf 711652314142883974)) (node (lf 94905178124558541550665754) (lf 983084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441649815) (lf 1026932872743518284) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606975676) (lf 124809066037336) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10604445840) (lf 14362402902) (lf 7674701309857208188966) (lf 10604445840)) (node (lf 4228358201) (lf 123156980039726) (lf 4228358201) (lf 4228358201)) (node (lf 843875) (lf 138552827412566) (lf 843875) (lf 843875)) (node (lf 3227943) (lf 6936768482219049484300) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598033) (lf 3178857) (lf 855762000834707470) (lf 598033)) (node (lf 90671650296583557193433100) (lf 102265185058846) (lf 8560226102284798001212) (lf 90671650296583557193433100)) (node (lf 927853687049044106) (lf 1035940071326974006) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1663147) (lf 846754801915494414) (lf 1663147) (lf 1663147))) (node (node (lf 5435957263) (lf 117656804573228) (lf 972858889681436692) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 1144013269854748716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008921229322191048) (lf 963872582355566650) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8389599349) (lf 1022424879364341808) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253525) (lf 139647037456438) (lf 1153022670011826202) (lf 1253525)) (node (lf 8389107771) (lf 810743594062610478) (lf 8389107771) (lf 8389107771)) (node (lf 103971162662587912732344344) (lf 123159127523406) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304359002337) (lf 1152999579327774732) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 29140078338083) (lf 16912539772) (lf 7010609521500759752752) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 9298194936729743179822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 126458870415456) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473717) (lf 1153022669072302092) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 6124985643284297842702) (lf 548875)) (node (lf 127005338427555) (lf 1144040758250029158) (lf 8560226095687728234544) (lf 127005338427555)) (node (lf 56630687948871) (lf 112162266251316) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 8486529217773582450784) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 3539315) (lf 7674539170375017906196) (lf 1138699)) (node (lf 105015240155279) (lf 963857189729648670) (lf 1153035866970128452) (lf 105015240155279)) (node (lf 1062962225558880396) (lf 14362001462) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735143) (lf 124804502634516) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 927837189810274350) (lf 792716004097916950) (lf 10134659219)) (node (lf 34638441930791) (lf 1144016568389681196) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972254741) (lf 1144016568390123578) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 1022424880169648188) (lf 8121147447) (lf 8121147447))) (node (node (lf 172045) (lf 112159112495180) (lf 1153018272636338212) (lf 172045)) (node (lf 138551150198964) (lf 8412553062806469427246) (lf 138551150198964) (lf 138551150198964)) (node (lf 794701) (lf 125358553464916) (lf 794701) (lf 794701)) (node (lf 3244301) (lf 7231799293808627335180) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3211601) (lf 6493947546356924235790) (lf 1335443)) (node (lf 7046897705) (lf 86869472018462) (lf 7969849224932702535736) (lf 7046897705)) (node (lf 1646665) (lf 12080513076) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 138546787582064) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5167489035) (lf 3359103) (lf 7674638249566820237332) (lf 5167489035)) (node (lf 62125695672361) (lf 1035914783230836766) (lf 1153049061915164752) (lf 62125695672361)) (node (lf 131405532684431) (lf 125352379449398) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225344864161882050265136) (lf 1022424877887946778) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 954846693886673028) (lf 1144009971924451374) (lf 7969849206241004863510) (lf 954846693886673028)) (node (lf 3825639465) (lf 116556286296108) (lf 3825639465) (lf 3825639465)) (node (lf 52232775721043) (lf 954875279242330188) (lf 52232775721043) (lf 52232775721043)) (node (lf 1024123) (lf 1022435875822960708) (lf 1024123) (lf 1024123))) (node (node (lf 10671579287) (lf 1144027564110495822) (lf 7674638259462424887334) (lf 10671579287)) (node (lf 69823216705583) (lf 116559910174766) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357932668928030) (lf 9298194957620464107604) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326231) (lf 8559982881516640485388) (lf 3326231) (lf 3326231)))) (node (node (node (lf 581639) (lf 3342687) (lf 7674638246268285353998) (lf 581639)) (node (lf 3959808043) (lf 837756396002263070) (lf 1153040264211398712) (lf 3959808043)) (node (lf 14564270277) (lf 963872580610506806) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 1022435872064864268) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113811198713999) (lf 86868935032839) (lf 8560136008302017871892) (lf 113811198713999)) (node (lf 12550840499) (lf 95665565057068) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298487368) (lf 918836586618650682) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2007219) (lf 1022413883576811558) (lf 2007219) (lf 2007219))) (node (node (lf 963857191810515078) (lf 117656804573238) (lf 6789194537325686030362) (lf 963857191810515078)) (node (lf 103916399648939) (lf 1135030259721961516) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108004270019068102) (lf 1035940072535146572) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14093884496544902529118) (lf 17181728862) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123155906756752) (lf 117656804786262) (lf 1153040263003439142) (lf 123155906756752)) (node (lf 1441185969646010416) (lf 11677925422) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1892579) (lf 1026938370301657174) (lf 1892579) (lf 1892579)) (node (lf 3391789) (lf 7969786150348663422988) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79791760605869320014184452) (lf 3309929) (lf 882783598598979598) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 9297996769550045495326) (lf 140750105591868) (lf 1433647)) (node (lf 5436448837) (lf 954876376337989686) (lf 5436448837) (lf 5436448837)) (node (lf 8389533805) (lf 1022425976594284558) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956877) (lf 126450682658823) (lf 1153049057888632852) (lf 9731956877)) (node (lf 103915996995749) (lf 116553870131244) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008921229187940496) (lf 123157785346106) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389566565) (lf 140754334122032) (lf 8389566565) (lf 8389566565))) (node (node (lf 1777817) (lf 12483338298) (lf 7969849208440028119066) (lf 1777817)) (node (lf 4094124077) (lf 9371756733043346669614) (lf 4094124077) (lf 4094124077)) (node (lf 123709622509781) (lf 13825409102) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304291885280) (lf 6493920523659648335884) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 88255274414891845003001860) (lf 1035951068658057312) (lf 7969840213335401267248) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 1144009971320422446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8707908163813707907236) (lf 139653010145376) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424567) (lf 846753702068322316) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 7010429358823966933006) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 139647037456496) (lf 1153040263674527792) (lf 1035923583082487942)) (node (lf 98531217821735768226848774) (lf 113261777895476) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 1035953266137808996) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3424633) (lf 1153006176934510612) (lf 9597722763)) (node (lf 105015105872015) (lf 10604118046) (lf 936857580453101638) (lf 105015105872015)) (node (lf 44535523139599) (lf 1135024762163740726) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735087) (lf 1022413882503069718) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 963865986829303854) (lf 7674674279463350894614) (lf 10403111059)) (node (lf 34638307581975) (lf 112158239719468) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 8265069198701746569292) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 972880880249536572) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 13825515598) (lf 1153022670682914852) (lf 1302559)) (node (lf 4228341815) (lf 9371783754641110941742) (lf 4228341815) (lf 4228341815)) (node (lf 1024085) (lf 138552693194836) (lf 1024085) (lf 1024085)) (node (lf 3260687) (lf 675616916227932172) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106501) (lf 3359063) (lf 693632414249074702) (lf 106501)) (node (lf 15637749927) (lf 95668115193886) (lf 7674728341350577111096) (lf 15637749927)) (node (lf 7047028807) (lf 9298167918430513791028) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 138001326563388) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79174300680324) (lf 3473791) (lf 1153018271562596372) (lf 79174300680324)) (node (lf 97318457376912) (lf 1144001175227334686) (lf 140753058463838) (lf 97318457376912)) (node (lf 1071971074416656526) (lf 1135033558256894006) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 974965) (lf 124804905287706) (lf 974965) (lf 974965))) (node (node (lf 47832447049751) (lf 1026919680013271092) (lf 882787996645490710) (lf 47832447049751)) (node (lf 101716906541208) (lf 1008923970718318636) (lf 101716906541208) (lf 101716906541208)) (node (lf 48934106488855) (lf 125358016593996) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 1022431477910601798) (lf 2089211) (lf 2089211))) (node (node (lf 12819095703) (lf 116557158940756) (lf 6936804525309719674918) (lf 12819095703)) (node (lf 69823216672799) (lf 9298113871936450363438) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690018385) (lf 1135023662652391508) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178789) (lf 6936714439023520940044) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1630343) (lf 3424613) (lf 7010591488410552565774) (lf 1630343)) (node (lf 11745452171) (lf 10603642910) (lf 855787289602146364) (lf 11745452171)) (node (lf 15638143177) (lf 102262098051126) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 1022398488803180558) (lf 1941675) (lf 1941675))) (node (node (lf 113811198828687) (lf 95666437472300) (lf 855765299369590804) (lf 113811198828687)) (node (lf 12550824083) (lf 837768490630152236) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461164236816) (lf 927843785873408058) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056419) (lf 1022421580158320678) (lf 2056419) (lf 2056419))) (node (node (lf 5972893719) (lf 126452763508790) (lf 7969786158045244817434) (lf 5972893719)) (node (lf 9224227824150620029082) (lf 126451891093548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108004270018969750) (lf 116562057658446) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 115457101795695841518534718) (lf 5682236762817187397644) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11208532131) (lf 15033491552) (lf 7010591507102250238000) (lf 11208532131)) (node (lf 1597507) (lf 1008901981559586862) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1035945569556414550) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359023) (lf 6936804511016068513804) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646727) (lf 3441003) (lf 972855591146553358) (lf 1646727)) (node (lf 26941189316623) (lf 9371864810638310735902) (lf 7969930293024530235454) (lf 26941189316623)) (node (lf 5167947789) (lf 1035941170838618166) (lf 5167947789) (lf 5167947789)) (node (lf 7315693613) (lf 124804099981326) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187981) (lf 8926461996) (lf 7969687076654419230742) (lf 1187981)) (node (lf 103916265447573) (lf 8053506092) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916739) (lf 12483231802) (lf 14295916739) (lf 14295916739)) (node (lf 7852564533) (lf 1022424879901212728) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404224882845061103626) (lf 102262098051079) (lf 936833391197290522) (lf 10404224882845061103626)) (node (lf 499765) (lf 963865983540707374) (lf 499765) (lf 499765)) (node (lf 123709622509721) (lf 1035941172046774350) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195139) (lf 7231790286609372577804) (lf 3195139) (lf 3195139))) (node (node (lf 125906229469349) (lf 125353252028516) (lf 7674701315354766327856) (lf 125906229469349)) (node (lf 125907840311491) (lf 954862082686631988) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 138553766936676) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 7969849200743446724620) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 5682272792713718054926) (lf 1597573)) (node (lf 3288670247) (lf 1144052852743716988) (lf 7010609525898806263864) (lf 3288670247)) (node (lf 118211393151171) (lf 9371900851529957670964) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243913) (lf 1144039658134306916) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403045515) (lf 3187075) (lf 7674584206371291693076) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 8486511167091189219358) (lf 8560262136579375169606) (lf 8781442908838841073806)) (node (lf 52232104501263) (lf 15435874358) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911023) (lf 1022424877619511318) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 95666438012974) (lf 1153022669743390742) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 1008919572671741996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 9298086866831360507980) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783959) (lf 1044938474623098940) (lf 17114783959) (lf 17114783959))) (node (node (lf 34636696870927) (lf 1026933973798649934) (lf 7674728330355460833316) (lf 34636696870927)) (node (lf 4228309039) (lf 918829989012013102) (lf 4228309039) (lf 4228309039)) (node (lf 69825498701903) (lf 1008922872280514644) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227925) (lf 6789095450437302304780) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1155205) (lf 3211609) (lf 6494001589552452780046) (lf 1155205)) (node (lf 12416589993) (lf 9371729702649489375262) (lf 7969885253729721565240) (lf 12416589993)) (node (lf 5973352521) (lf 9298194940028278063156) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 675616918174089228) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 8926461959) (lf 7674674278363839266836) (lf 1171471)) (node (lf 97318457376912) (lf 837765192095219756) (lf 97318457376912) (lf 97318457376912)) (node (lf 53331750412365) (lf 138546787582006) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 1022418281489170468) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279848181766) (lf 98964099989511) (lf 972859989193064470) (lf 84023517546408279848181766)) (node (lf 12416516248) (lf 15033172012) (lf 12416516248) (lf 12416516248)) (node (lf 103367511432038389123694614) (lf 138552156323916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224719037) (lf 1022435876628267088) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014031999119) (lf 1135023663256404052) (lf 1153022670817132582) (lf 105014031999119)) (node (lf 140200551768223) (lf 8486466139891008454702) (lf 140200551768223) (lf 140200551768223)) (node (lf 17248821465) (lf 125358687682646) (lf 17248821465) (lf 17248821465)) (node (lf 3309861) (lf 6494001588452941152268) (lf 3309861) (lf 3309861)))) (node (node (node (lf 139269) (lf 3408231) (lf 8560117990604973473806) (lf 139269)) (node (lf 33538393350181) (lf 86869472100382) (lf 7969885255928744820796) (lf 33538393350181)) (node (lf 13758980291) (lf 927853678659469366) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 1022407284896333838) (lf 1958059) (lf 1958059))) (node (node (lf 7600842271574581174406) (lf 112159112134700) (lf 1153029266679037972) (lf 7600842271574581174406)) (node (lf 33538930286613) (lf 1008905279020367916) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573321) (lf 954865383100809274) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859763) (lf 846773493613166640) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 8926462006) (lf 7010591495007622332442) (lf 10268893333)) (node (lf 1548349) (lf 139646433361964) (lf 1548349) (lf 1548349)) (node (lf 66526426882133) (lf 8486466157483194499150) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445881521099734106302) (lf 6936615359831718608908) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013854883) (lf 1089656) (lf 7969822198936891752496) (lf 12013854883)) (node (lf 14161584323) (lf 1026916380605972526) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132933) (lf 1144031961552912470) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522863) (lf 7674674273965792755724) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646725) (lf 3408241) (lf 6124994653782087483412) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 9371873817837565493278) (lf 1153040264614051902) (lf 91277957943850287122169894)) (node (lf 130306155323589) (lf 1144027563506122806) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 1022401787740766228) (lf 16980484325) (lf 16980484325))) (node (node (lf 1712273) (lf 139646432804871) (lf 6936723451720333836310) (lf 1712273)) (node (lf 103915996881045) (lf 927843783054671916) (lf 103915996881045) (lf 103915996881045)) (node (lf 963886882651390098) (lf 9298167921729048674362) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16980549813) (lf 124806918553656) (lf 16980549813) (lf 16980549813))) (node (node (lf 102265185853586) (lf 1144016568860000314) (lf 140747823890458) (lf 102265185853586)) (node (lf 1024061) (lf 95665028251694) (lf 1024061) (lf 1024061)) (node (lf 8265118743802991411352) (lf 1144027563506401358) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3383707) (lf 8559955859918876213260) (lf 3383707) (lf 3383707))) (node (node (lf 1026919682161262724) (lf 1144039658604183652) (lf 1153025970023153712) (lf 1026919682161262724)) (node (lf 125908377215173) (lf 98963563135028) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726957799) (lf 138553901154406) (lf 135805726957799) (lf 135805726957799)) (node (lf 3506491) (lf 7674737324360576057356) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548871) (lf 3440961) (lf 140746884366348) (lf 548871)) (node (lf 88859811084653856798556166) (lf 126451891093511) (lf 8560181059691454447664) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 9297996781644673400884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608413863) (lf 16912449656) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646745) (lf 3359091) (lf 6493947549655459119124) (lf 1646745)) (node (lf 105015240155303) (lf 117658348077086) (lf 7969930296323065118788) (lf 105015240155303)) (node (lf 936861435992506508) (lf 116556286296118) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523751535) (lf 1022425976996937748) (lf 8523751535) (lf 8523751535))) (node (node (lf 3422724115) (lf 837765197128482862) (lf 6936768487716607623190) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 102262098051116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933445) (lf 9371972912422530613306) (lf 5704933445) (lf 5704933445)) (node (lf 8523817079) (lf 855787289937690684) (lf 8523817079) (lf 8523817079))) (node (node (lf 221205) (lf 1026932874152804428) (lf 7010555471708161441828) (lf 221205)) (node (lf 139100906021045) (lf 7822257252446690033710) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389402709) (lf 963886876006727764) (lf 8389402709) (lf 8389402709)) (node (lf 3293449) (lf 6493929530858903093260) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3440975) (lf 675618015739559950) (lf 1204363)) (node (lf 7046766629) (lf 10603560990) (lf 8560136028093227171896) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 123157382692916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 1144040757645934694) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 6789194534027151147028) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 1026907583976079390) (lf 8560262142076933308496) (lf 3288719405)) (node (lf 131405666967751) (lf 123152819290166) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 1044959918186889238) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283283) (lf 95666572296238) (lf 846759199626461206) (lf 117110136283283)) (node (lf 66524279136309) (lf 14227767340) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098995421161226388) (lf 8412670172889455689804) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872496543863466164312) (lf 1044959920871243838) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 52231030431767) (lf 113258624122958) (lf 6936768496512700645414) (lf 52231030431767)) (node (lf 8523341855) (lf 927837188803641390) (lf 8523341855) (lf 8523341855)) (node (lf 69825364353055) (lf 9371972926716181774420) (lf 69825364353055) (lf 69825364353055)) (node (lf 3227927) (lf 7674539165976971395084) (lf 3227927) (lf 3227927)))) (node (node (node (lf 122887) (lf 3244383) (lf 6936768483318561112078) (lf 122887)) (node (lf 3154485291) (lf 810734801861902366) (lf 1153035866164822072) (lf 3154485291)) (node (lf 14564270279) (lf 9372080995515052818484) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 1022420478901846028) (lf 909355) (lf 909355))) (node (node (lf 81605370723245044590043142) (lf 963857187447488517) (lf 7674692292762348781588) (lf 81605370723245044590043142)) (node (lf 3557187619) (lf 11677319212) (lf 3557187619) (lf 3557187619)) (node (lf 62127843418185) (lf 112162668904506) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056437) (lf 124805576376356) (lf 2056437) (lf 2056437))) (node (node (lf 7895918115861830975622) (lf 116557158711350) (lf 1153049058022850582) (lf 7895918115861830975622)) (node (lf 94905178124558541550600218) (lf 16912449580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804250415255) (lf 1026932873280389196) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606910140) (lf 1044959922616074328) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 123155906756752) (lf 1026938371710943318) (lf 1153025969352065062) (lf 123155906756752)) (node (lf 4228358193) (lf 125356003328046) (lf 4228358193) (lf 4228358193)) (node (lf 811075) (lf 139652339056726) (lf 811075) (lf 811075)) (node (lf 3260711) (lf 7010555458514021908492) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335897) (lf 3211625) (lf 1153025967741452302) (lf 335897)) (node (lf 90673421238059478307651620) (lf 8264979101420431556638) (lf 1153035866433257532) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 112157702848566) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 1022421578547707918) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473613) (lf 1089580) (lf 8560262109091584475156) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 102258474139692) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 941365585509941392) (lf 963872582892437562) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121131109) (lf 124806381682736) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393365) (lf 927843786880041018) (lf 7010609509406131847194) (lf 12416393365)) (node (lf 33539064504365) (lf 98967723868206) (lf 33539064504365) (lf 33539064504365)) (node (lf 103972048106303450790821912) (lf 125358150811726) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141304291885280) (lf 5534689831825006821388) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 55528894341157) (lf 17046741118) (lf 7231970450385677025328) (lf 55528894341157)) (node (lf 1613893) (lf 1135002771931398190) (lf 1613893) (lf 1613893)) (node (lf 134705543946405) (lf 15033303136) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522869) (lf 7010609501709550452748) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 6493920524759159963662) (lf 286739)) (node (lf 783718705347707014) (lf 138547391594608) (lf 1153035865627951152) (lf 783718705347707014)) (node (lf 98530627489893313900199942) (lf 918833287546896436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 1026943867859796064) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 3252619) (lf 7969687075554907602964) (lf 1006739467)) (node (lf 131403519221903) (lf 9371909846634584522782) (lf 8560262135479863541828) (lf 131403519221903)) (node (lf 1062963875027648652) (lf 1008923970718318646) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449927759) (lf 1044959918052671508) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 954858787440328750) (lf 1153018271696814102) (lf 10403094675)) (node (lf 34638441930775) (lf 13690830892) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704818709) (lf 1135009369001230394) (lf 5704818709) (lf 5704818709)) (node (lf 8523800679) (lf 891816086956720188) (lf 8523800679) (lf 8523800679))) (node (node (lf 499733) (lf 1135019265209892940) (lf 6936804524210208047140) (lf 499733)) (node (lf 16912982202) (lf 837765195719196718) (lf 16912982202) (lf 16912982202)) (node (lf 1024097) (lf 126458065109076) (lf 1024097) (lf 1024097)) (node (lf 3162383) (lf 7305586270103599759372) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3244369) (lf 6789095451536813932558) (lf 1597587)) (node (lf 11342766245) (lf 1134993975837818910) (lf 855785090578890808) (lf 11342766245)) (node (lf 4899528773) (lf 12080578612) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659625) (lf 139646433427568) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5167521805) (lf 3383707) (lf 7969786154746709934100) (lf 5167521805)) (node (lf 3288702993) (lf 1035914783767707678) (lf 1044953867785846872) (lf 3288702993)) (node (lf 1071971074416656582) (lf 1144039658134208566) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577312605488510795824) (lf 1022425977399590938) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 954862087049461892) (lf 98964972421172) (lf 855766398881218582) (lf 954862087049461892)) (node (lf 3825639449) (lf 1135023662652096556) (lf 3825639449) (lf 3825639449)) (node (lf 48934106587159) (lf 117661435084876) (lf 48934106587159) (lf 48934106587159)) (node (lf 1040507) (lf 124807723860036) (lf 1040507) (lf 1040507))) (node (node (lf 10671579279) (lf 14228168788) (lf 792724800190939174) (lf 10671579279)) (node (lf 69823216705567) (lf 8265096203806836424750) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 9371981933915436531796) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 1153006176397639692) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1171591) (lf 3514795) (lf 792711606051405838) (lf 1171591)) (node (lf 3959775267) (lf 918821190502891550) (lf 140749837156408) (lf 3959775267)) (node (lf 15638012101) (lf 12482723894) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 124803965763596) (lf 1958125) (lf 1958125))) (node (node (lf 96217938911371) (lf 86870479208478) (lf 1153024868632461332) (lf 96217938911371)) (node (lf 12148170915) (lf 1135002771930857516) (lf 12148170915) (lf 12148170915)) (node (lf 101553310987325458780586000) (lf 9371864826031473524794) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 1022418281623388198) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 1089590) (lf 6936768489915630878746) (lf 1253401)) (node (lf 103916399648923) (lf 1144037459110920236) (lf 103916399648923) (lf 103916399648923)) (node (lf 972895731106496662) (lf 1135019264605814860) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093884496544902529086) (lf 140753059471464) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15033630864) (lf 1144031962157006934) (lf 140748629196838) (lf 15033630864)) (node (lf 175926021685304) (lf 138550143057966) (lf 175926021685304) (lf 175926021685304)) (node (lf 1859779) (lf 1026938370838528086) (lf 1859779) (lf 1859779)) (node (lf 3440941) (lf 792710506539778060) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1187975) (lf 3342697) (lf 1153029266276384782) (lf 1187975)) (node (lf 26941189349415) (lf 9371783745845017919518) (lf 1153049060572987452) (lf 26941189349415)) (node (lf 44535388872717) (lf 963883575726948406) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 936826794463068174) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187983) (lf 8926396460) (lf 6493947550754970746902) (lf 1187983)) (node (lf 103915996995733) (lf 117653515976748) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728595) (lf 125356808634426) (lf 1728595) (lf 1728595)) (node (lf 8389566549) (lf 846777891659677752) (lf 8389566549) (lf 8389566549))) (node (node (lf 14564139161) (lf 12483354682) (lf 855768597904474138) (lf 14564139161)) (node (lf 68723570860077) (lf 918829986595913774) (lf 68723570860077) (lf 68723570860077)) (node (lf 119311441764553) (lf 138552290541646) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249059040) (lf 6789068428839538032652) (lf 17249059040) (lf 17249059040))) (node (node (lf 99517145063587) (lf 125351842578437) (lf 846773493277622320) (lf 99517145063587)) (node (lf 97926681079912863791333380) (lf 9372080992216517935150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003056068993060733092) (lf 126459138850916) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473719) (lf 8560136003903971360780) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 7674512145478718750734) (lf 1138821)) (node (lf 1035923583015338118) (lf 138547391594616) (lf 1044931877553291312) (lf 1035923583015338118)) (node (lf 118211393167559) (lf 927840487338524724) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243941) (lf 9298194966416557129828) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403029131) (lf 3449251) (lf 6493992585651732906004) (lf 10403029131)) (node (lf 131403384938639) (lf 10604183582) (lf 8560226107782356140102) (lf 131403384938639)) (node (lf 52232238784583) (lf 1144031961552699446) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449731119) (lf 846759199962005526) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 11678031918) (lf 7969822184643240591382) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 1135019264605519916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771141) (lf 8412643151291691417676) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798647) (lf 1022435875286089788) (lf 7986798647) (lf 7986798647))) (node (node (lf 17044242358287) (lf 13825531982) (lf 7674692301558441803812) (lf 17044242358287)) (node (lf 4228341807) (lf 7600977388355065577518) (lf 4228341807) (lf 4228341807)) (node (lf 1024077) (lf 139652204838996) (lf 1024077) (lf 1024077)) (node (lf 3326223) (lf 8559964867118130970636) (lf 3326223) (lf 3326223)))) (node (node (node (lf 172037) (lf 3424599) (lf 1153006176531857422) (lf 172037)) (node (lf 11879653541) (lf 8264925058224903012382) (lf 7969876246530466807864) (lf 11879653541)) (node (lf 5436416069) (lf 1026919678603984948) (lf 5436416069) (lf 5436416069)) (node (lf 1049465172316979368) (lf 1022395190134030348) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918813498284261508) (lf 3539327) (lf 6936804515414115024916) (lf 918813498284261508)) (node (lf 11879694504) (lf 1134993975838441502) (lf 11879694504) (lf 11879694504)) (node (lf 1071971074416623758) (lf 1144040757645852726) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 958563) (lf 137999044821018) (lf 958563) (lf 958563))) (node (node (lf 84022336846697872777953286) (lf 1026919677798285319) (lf 891795195900248086) (lf 84022336846697872777953286)) (node (lf 12416614568) (lf 117655261069356) (lf 12416614568) (lf 12416614568)) (node (lf 52232641470487) (lf 126457528238156) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056379) (lf 1022435875957178438) (lf 2056379) (lf 2056379))) (node (node (lf 12819095695) (lf 116557293158484) (lf 7010591501604692099110) (lf 12819095695)) (node (lf 105015911243935) (lf 9371900848231422787630) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510288977) (lf 1144030862041350228) (lf 6510288977) (lf 6510288977)) (node (lf 3195173) (lf 7231862344203410636812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204807) (lf 3457381) (lf 7305739393590442262542) (lf 204807)) (node (lf 12550758563) (lf 1008893184392478750) (lf 1153025970828460092) (lf 12550758563)) (node (lf 1663051) (lf 102262634922038) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 1022399588314824718) (lf 1958115) (lf 1958115))) (node (node (lf 6420178585566483398790) (lf 95666571690028) (lf 8560145015501272629268) (lf 6420178585566483398790)) (node (lf 837768498751226002) (lf 918833285130780716) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912858317001) (lf 9298086856935755857978) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056403) (lf 1022424878693253158) (lf 2056403) (lf 2056403))) (node (node (lf 3825410069) (lf 8926396470) (lf 792718203121172506) (lf 3825410069)) (node (lf 9224227824150619963546) (lf 1135033558256893996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1108003719927611542) (lf 954876378217087054) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358953151) (lf 6124958620587021942796) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11476967587) (lf 15301910628) (lf 7231952435987167510576) (lf 11476967587)) (node (lf 4765294659) (lf 9371954891426951331886) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 1035945570093285462) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408175) (lf 7010591487311040937996) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1187973) (lf 3457387) (lf 1153040261392826382) (lf 1187973)) (node (lf 34637904994319) (lf 7896134291938117009438) (lf 936853182406590526) (lf 34637904994319)) (node (lf 114912724082885) (lf 113257214492726) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501005) (lf 1044959917650018318) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456909) (lf 8053424135) (lf 693636812295585814) (lf 11879456909)) (node (lf 101716973625493) (lf 138546787041324) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 138550948364346) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 1022425979412856888) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008776339) (lf 102263507845178) (lf 1153035864151556122) (lf 102815008776339)) (node (lf 8389107765) (lf 11677384750) (lf 8389107765) (lf 8389107765)) (node (lf 123709622493385) (lf 9298194954321929224270) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293443) (lf 7674512144379207122956) (lf 3293443) (lf 3293443))) (node (node (lf 810740302977712260) (lf 125352379449351) (lf 7969849220534656024624) (lf 810740302977712260)) (node (lf 125908377182403) (lf 12080037940) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 139653278580836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391803) (lf 855760901323079692) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 6493929531958414721038) (lf 1138823)) (node (lf 3825541159) (lf 783713199668428830) (lf 7231970454783723536440) (lf 3825541159)) (node (lf 127008023044291) (lf 117659824472116) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243881) (lf 1135032458745413732) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476787339) (lf 3219847) (lf 6494001592850987663380) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 1008893185466564638) (lf 1153040265150922822) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 917558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718415) (lf 1022425977131155478) (lf 17114718415) (lf 17114718415))) (node (node (lf 7748434236364146507923) (lf 95665028186119) (lf 7010609507207108591638) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 1035941170838618156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098997070630109380) (lf 9371873843126332932172) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577781975) (lf 140750105632828) (lf 16577781975) (lf 16577781975))) (node (node (lf 52228882915343) (lf 1035941173053407310) (lf 1153035864822644772) (lf 52228882915343)) (node (lf 4228309023) (lf 7896134300734210031662) (lf 4228309023) (lf 4228309023)) (node (lf 69825498701855) (lf 8486529211176512684116) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277077) (lf 6936669403027247153164) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1220741) (lf 3227993) (lf 7010510423617259749390) (lf 1220741)) (node (lf 15637815465) (lf 810734797969588254) (lf 891813887597920312) (lf 15637815465)) (node (lf 7047094345) (lf 1135006070466281524) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 1022401787203895308) (lf 893027) (lf 893027))) (node (node (lf 25840603766799) (lf 810734797835190277) (lf 7969822183543728963604) (lf 25840603766799)) (node (lf 11879645328) (lf 918829986595848236) (lf 11879645328) (lf 11879645328)) (node (lf 62127843434573) (lf 139646433427510) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 846766896543399972) (lf 811059) (lf 811059))) (node (node (lf 118207768879251) (lf 1135006071070359604) (lf 8560262110191096102934) (lf 118207768879251)) (node (lf 101716906541208) (lf 15301640236) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441748167) (lf 139651667968076) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224653501) (lf 124808529166416) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 855771350710796430) (lf 1135023662652096519) (lf 7010609516003201613862) (lf 855771350710796430)) (node (lf 139650796044462) (lf 963865985285799982) (lf 139650796044462) (lf 139650796044462)) (node (lf 17248821457) (lf 126458199326806) (lf 17248821457) (lf 17248821457)) (node (lf 3326245) (lf 7010510422517748121612) (lf 3326245) (lf 3326245)))) (node (node (node (lf 204805) (lf 3424615) (lf 1153022669206519822) (lf 204805)) (node (lf 26941055082509) (lf 1134993975837900830) (lf 891816086621175868) (lf 26941055082509)) (node (lf 13758980235) (lf 954875276826345526) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 1022408384407977998) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 112155286667271) (lf 1153030366190682132) (lf 1187857)) (node (lf 31339638464533) (lf 98963563118636) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085573265) (lf 954865383637680186) (lf 123709085573265) (lf 123709085573265)) (node (lf 1728691) (lf 1022420481317765168) (lf 1728691) (lf 1728691))) (node (node (lf 1253527) (lf 8053506055) (lf 7674674281662374150170) (lf 1253527)) (node (lf 4094124085) (lf 138546787581996) (lf 4094124085) (lf 4094124085)) (node (lf 53332287348809) (lf 963883577471844430) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153061709118619838) (lf 7010402336126691033100) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12013887651) (lf 983047) (lf 828759094768107568) (lf 12013887651)) (node (lf 13624729795) (lf 9371972905825460846638) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132901) (lf 1135024762164019286) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375413) (lf 7969822179145682452492) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253521) (lf 3441009) (lf 6789077440436839301140) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 116558836432926) (lf 140750239809598) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 963886874261880886) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 828743701940862996) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 139647037456428) (lf 7674593214670058078230) (lf 14027202705)) (node (lf 134702322458773) (lf 954865381221548076) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 9371954898024021098554) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 1044959920468590648) (lf 16443547861) (lf 16443547861))) (node (node (lf 102265185853578) (lf 927853682350473292) (lf 1153049058291286042) (lf 102265185853578)) (node (lf 4094074925) (lf 95665565122606) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905638552) (lf 1135020364117508174) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178761) (lf 1153002877862707212) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682362613892) (lf 1144039658738401380) (lf 7674728336952530599984) (lf 1026919682362613892)) (node (lf 125908377247941) (lf 1135006070465806388) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777095) (lf 139653412798566) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522875) (lf 936825694615896076) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p35026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x153aa0cd06704ea471a9f1c02b08c64f8aa0bc46301a2029aa0ac16d039d503ea078d3ca827116c25a5273a0ca49dc24c9272a823007c010817aa81f164c6ca4851a5762142456c5c50d221c5c10185f88feb1cb4456477d8efa1fd29d1c6ed0ce61cee396873a8fcb1f943e8c8830fa11f569d187d4a81b4af41e751b7840646daa05c24d27614ca610193fca597093496548ad8e764ca44564829910620a2a04c8ab10160f329b8c72d26e21cea29fc53f0dc14ffe0f393fea80f0b5c3705405a76e4ff2a01c2e310af215c44187e4a80309241b093b0a7ff1bd42e18675054e091c1b985d904ce215444b87cea7fb0b0c1918316a7f71f6c3fd485f89d2200a413c85f112e209a9fcc88310ad4fde34685f68f07223c3c1806ca79b134c9e6806ca7eb215444b88a6a7e7058404553f190761e8e44e87a2a7df05ac9ea4889914a2224361479b913e1e6a9f6c10302714fae6b285a11b754fa66e385991ae14f9e2cd859d1ab14be639a92f8a7cb058c0a253e3884e12e29f0c31927bf22cc3f6c8970fd94f761ba837915c5222e44b888b0d851f8645287e0907f223c41f478f913a1e3a9edcdc50b4235ba9ecc8610ff51e2e44f878aa7af05b49eac0fb01154f4e07e808a93d727a44f5808aa7a315ac3c2c06d0f0a21029e6d3cd0f054f3e41f93cd911e20ba9e5c04f05451ee644787b893ff27f44ff808aa79303cc04553c7a57a0f320bfc16f011505f60bf802702f914a60a9815b0a75148629086cb0a514f161f083d90a3d4f0e07e81cd2783021c27553bf85aa0b4c9b2536b8e6a1a849b5475d8e6a1c6c34c875ca77b1cc41d5937aa7531c649d4532f8e664cba41bc897106d4eee94885d523414ee607f808a8fff20343ff53b78fde21864418860a6671cc41d59332a76b0a9c13f48ad915a1fd43a7c72f0e9e1af41a153b389d222829d8c731072a4cca9d7c0ff09da022415f53358b8a4cd29d6c70f0d1a1d329d5c0f101b14ea609a831ea74f10342fb53a58c2e1aaa9d1c8af10054e861bd939f854e0f429cec45b09094e6e227808aa5bb1cdc3a287470d9a4b729ccc78500d94e5e11d8638a70715b49c153958e6e0ee43b053938c0e18da3bec77d0f954e46343874c90ef21dc326538f8e3a1d6a0d5c135018206aa451c72d0e221d423bcc77911454e3625f86aea717094c33353898e6e094c1dc86a10ec61b4c1ad538781aa12d29c2c3ff09094e0e2798550a7031b3436f8522a6ff1cdc12983b90d420d4c36987628ea71cbc3a947498e6e1d229bec8a3114a20129bdc7130ea14de608a814c8aff1bec291457b8af6021c2bf537789ea13dc01942bb8e6e0eec3b142b78576020415b4555817a12d22a7c5550da2153a9bac6950e5e1c4c1d9874ea6e7118c2308032a6e31f749b7c72f0e1e1a343a745fb8b8a17ea9b6c5cd0d36108438f8612a6d70ee43ae5369846a08bc2f548718efa21c432648738c9a09f443988a50fad4d9e2bc808aa6cb117c22e8032a6c700bc0bd53618dc20f8e05283e3023a00ca143c28705794d7e15886aaa6bb1bec2b68522a6b7185c2fc5359a67622ca9abc5cf0ba200ca9aac7110b421d329a9c6810e8d4d4625d84b4a69f228c452887ca69b4aec43d534b8ce24cdc35587d5115e21ea9a4c687268f1cbc3a753458cfe199a9a1c5cb0df219f42f5534181aa094c1db829ea67f094c14f47dda65222b23bdc77b0fb94cf61e583168fb31f6499dc89710bd4ce6126827ca66f091c154827c86730ce43265335881a17ea999c2cb06854cb632b864f26591d36397874ca66312ec354532f8df61d02996c6f90bd54cae12682ab04f94ca645788a08fb7220c3ed53278fb6220c45a478590f21e12992c3d908490c2e020822f03aa07ea180c3010d9a0c2a991c0fb039d4c8608981110dc14c7e1668352a63b1b4c36f854ca63700fc0b3808aa633181c2249300a62f17343048666a62b07540fc5313860a0c04380823b0c6d4c4602a83df08b6108a987c5cb0b9e100a986c443088a1212985c69b2613116c333530180a64c02983c0530466022a982c10f02554c0e087816702554c061098031084d4bfe0b581c4a5fb0154224808aa5f704740bd52f98e6e0f0297bc5cd0e6a1c6c37052f5821e0bdc09552f388a618e205ac03d01691ede44f87b6a5df014c97752f1845e014c0ea8212a5df084c00d808aa5db03d407e8fdc9037227440d44e189c2022a975c7330cfa1be43a152e988a6022a973c8a10efa1fd444383430c921b0a31fc63f0c861b0c1a1888b112e1fe2972c10d025d4b5e39783af25ae4b343aa457d80fe15f2971c6a3097113a645787f489cb139404184e8a5c3107401941cb854e072a2edc5c30dea19d42ed52df86460f3a96ec65506a54b6e16683088bd3172c2f4474986aa0d5c36686550e914b663d3888f0f254b5e39783af02e60db41248346a133048c84c52d5916e4b4e1e8880b8ef6202a968c3f500654b3e2e583ff0be10e06378867907021cea966c8b10fef22943fb52cb858a0d0a964c7330e91176e0f385daa58f113c31c52c58f1e22744154339914a21ca19bc339010a0cda961c5610e164b0637583310e554afe1538695074a0f343a792bd90064aee45788aca5731bec3a441cb86f20f420e4c1c900fe072a95bc3df085518ce03f8085057d18c631880890c65) (ReplayFast.packedGroup 6 0x1a841dc8762a9e30b34a16931ea5bf0ddc96f54ef846e0af2a76c32b0e5553ae1a786e0a9971d7c3b086d32995526622d869b293153a634a8be08a7704d42ae853aa9cf19e41c28266a9cb05740a254e3840609f29dbc717040622b49db8316a9c30b341aa54df84b20d5aa6ec6150c1d536e42a872aa9b31e0c3c9434585960d12a6bc163029530fea6a8c3f06d2342aa6ac38306e23012a69c7e70d8553461198214a99f020404281c6a99b18542f554cb8cba0d4aa64c6ff0886100aa63c5230a42531637f8402a9870a9c1e654c189e6148aa5fc703060952f60b5833ca9770fcc28f54b980fe13b2a5bc2cd060952d61a5817ca9671c743b154b182be0512a57c67f080952b61c392c8a9570d841248346a9531a8c33354a790aa1fe2a52c34b0781528e16686e0a943094c1e1549f84ae527612c9376a937026405a54918e0e5242a4cc421095d525e1ee8400a92b1c6c34c875aa92719e41bd873aa9230e9c3a8548fa7f2175aa46c02905ad522e3ee873aa9131a74306548783b207daa42c3d90845520e39d93b30689520634c871b0c26183411a863aa8ff13cc28f547d8806147aa3dc235041d51e628690eaa8ef0fb440c806ca8eb223c393947390b62242a38c67f07f617a2a37c253054551b61908302a89319f4a24546b813a035aa34c7791125519e11c833ca8cb4b2c0178424a8c7090431a54618dce1864394545f848218e2a2ec7810f920812a2dc29f05420944109545984a60d4aa2bc5cb07fe1494a2ad3210255514e45292b4a8a30ffc28f544f8eea1e42a26c7a30eed512e37f85e8a8931be42f4544787fe13cc2b686ff0a3d511626c944388b64e1633f9384a883027406c543f89b2116c257543d8d424e3aa1cc6a10ec14fde33f86ff07fe17a29f7c67d265d4fb63408742a7c71a7c9c753a78ac24ac29bdc6810e814d2e07e81c6a66f1a0424552fb8df219f43a052f5847e18d2965c54f0a9a13ec0a252bf847e18e2457c69f0eb512c632d84b0914b493c39292b0913f0f6421341ab873e06aa44ec04f2871225e00f93e28c830aa49a5463f8c8218fa44ac72f257d223e38a93a6911b1cc4965488780924fb2441c5c527ed220611e93ee90f31a2c99b48778e5e4dea098c03d026121d60b392f490d7025c97d486981ee0afa1a3c731068d175e2e185d68bef17142fb41eb807207aa0f6c03903d907a601c81e887df00ec1f743ed80760fb21f8c03b07e102ce01a80b28277012409d4139809204e209ec049027904de0248136824b00dc09240c3808e030a062c0470189031e02380c6840f012c103420980960822102c04b04091046026841088270134209440f809a103a20ac04d08291d4639787508bf317142fc47cd914a1f32429c8a510a51e1e457878690b722bc42d4835915e20d23f4c8af0fd11ece45787b2902b21e440a47c790f21f1a3ddc8790f75213e43c886a8f2b21e43ca483190f220c2410c8791041207e44788689027223c40947c5911e1f123d3c88f0f4d1e76447879c901b223c40f47f1901a1fc23f3c80d0fcd1f4e40687d28f63213c3d8486f910621da436c8831101215644b88948fc7225c3f1484d912e2152400c80110992066400881890972004437484590022112419c8011065209640088249023212c43647c990961f223dec84b0f791dd644f87748f83227c40847af913e1eba3b9c89d0ee51e2644e87c08d8722343614787910e1b0a326c8750c9901b63c4806c8f031e1c036477f8f0201b23bbc77f00d900563bb80148eeb1dd400a535b8d0a17149ad43438e620d0a1a2c73106891d5639787548bb3170c2ec542580aa5092a11c04f28454f9602893e4a757013c9d553958d424e529c7c735271d50ee07b80b4a5731ccc95c53698b964da2992c05526494d063519340a6f301449bc53538e664d4a9aac69326a94c7e39b931ea62b08bc98a5303807e4c0a98cc23526314c1601f9304a83b025c05a420f80a6083a108c0530421084e0298212842f014c10b442780aa109a215c0550855109602a842488470154211442980aa10a295bc055256d1d7e39a875e8ec31cd43b0475b8e6a1d6a3b1c7350ec50856029821483f301040fc435b8e6e0d6a3a2c7330e8902e601e80b883c317440f043e58b9e0f92097c03f025d04b601f812c825700fc09540db809e036a309c5cd0c254b9601f92e4828f01440a3414980a205220a6c0510299052e028814a81bb013c06e40d7809e035a06cc04f01b102de01e80b6817700f405d414580a20512987c03f026117ae2e585ea8bdf172c2f746118b9a1842307c5cd0c1d18362e6860c83ef01040fb41ff808207fa0fdc04103f507f602081fc8807010c201440180861002203c043080d1016021840486a71cdc1a943558e6e0d521abc73706ad0d6639b835887031cb41c045ed8b9617b22f8c5cb0be11d1e39987468e871ccc3a147418e661d027ddc72d28390986021930e84bb098412e8fba8ee71dcc00a543981ae027ca1bc0a10ccd50d630d832b24a150ce90d92150e4a478aa18d43105560ac4567543197ce0a9c5ad43e1884e173c1f086e0a85f1b8408f9428a85b198412c82570dc250ae27c84fb006550a6330865f014e4d5aa13c02f004e1192a12c3df0849508e05080d8a843013c029829ca83f19d40f38266a83b1cbc705541b80aa)) (q (ReplayFast.packedGroup 6 0x1a242e2861b28e9596e42d88a0acb3108438f854cacaf1de439d56558c461c9a985c5cd261551e694894792561594e3ff88b7268d4b3e37f92ceaca30e849a3564fac221c9ab26c72728e617dab25c7e1112559269a38647068514163f1885511160b94282872aac8f4d7cb22c7292c87215443f56418562099ab1fc71f0c194d7e338935eac7b54f49a3563b85c60b0ca695639847607fab1bc2c30f0d58d6343839b2ad958ce1958395280258c642f83ccac5f0ac41e6562d84920d0ab15c61527ed58a63b2932ea69b1a1c3838623269a4d1aa4ec6df2bda52741ac562789b24e72a36c8b511664fe442a85d90e52078ca3656258da60c0ab11d60b1169588617e8520ac3f0e9cb0ed2d5268d586e336837d0e761b945e65619859a4b6c18181670259214e429887caacf559c45956178c461764b088728ac2b13cc2c156138c46175ab08c8531125523ea478898ac1f4aec9a3560d8fa62212b05c86d0d550dae378836b0e7558261ff8526a9e31cdca78534da69a1aa2b03c1b527c9581627284ed01e612e2b01c5bb038d04fe0168027027e552ab00d3212bd554a62138423262254a2affc1492bfb046408b86e0abf7025407680b4abf3103cafbc8250f2d57d634e829aabe703bc0d781c4abe31434af7c1030249123e327865b0911121e2478653090d57b6169825706b157ae0b2812cabd317d410355e782c208cc19d55e5880a100433f9308abc700d40748776abc3177423e8402abbf180c2a18426abbb1954332848aa73705ac077939aabb71c042f844b7904a1eb2258c4b1096d57660268049226d575e34c876298b70e941cb839d18b55656aca87b4abab03e427555d3811202142c15513810a544aae8c137001e0812ae7c23d0c660cf2ae6c16b039d572e0db84b4a8271a7ca0953c38d8a1b442914927a78616bc49395c582da57248e6c083039d249e49385af039250cc15b91cd2b830aac1588ac6a8671a841de8760a53f193c32d848aa39b486490a91418b6a483a493d3c3292a16bcae2869f115e1d8436286d1124e0ef40e4492781fa50cc15589272282114c31c80852869450607e85af253e5724a1a808502d6057c10a924d228247341888b76a86b16bc0e7529f81fa021c044844508a2073419e929f256206d4a1a85392281249e07e85af124e5704276492781fa16bc26b845b124e18e43188085047619fc0e685f1036e227c25c492789ae03f42d795ad0ab203f4a5e94350ac2156c49389251766022c0b28522a86b2dd45de9435178150ce07e85af2b965724ad781c9039e486490a81b5010a05ac88782150c72478ca19853323660c4464955cb810e0224229844508a20cf410a82bd2436482490a9433236648642fa85311bad57260b68582ab8f185c6eb55c581fa16bcae1c4eb2b83021c0e755bf977216645d053c3a7860ac415595bda87a2b1aaddc4e92b73200c1e755b78d4e4ad2ad5c4550c7156960b7833ca7871c743af943d27c616bcad595a527864854adac4512b6703f427555aba87a56ac2d795aeab6304549f255af81f60af4ad6c085039d56ae90c95a98b66483aad3c0f528294f0e2d78559278603f40da84eb088a153aad2c0ff09d6568e04482bca5bf4b7c9be95a18cda1bc41bb873aab3f0f4c355886d1011567637e92c888f311e424086668277056408185350275566e28885170dc1566625480daab2f020431c55958f12081aac9c5e50809046e08d86e083b307640fd5591847600b499082ff2b1f178c0fd558d845e083aac5c5e50c7556262548428ab0f146409655858a8a0522ac1c0810c6d5606087812caaff181c31c557d8f2a2122abdc097016d55e6051817aaaef0c440e98208aaeb01fc2c155738bc2145c2025571812a03b406c474fa57613a43a7556f900a200c3fb92bb0e9d55b639886bb10de1fec45a874e8d771aec35f956ba68e4b369668342a5c350acaa5854d02864b82ab4c23903f10b8e161832305c54e6e021939a95c70d84571556790aa1ca2ab2c6f30dea1b9c60d55638e064ddc29255618c7a4d1aaafc78711214fd69fa85d6aabb059c17a833eaab7024c06244d18f4e04da266c4cd00ca1342aacc43d1e81555e0b38308aaab021c044833caa8b0204aa25553810201fc19f555189e2365aaa7c7090dca1ca444c889310c21de42fb863d0e7555360b0833c983b307462286f71b6d307637486eb1839552ea15855091071c3c9b793591105552636986df0aa1551e08f8032aa8b01fc19e5543849a09faaa0c0870679227e221889eaa7f1c3c9b794612a7b215445941e983a607a2a9dc5e928e2227aa9cc0f1056954de1bd836506ee2b52a9ac4f1111154ce1ba83cea9430b341ac94a106a90b1e0b4930e83cb0b1c0f282e6aa630b541ac552f81ea02eaa96c15f029554ae07780dcaa531a6c3335527812e05eaa92c09d02f5548e07680ba8e871bf41c382cd0e86548632a8358aa3f1bdc191951d8586546e09182e4aa33089c9cc551786c60de45835515826a3392a89c07f05795446129835aaa1f1a545ea47518e0e1d426c3d50f1b0e158c6ec550f8ac2156c6d8550d822a051aa85c3232a130b0c18c55078cba0d6aa82c7030dc1540e03f812caa031a6c38f84210c1953fe22a863aa9fb079c37a85d8a9f70b0c44554f986d62232a7bc6fd0e8553d60f382e2a9e7) (q (ReplayFast.packedGroup 6 0x5a9e36492c8aaaf0cdcaab833cad4b00ec01c8ec0ad4710fc21d8f2aad4354f49b7569f806e00ec742569d803e01bc05b497985ee25e2b4cc23d06794f569ea812cad2b025406d4dd78f5204e26eac0872d29372e2e585cd1b96375c3118dd4a69b19ac9a6569581120cfa6a9c4970a62354ab49c5bf0e815a460af9689836a0712af3c6570cbe12ec2578ea31d3e125c6d5c5311ab1368e0b2930e9a53368c30b8daa9a4f34b469486191a4d566e0aa85332b0b04e49f88564a80b043c09753df81c24e6218fc15d063d2fe61958bf892f3172c2e889789c1f383c9ef8e0c9c1f186430d8e0ea7bf188c70953d5804e02da9c9c8150f514c06013812aa0ef1b3c36d8550a0df032c25a503b8b96173431842618b96173c202968504c1406e38b839d115a080ca024e7b8896100a50dcc2f0646328249ec03f1279281e2c48c8693ef059c98749bf889603e423f84ec93773af42ea8ef492f308e40fd495f9e723d1429a8ea2927b043c49bc09726ad18d62e585cd010e021431a49318102073a45cc6f92591213e1ca94010f0b217c1e845e18d0e1c1c9a3456788924e4a02cc04900b240a217fc7850ac90be63278655053d016e410884080b339e473d804b2086013483885e10c160be4afe80590bce41da02cc8b90ba60bfc02590432bce417c73c8e7b009a41c42f0860b05f257f4303907b0be6016c02c87250c56213c420856702be052245cc2ff0096410caf3905f1cf239ec02690710bc2182c17c95fd0c0e41ec185903b117241dc392893d2d120b7c095901a917b077416b48b98096410c73c8e7b009a41c42f0860b05f257f42f342f9809a41c402590430bc2181c83d860b05fe0be473d8e790d9a1bfcaf3830b20be40ec45c90772b36146c8378937203517860259043009a41c473d8e790bc2084c01681dd117a5a3c9808148917b0134838804b20861784109802d0bce41dc978903b05fe0be437f95e720be22e483d84490c6d22e637f89f70e4a41bc49e851d05be406a2f3c1632b091786025904325e240ec0269071011202142f090770a8a109c01781488bc3012c821823320be08d483d808505fe1c9449e82df20360c7e086812a85ff0be40259043009a41c40998e7b1cf21c0c17f85452d1e41dc16081dd059a17841098217046a08cca1e907b20be1c944af89791436281c38983ab063e4f7c9b745e1809a41c417f804b2086151483b860720f61784119905f0e4a277a2f0c04d20e2012c821860720f60bfca4a815f1cf239ec17c87030a8a41dc19e905f2d261c94833895f0742286a17fc15f05fe0be4381804b208601348388e7b1cf25a522b3c2f909fe0134838805700b614ac2a2856720ed0bfe17f804d20e2111c221808705f21c0c29284f309ee052217fc08705f21c0c02690711cf639e408682ff20be0bacb4842ff85f2013483884470112021c041870311790be69ea804d20e20be42a290772d320bfc80d88b920de0f64b4d87010bc2179c83d48b985fe406cb4c804d20e20be42a2907720f214ac9ea804b2086143445c89bf12625a744dd85d3061640ec16f95e720bd5a7602885b520e6057c07e808b260e08bc82f82df207526fe286852b000e001402b805b05b21bf409289bf0f3e1e8440a884507da162c2b242ffad32013483882f90a8a41dc9ea804b20864b9417f82fb0e0240ec82f969b20de27dc83d9393846a4e4a4fbc7250baa27dab4dc3d908095a66026907105f2151483b90790a56012c821808908361124222844325e2084c83d907320de40ec01685b50baa26ec28695eb203526ee003805700b615941f889b3902a210217cc04b20860134838931920f65a6483b82f9010e0224221814920de043480d850d13761c9419e905e85f35a6483b804d20e2012c821931920f60be40a4815d02c2406c82f87250a1626ea17cd3d5005e043480d85e70e021014837850d137626cc39285d520be0be481d45e7a7aa012c82195e720be1c944dd893d0a1a0b7c837903b0bce1012b4cc04d20e2058cb4bc4470b0124de16f85d5126d4f560259043009a41c473d8e7927aa058c2a284472d2b052401795fd0c16109ab49c15f036a052c0a281172d1d22f60259043009a41c473d8e79117a084c01681dd2d235a3c0a448bda0ee012c821804d20e2014473d8e790c0e182c83d95fd0e4a052445e841b01154f560af90770096410c026907100a239ec73c96930c0e182c83d95fd0292051420d81b520ce5a44a5e905f07921c9482988bd27a95a4e0259043009a41c473d8e792d2600bc016811704265a3c0448426ad27057c0259043009a41c473d8e7902920514b4781b503ba419c1099691846208cc82983c920bd5a3e2a4854b0dc14c06043808526015a361198212ad1704340ae8148ad1305740b0901b05be417ab43c1d503ed5a1637d937aad070b4c12b8352ad030594095567f8c2651ec306567d8be208ec2f4567b8992130c5cb56138dce584ab3cc0f5091559de077946aaceb014402781beace703eca0a5671874221dc19594dba9b622cab37c713268d59b611c81feacd70e1cace56698b9a1c7ca8254f7870e53daa82c4f32a09599ea45874cac77079cb1d488f8b8a223ab32c69f0575598e436935eacc3524c9a7935eacbf17dc39384090ab21532b2ec4212a0259642ab861327ca08d4016820ea8eb) (ReplayFast.packedGroup 6 0x5c548f6411d88465b84213411b823a046a3ddd71d02271eec08952cf8c6224c633f92ce8f771eec2df91f28f7702bc1fdc0851261044e8f5811302a2054c0aa90a923a647b40578089010a0cdc09396f50b0904ee33f85ea822700bc3dd90a90222044c1fd8049015e020409d8101004e55cc09c87a32bc602d47e251e787ae5c228d3c4972e111eee01b8049015e04ec080802f2bbe1eecaf8958f26264e643d291e7087e1e6c8f88235047609048d3918523a6074c16f81ed024a174c27f9718ad5716cc2d455df8f52563e4439573832a02bcab1c08501020712989c03b086e4e62770c49108453b7e223808a899b024cb6c43fb885a10fc21891f123d23b7c7708437087a479c26691ec815f563c0108165015e5b3c1fd8fc4899b55ccaef86e087f7043c0c4914e815f02bc04196ab2b1d02be05796f523d902be21680af23d6563c0869107021e453c1fd91e90886479c266971d021a441c0aa810102721eb442291ef0b6a14242b244cd833647ba1fdd58f021a441c0aa842d010602bc8f5810f229e0404013802d0a6a4c4c8f3844f23e20fec40d87a32d8206540cb90472e1e0364248841487f74c4c8f3844f23e204348838535081205542ac842d0106012409d8027105620ecaf18fc5016e47bc2a7846707f6125c2da84cd0ad2188c6de5313821a441c29a8155085a020c080802707ae558c40d87a32626103aab1c03b021a441c0aa804902765c42057d58f02ca043488380490276008400c956301fa5af48f6808b23ce05542168453088a00ec8f891e90a6a0f5cb96880f0eee1424057572d805a206cb9640af804e0fb423380b7015e3f12b97c19d2db15cb6b878412ae5711142548422ae53119c2675727904a01b2b87c5f30bea5c3ab92c47f016d5c8e0ca81c4abe303a4af8571f832a071ab8dc4ff0b095c463bb95e32be303947e295fb208d56460c48fc48f331e64854556388a2558aac7d0a92b1e06347e2558f804e5c4a989d6c1092212649894799822a1e62ab1c16d01fa5bc29c9c027004200640169562a6270654b884799830e453a2f1c4b708250c9616c8124827700b410c806b0bc6441cb8f91d3044a08b48c291f12626112422a844f23d247b48f3939321521e6416c832503f6174c09d5393ae3e474c11691f1044a461410f91a7043200b476f8ee127254c4eb8f91d3045a47c41129185043e469c10c802d1dbe3b849899393ae36564209dc50d07ae04ec9c983f0a6274c4cb8f91d3044a4614016821903ed52fe0b696cea62700bcb8f91d3044a461411691f1297e564c8f390a9043e469c2f1910700d6019c08082d905a24c4c2f9860723d20f5c3cc91ed2b1e14ac209881d0f36143c092558f82da1602a5fd71f2b1e0b44a5f558f80420064016802726ee5c7c8e9822d23e208948c2821f234e08640fd958f0bca149410996f52e3e474c1129185045a47c42f291e70ba613fc10f91a700d617cc30391e907ae0fc4407881b082614acae446018c0218e240ac5e50c6d1e661eb806b00ce1e64af8850d0ba61e7c40a83f0ae37181410947998a6a01ac03395f10a1a1e643cf87a110362054422971b0ac95c8601380b4936726cc2b2571f843252f2b8ec53323dd5c6e035821907ae103c20983ed0be612f431b845323d55c662278404ae2f11242135715adea160a2f1c5e32e295af6010801908964f4a2f1c22d23e20864016821f234e084c30391e9005e08948c28edf1dc21814afe96bd0e06564c8f383d705b217cc08690a900d6019c08085e323da143409287991036104c29891ee8bc708948c2822d23e23b7c7708219005a087c8d382130c0a57f42f194feae2b474c0b0821906795c4e07a80b4ae230364823570f8426469ab86c02f07aa051c295840eaafb0f6422184008b5b039424d85b3018a55f42d6570b8e3a5b1ab84c431081d5c1e120808aae0b03bc0e65703811e03840625701888e108ab7fc11502915bf629c840eadf708ec97e56f9899e20bc41588130f1e0fb400680c4adef1a7c3b056f58b7a47cab79c4510b76160ab78c0190042022ab77c017003e022ab76d32102595bae2188497099d5ba603f80830b0613cc2c256e7aaa65052b72c3db08055b8e02683d728ed5b8634d860ea6070bd498156df8132026c33356dd8bca100aac9c44f2b255b6e13d80c2ad0f08bcb4356d989320312b6bc19704ea030ab6ac1972ab5561e0879586ada71bec3a256d189e6155ab67c03d01ea022ab66c4510b7213b2b65c42f07ae103cb64c3ed0f822072b63c69f0ec5571e258845b095e4a7c35195c6911b0d7c1cb888cad8b0ef410756c38dca1cea3a7c39b04921d3aa07c71307420c8c9e393468957503c2ca85971a450a3e25584ad0ccd0a16142828f0ccd5b0629a8138aaff097c05953c180fe4f02135c085010e55fa132c2650c8609aab5fc4490c0e5092ac5c44f2b155af62f1830aaa3300e40aa804908825462b5dc02b01b515f6041857cad73086c0e981ecad6f01fc0418580a5d303fc97456b5807610e49cc56b38126030ab4ec3b702f524deb4e8936ad63013c03782a30579367e30d8d9ead5f054408181369a9b185c6a656a3ad463cc421b8f40ab8f025406b4dd9810e47326e7c5cb0b9a3764ae38dcead5b0574086812cad5705940e756a982ca03d40e755418b9a172c12095410c6d)))) (q (q (ReplayFast.packedGroup 6 0x32d41cf8ab0aff332e41cf8ab2afe31a1430d97d52fe15fde517839f15ed5f961a782532fbe5e34bfb829b05465f9c078810f2fc95fde1098089046a5f842f79771805e5dc2bfaccbd073e2adabf8d77f0e520cc45ff57eba6d24b1e2f592c70be15fa63b483910726575c16697f506b65f1c32e94312fd25fac15d97f10e0a1c74b2397ef073a2facbeb8bc2afeb0e4c0bb83512bb65fce651839d179d5fc634283932e16599438297ef073a2b3c5f586710dd20cac30d9644afdf1a1465e8af7192a1ba430d86710aba1aacbf6d6430e4d5fae5f3839d19715fa65f2839d1969591e63d8d7f0e1a591aaedc2cd0e02575c27f86a12fbe5f9c27f95daafcf0a6c151863301e204b4bf2c2bf047a0c1aaedc7012fc2084c01895db258e5dc4043812d2fc70cf418355dbabb619fc25557e1810a08cc0968306afbf07d4978829b2fbb0a8cbedc0f1057d5f6665c8cbd196a3254bebc6e928e9591e5918c7b1af635fc6bb832b0dd21a1430d9646afab590c9af52d183e64b42be9c2532682594cbe8c2312f9f03ec15f57cd8be259f40fb57cb90c217ea451c3a70b4a228a9c3c6a3270d5f261d0966eaf8f094c1db835aaf8b5e34bdd57c3812e02e2be0c6e72f4a529c1a257bf8c4619ac9fc87d110da584c134846f0d655eee16697baaf7b1bf4b4182cd06aa5eeebdd810f25b655a418257bb859a58640fc8085047204b418257b9849a0b2c10197b7862e09f4bdac7db0fdd58963629624af67185435557b184a64c7abd7c2ab2c455eb606584b0828f04340a357ab8dda5ea4b2197a4af53188cb9757a78e264aec27493470c8e4ec2bd2c6232efd558638386e5100a200c3bc92bb2ac21ceab97c68b2e5d5dfe386977eaf47010403d803f00f20cf41805557aaae0c0a270c4e309c15e86b11870707965e72bcfd78d2bd95e76311979baace17826eacdd5048218eab11c6870cd617843119622af270d7c33597930efa0d9abccc68706e60ac4a07579786e60a9c123941eaf2b0c8c1ca921caf27079c1249640af230d9439d88a109d20e6c38993b10c8e4ecabc7c44908454e9615593a4af1b00a4016817aa5ab1a5415592d50ea55916b2286aa9f6b19d437a86232f025844a7e437f81620dfc7da54f9aa7a1782a45c7d311554ecea45934686d70dac9d994f8ac5b185c4564367858a0d9cb164d9f8c46367abc0c3270e1a1ca2a2bc6ff28ad5d663369780a99313cca6449b3887226cab71c42f2dc55ac603996b0ace31c1cb38453b8e3214eaa16c73728590f8602a83e08357168c0d553338e264ccababc43d2eb15cde2209756ae6b19b4b9b572f8cda5cd23a7c3610e9d5b5e072972e8b5b024c2d6529b8e0e4a6aad5c0932dad04fe03c813ea9cb0434a72553b848256aa35dc67f2a75191632286ba8c831a2c320566f8d0e59babb0c4332ec15d562209754a7a701449e944cd81ca1332abfc0e72afd5b6607296d88c0308d430056c182aa5b02b73c5bd2dcd24de01e8936a73709049cd55e9844257a2a30c70928c15dce0b19772902b08ec40a41fb847607eaaf0c4532bc1129e22484a6ae2b0e1cb8a56f382da5bca9c9c1272725561e0b49586ab1708ecac556dd889e5b72bc5c71d29e507a610d81e8ac2719acb09488f8d1e223ab03c1172c0d5e2611b81f8910f0544443413182ca04c243ac03f10e921a611e8868aec703b4bb1578782ca560202cc04700b15a6e221969aad2b03b4b4a55d78e36575abc2c681257152162219484a64b110c992531580824c52b29c6a301aa0a8a999c3ab2ca64ccabbec35f05565df2bc1c37705565024ad0573f85a25cfabc0d48b2cdd5dfe1958728aefb0e5cb18888caef718f4321956aaef311542c2417f847a05fabbbc237057d5dd611b81f6ae7b114cb9e57738a8e05220b3c167261e0becb765771880204ec202576f887a03ac3bb576d81f202eabb5c6ff0bdd5da62288580aecf1a049644815889e2052bb2c5150a3a1b82bb1c0952ae21a8c06b405b80b61592bb0c531092e103abafc04902aa1e0abaec08901060afabadc2210baa074c0f5543784aa0a5ca1b45e58ca612d20fdc5e503f55d662da849b099d5d5e116815b0f055c86b90812caeab056c392856aaea703dca0e5751a58a133aba7c65d0cca12e2ba6c0fd039d5d2ea408630ae9316ec2c2574781fa5052ba2c1690b094ba611f92e8814702940518666ae8703f427644a78bfe129c212572581f25c92ba0d36904255cfe1678032ae7b08fc31d573b81fe139aac6c1d52b1953269e185230a4253242a953d382be4f4a4d9c9b307d9528e39b94a2ac670d84b195739859e0b449b957378562524c9a786aeae6b0aac35557338b9e173436d86cf0a9a111421257319536371c2d18d70ae5b05940e2571d8a42147c3819304aaeb1e3c3d180c5001204da150c0832ae90a66150865d053109fe345827e917319f445c5715a63e1bf4b88c655259152bea57848aae1f173c2e58404ae1303bca2056f581ea507286acff7031a4352b70cd8b2d7b16546f554758e2a1574a3a529b8dca599a83ad075254a126494d55f1816a121aaefd2bb26a9563e0f39184aae710dc1eb84972df94c4e9cc88410ad1441e258889f2afa4c443ddc69b09691e66200957d07b612ba089c50b215102be0579107021a1e62057c113015e022429580850f76) (ReplayFast.packedGroup 6 0x914aee8b4701525ff2b0bc7570eb22d1c5e78e07194621e4374977f0402080c30a860f1bf954461dc9510ab1f12ec43686aeaabf544c59d55518cd6585a968d1dd0a16429a8f6d6df016d445e3c7976e90a719ac311961310a61aaa302c6050ed1433622d93869ba7193c32d8484947b5f141ac4605862628f46e986052aa25d9c36682b728b20edc5f44e238d02589a6e9ce230c0a374a6eac32b2f4a0f34405889a9ba7375437e8dd29bab13fca028dd5183a43341588c41066e13f409190b6a19b42a428585bd23d937565a88b5d15ca2d843118123066230748668dd5216d435e227863a9c47181471182cd0dfa38beb8883589c47388c60ec37906ea2b92302c35d070e38bc15284fd079a201c3f184ff183a181284dd15d030e42e2717c35d09fe388c1a5940521ae445c6208e1d1c5e048c0f38331213659b485c5117856247da86bcb5116ba2b945b0862302460cc486b8dd52171388e27f8c1d222e4b446208e1d1c5e048c0f383311c460ba2968d2d1222f13fc60e8ae516c20cc488b551d8d161aaa968c4ff05620cdc27e8130947b28f445c87688bd319fc2f492d10bd551d60f981e0822702bc2de95eb022647b29b1c02b26c54eae1ed8400a6f30edcbd851f789fe5e1c8fb4a3d947a0e1c3b4535b80da20cc2674a3d862628f2996c5eb0bde110c1ec867f08014b2e0418087038947de855850b0b7a47da91ec70b0aba1caa903c61503c617aa51ec35d1479445e5728af90586048c84cc2e51c470f3c3f08804826345340c481871f8604c48534a3d9c0a13f45a484ff183a0ac41e688070fc61816619951d19490f8e1f1860516b913f69968c45064632fa189c31309fa1d94bfa44fd87260c4cb4184fd09fe28f47118b631bba094cbd88357188e07f40f38373280a42626eecbef073a330251ec393147a51643668dd3aece554220fc055083e00ca6e8c3732b1d28f627f83932f7a374c51e431389fa0c4c6ee839107265fcc37997e919451bce12986a11c320b341ad84ff02ee575ca7986c50e0a1c74be996472fb237f4bf382011c061a3c6e886f30c2e4d6c99d886110fe22649af97a516bd386698a829b054608dcbed4dd19c3e5f5c6e84ddd86261da26bec4bb090d216e42d887a984b414424e920697d318cc59dc0fb03892ac611f82be87c70ac41538be886271d9470485bd070e0cdc3b284ff183a1cfc39e84fd07261cdc9968dd304a62cecc068c2506b65044189955107c602940bd802f003204542a7954b2d361c7cb138ddd010610921f1c4d9265a0c4cb99941107c6374a189d379275615745589249222e069c1898a60984b51d46e982530e6e13fc36e8e1900aa5a6c5a49551184a589c9df86670d3a35f259dc4fd0eca0e1c19b8dd304a64cb427f8c1d0e7e0e4c0e185bf1bba5a6c70c835b035a153c59d855d1f6b492488b85392479386699682c1263a2ac459d4dddaaa2121c242809b01690f8e1f18d7c992f186c70c43e38d3a1c7c33386e11692377464b83e29bbb1a7410681e12c72183a612c9fd184a25026e9d2cb194a0e745688bdf1f6a2db264bc9fd12822844612cfb512c52cee6ee8dd3184a2cec7da8c96814b029404b848aaaa3164c69f53ab951e0e7c64b4ab189fe5544385855d0e563bec77c955e89fb2ac427e88b8a65b0cc41958c008c031124c0144fd89fa1d941c3932d04a60e4c27f8c1d0cfa1be439b97412f8e5f4c3008d7d1c114d8607f82be9afb37fc9d586850d1e35f2300c5cb0d3a199cbba97f9057e01dc03780c9054618041069360aff318bc11b85eaaeeb172c34e866728420a6cb438601041a17c4370804307c55d0627f8c1d0cfa1be42e582d32f9a5fdcc0586830d3a37fc70493ab9c0a186c652977f113221b49af8b48a65b1d94652839d17a14b2e5f4839d197531f62859088947b2fb41ce8cbe8c0b0aac56844fd91721d9451e8253070e19f437c85cb07261cdc27f980d2f9a5fdc27e86d306b6181463e86a30d3a4b2c14c95fb013a51040bd80f3005e5fe263ec66705360a8c05283db2bca4eaa302d7410c035a1c30285ea89fb1be433e838707261d9451e8253301a5fdcbe684ff183a172c27e86df05aa602c351869d0c024c949658c7d263a4f942ab4c7d947a1a8cb988c7ca5971be433e97f7257e5dd49964c7d947a1a7435192cb28ea0e4c27f829918fa57ec2dc8581253e01fcc02802b01b14b2e65f839f157113f633e86f904a66034be680432fee172c39b835b0dc2504408d83e307ba525c27e817b0cce025c04e86a30d3a180494f8299264a16e431992caa8eb32ec1cf8ab498fb28f434e86a330020e7c64b8cb728ea31f2c06c2d32f1a0d6ac05c04304a61cdc33383db08024efcc04c053279528f651e83a3073e2e0a51eca3d073a2982c03c6390bd560162009803acfa18e42f44601ad0e180499657f7af9a022422797f6b00328c454782b10aba4842bfcd29f08015fde0fb85ea95632ac4bfac76926fe5fcabf4c39f15315f9638486850c3617e4a39872895635fa43b483932fca5fd437497f92fee575c55886850c364d7c43f88552efe297c1d18b80afff18549af57fd8ce209a2bfdc4870916010c9b257f997ce0e8c55957f597d60e8c55b5643a6be590cbbf57e5afd21da4bfa86e909fe5fe4bfb86a10726575c9c494f30d8a1c14bf297f11563)) (q (ReplayFast.packedGroup 6 0x5136a268138b0a755140e75851877a5b1ac1ac387306928f60578a3d309f379cc26cc992fd22cf261ec0a3187928f6057877109fe28f4676584b8fd2200ac24d5452b9931461958c50b08b02bc2c49844b08f5054a01c16d0106161284cc6e91bce309c1b183312efa0b14a018bc50fce226c91e8dbb307e2a441cc9098b08b164c6994a3d870e22e437e83872e2a0b3496483bb0caa28f2c21d83f166558deb1b94ecb08305b40e646bd86621af242cd77908aa2162b1bc8910e1a58da306c6990c195476155951cb07f1c74c1755518d0a186c3849550b07b19f42f85839855660e2c1dc3312ef960e634586aeb06f010c02085f08d7b0dcc35e583587725ec2c19c71d0a9960c61cf83ce97f30cc45fc582f8d420ef43b154ed8e1a53b2a61c39d298560b602a942b2d1e047a973c247054e42aa31fc3650e5a0e5416587190c7e4b9c39d531388824c4a1a2c17306891afe32486bf068560ae1ad8357059a0e42c14c67f0911609e35184b4a19b1364866582584a60edc1ab5823859a5f1ac10c45910dd140e39385032c25607e15883d0b03b014c02a86128f8f08143e387a8a3ef1a148fb581b81120842c0cc39f2fdd605e198923cb02728ac1538a38b0171c341618504afe30e7cb1757ef86fa0f3a2fcc6850c361c242fc562fa9264df4b1740af8b2a02babf6c61b0e121ca2beac67f0bd95f3630d972e95b312fc56c562f86f658ba089c6890d5502be08980af1c11501e0178031280d02be08980af1c09529ea0094a72efd500e1989402868b0e541a2579580620fd4be65551afda4d7aa9ac633261d48f6374923ca8070b14a8d4fd987d6584a3e9c6230fa538b60d881c49a1358343574c439fba11b47ec4c3d82360602603c08710b3021431d47d38ce2176442c884d0fa621fc1338b578c8e1aaa35ec67103ce188caa885d90d7a500a057c113015e3292571c36129560ac43c240af822602bc379d7e9169102be08980af19f10e2e0989405214d044e057876502261bcc1c58ae31a1e38b4621835f066e591c65e977d2f2a0ef45f54ae396ae1ba41c583372c8e301c57186a1077a575c3b187050e3a54d461e8cb51a0b0d7cbca4ae3856e50c4bea91d32efa2b8a603c38b1616301c62c837305621c348e997f1056e342443cc3bd2bad1bce3798e2d16be0ac468782490ce20d8465e839528021fec27487d11006099c1e681e3064221e45f586a1077a1d8c1c7962490f31f6c43c82031c521a6438d97f48de71bcc5abcd0b19722d6c374832b0e1a58cca0094310ff21a841de88550ec61cac38e855d1bb51bce37484ff1a0a1bcc35083bd2bae1d8c382871d2a6a2d5c1589812aa6b54d457b82b12fdd54d630d86850b8a1cc437482cb2c865dfc59c953511251bcea1897f32faa1bccc0986990e36602c57b83612fea605640483d0afeb1a2c3ed886d10f25fd49af580b85960cacc05581396ae58cc65a57d5970258cc56746f38c361a1437497d50de60d849af9811a5a62212beac7090c361a1496887292faa2bda682cb0b18b234141de95d71a12603e342861b2c85341662c832b17261a2c9688d090d321c6cb2186150c46183c3068d052b1a1c04996580d84fa1f642fc580b86c658c2c00c7db10da09f435597f584025372b18c24d055658c41a157f3872a0e5c5c057e78d321c6c30757bd8d3e2ada282c6e90a0948de226840082272fa408950bb82e65f9a712d23721753756b1893b0956f116c6ea41138eca02bc0898a6d156e389452f4113af7a1d94057838f02260d8cbf98e2d16be32f4427c2b1109d5fce0b997e719720d8cbf3914f05622bda089c765071e13fc5858d0b06f20ac408957e9856258ca712ce252c6628babf3c36307320cacbefd5bb06895f66100860eafa712d422b886e88d711ac35757c590aa5dfabdec0af02f95dd626c974188b6122aa7dc70d29f55c46aa992fea15702c433d82688c0b0e741e84465893647e2189d0ab22a2060c7e342b5847a0ad2057c313015e18121edc3db08c948de285850f246d31f663e9160a1331bdc0918375213142ee85d8509217d406e30d901aa2bb3f5c85c818322b94e36344938cacdb0cac968c2032fc947de30d86aa8de72d7c1958af6815f1d9437980af26fe50c2057d2d10de61d948fb83b9077602ba6eac4d9096902be15b80af06f22d1a057c4ff015e05ec25585bf014a19fc7018e07194637d43748dd4a3ef1bcc9bf92d1056e47dab1cc379145d4b46379876525a250c41dc825306ad5536040954ca5a31bccb1c83b9056e1d94968835904b259b4bd182b72cda13fc5a389e51c062f3c7038ca30ce20de434586e91baa0cac057959f1bea12ac30a85e98e0217a2b36c33709fe591c09852d1856e13fc16682d5025e0cdc2de92d12c8f30c41988e06ac730d5c1aa865d2c2f1b4c3b14e2595660ac45174e1b9c5a386c30c8e24abb7188c71446f3ac2e0d441a5876507220b34b1c86a12c8e0a9414f829b013a575ca7986c525e21bccbc6817b0426043c11983068de705dcaed86f2ac8f58e4350961706a20d2c3b28391059a13fcaeb94f30d8a47dc31995812d320c1cbef8e18ac73585c1a58765056e50c48fb56178eca380c3b28391059a5444a189616ac4f11ec2418666ac2f13fc3b284ab07220b34a88835d0b7e0f4440488070fa21f6c42a961706b6) (q (ReplayFast.packedGroup 6 0x5942c6ec54f036612c2c6dc76526f5636641484a4aba31e9c3e295d0a91f023c0615207a8c21864a4742e38dd61f8c42a82e3240e5e02c6bc39f149563560b29304b1a7150c25847878f0e30caa8dc0af26f53c16057838a8f0f1ba419b832b0586546c16186e906561c343ef87e7113653b4c58838b015e3c1478085010f0d546e1ba951aac770dccb1d58d181725f0c12c8358a953094ca54562192620ffcb1058cf836e0a72c66d36700060bfac65c52109ea100ac64c6152f0161a61b29868863314bc18c58c78ac253b2c62c6e529da224cc34c7f70ef24ec4321873aab2b086caca58658b9661a2bd7c6dd30c94b9e1bc92e6af2b19fcbca5757874a5ebab6bc0e52ead56ae04996d68b5b067c2d6470f81c656aa09fc071027d17ee38785fab1871c743af54fd8cea53f2c60c5bd2ce54e6e027939aa5fb4bf4045804f096151b6373946cb17f020427658bd810218eac5dc6750c3253f4b089460b0df186470e53d9a8164f64c375879859661e4a05460d8e361832c5cc44d0b0162d625d848ab12b164c606588983b6085ac43c67d306d437628490dcab7303549714889911256e21a1c24d06854e36337938ca94f1654705488985961c3419583950d8602bc37983631112529ca1e98890fee5004c438342b1130cacc2bc805079d529e1ca82cb1b8258c4a5346f38d861bcc70255b987160d8c2b186e930ad22263748888a94f2ee4a1993bf150d4ef638f98888d8762e4c4a95b911720cac1d598b526de4ef42f0870d059637e46f88b430dce50041b094a70ff21b0c30a87ed2a020c6429b8dc0b1730eac38698b5268e1a4c2f08d6ab12b6254c5a83ab0bc2380ac5bcd8b0ac2360ac4ac365312962d645b880b07560cac1b183ceb1670f6420158b18dd2158ca765585899219bc357536782aa56121fec6ff0a4e148c1fe9366b14b1c0c28f852307f26292c57c5230a4e15dc20141fb83aa07eac10c677304162b632d848caf031bacbc058ab82e62a52c54d6132caa0f9c2ac851eacab1b9cb2a4d178986132468b58a7889a149ac52c1290115628e1f38526b14315b42e0589f87163672c4ec32b0631626e2a898998e3e4c92c4bc4f30ada153c2a886c50e3e4c9429258958e1a1b94bbd58938c36223aacac1d32b2a07b2c47c4f3311d6246279856d30fd623e2b69658b11b0cac1e755b986ba0eac19597a72b71622e2b1838ab11310842ab5887849a2b1abbdc2cb07565deac42c36916d5620e38f869d0c1d62063be90aa87eb19fc9b283f5006561fe38f855087eb0fd4242587d848e0aa48555509864e5422320c61b04061902b1fc69d2c7d61663749858aeb31a1cbac57d98d321c6cbec587b8c9e4a7c246844b09d555e6330865d0e6e39fc38e811b2af158661668309021e5862281c5030bc14cce1249332b0f3080c3fc87ed062d61de04080c928b55f2eafe814c90735f2c41c587582825de2c39c299046a516ac38d2f10535593e311964f2c2553de1c3931f0caa53dac37c2030bf161b630d85f6b0d71c1c9c854f18dfa0e1ca7858698b9a18c47a7556b875a1a54126956a962319c43378b108a07188c2e187070e5e1ba445a88b327f22154281888ab0cf035435193870cca0a7a438c69708b221c2b24d2bb09d259222fdc68d0bf538363118e0cb00f1dc43ae57f783ee5fdcc0358658d92172c98a8302b0c749ac93787252451618638e86e08f971d3c3e5585fa5b20312c2ec6932a69426619887072131602e3b8875ea9c7091c15394e2afbf4df451e414782ba051abc8c4210e3e1a6cb3f56bd874a61725a6c37916990e2e2c9838aac2f585c1ad48738b8a1a441018872969b0df45a64f038dfa1d1261ac0d505310e2e1c58d3295232b245a582a717a919161be836319f90e2e1c583752f22309a1c5d6bd0d021cccbc88bf9066e0e2c32297df0e5e1c1c64c83a130be309cc308f031e0248ccc058349116621dc9a386830cce116c54883b7186961861c5876eb0bf5e445fc833707161dbc91457918c8a5af4340966a8c8b33b4bef86452d791b0e39786c2aef75decbc857df871637b2444c4f111114efe1b1839502e65f7a444d3bf0e621fdc444585d8d2a4d1a61ac6951869616e343866d2765616631196130a121c9aa99c3312a6542661b988948c8b1914613838b0ede1ffe34090988c931b3416092c906ba0d0a322c39b0e0e1cbc19882c506be191428287f90c911b0e32286c311161ffc324c8b32c9119163248644b09f0de444a55a3874a2e2a548ca911bda169c6b24c358d262e8a56ecadd186a0dcc5a64add86ee0dec56e55358cf20dec9d95511811e038405944f98aa2153c27c842497af0e5c5eb538b8e6a1a849c553bf912648f2984c0832b450e2e9848de70e960e2c27f8c270662048c59e82b1066e430ca9a91e2a61316543a5838b309e37ac676868129ed426637e87409d0349b483181a52251222635f88889cff1c7415d434787320d1a51ec37b29850e2e2c4838a93a71a7c984438b947a02bc3b898450d021cd437484ff13a627546f38c27213233b459e86bd1bc6172c1c586a104a6199c9df9511280a379c59e82b1184e0dd40918331066e326473f8e813016201c1e9438b9bce13fc613833102462cf415882b7066e0e2a564c2b105562b2251ec5891479615e195839529da226cc2ac80b079d) (ReplayFast.packedGroup 6 0x1b9452996c2b0230aacc089838a5ab0dd496a56fb80825beac80cdc10b36379a9dac247276963ee38983a127f94e861d293a0b1ef014402a8556b18b26944d08032b0f31364243544fa89e031299ec5310a6a451299cc31104113b7e02a8ede8fe31a5c16583950e32080c94d885d10c61fdc3bd87f128164cf499c58278d9a0d4abdad3a92f6a0a02bf1d5532b990d9e1cd8366aa631a44a9857e18d2a1ad2bd5c45b304d3426337868b0552342485556a1888a109a94dc7152535583e38b9878917b173438f84210d364ef437086132bfa22f2966c46301a212e23fac5cd0b9618da35ac7f50d6a1ae496646b5a68e1ad43fa55bd8cda1ceaaddc6130c1e0f7cbc755318752502c10193fb04f95336169825706b54e8634a93a126fa200c35a960ea80b0bec1848305047252f2439c247054e21ca9b5c3f70a4d4cd63b79684a5371a3c99a51b78e7e533435542e78dee048c173506f825e5014a984db9876246da674c39d2f05209e34a83a50ea912962fd882709492f0e17d8041007e0c1a50fc4db20dd224617d807b008200fc03c97e282cf0bec1818167061120e60f98835a62a184cc80860e8e030ac450f46fd845e5f8229dc0af29290bee674853b0e0236e417d86fd0d8a4dacb508d6e8a771c042ca98fb10721c045e1855d09e21c2c94d86fd1c06595444888351532168c29d8ca2a5371c042ca86c50dfa20e417d8db90e0256ec1c595bd178663ec37180af30b2525494d8889194556f6c8188aea5371574678929b19ad56ee2c4870097874dac6dc8bc30e020bec41c86fd0dc6640ca4a8dfd1c0659b4651536b8b2a1c025e1d5bb17861c046dc88390d8a56f45df8c9126d6222467255bd9b7250f45e555bb8e020bec0578ce990721c042c4838a978756ec41c87011b720bec37e86c532062f0ca1e8bce97872f0c64a936b111233a2addc6e3107263ec3118db90e021bf417d99032b761a24b3086c52b7a2ee4646936b1112338aaddc6c5115e2e84a1e8d58a94f0d94c624da58c32223a541c39931191c0e3b889268e03529c3818cdb10721c04c7d86730e060d94b618d91107263ec45388550dc65e94c8b47018dfa1c0c64487030dfa2a0c5da883931f61c04371870d1b663694195866b05561a2cb224a838dfa1c0c3628db9294e60bc41c8c8919c242ec54154f386c656ec9d8529b8e161034347929aa6fb524c9be93a0a94f529c3818d90a94f20e4c7d86fd0e061b8c3358623294e53cca8e98f710fd53cea53883931f61c0cbd58c80a94f36e438186c529e62eb26dcd4a70e060bec37e8db9321a20e4c7d86e306fa4e8c453885532216476318926eb2235dfc645590f83ae096ab2fc7092cbd529e17d86fd294d643641c98fb0c460bec7025875a40217548c65709835e5c22c2ed4692d855a8605788aeac9b02bc3ad55df901660c2a48c70729214cc69989386a9f331c43618cd0a92353e4b2a529b8c32593217dc2fb253551e61d096a12efd4a6e37e88390e0e63ec3718ca307420cacbce8e029bb72ee42d08ba085f7165417d4b2f8ce61c1c343862314a64e8c6d083c72f41294e34387071152229c450886d10aa4aec3558729079217822cfc3a130b90bee37e87031b2a0becc8698fa85f7229c42a8a5310720becc7d87030dc61b2c6c5859f0b3a166c53f8d551b0661d464095df1b1d294ec8886fd0e0636546ed870314a62cbc3438d9094a71c0c1d383a114a5376e3818ddb321e2cbc1d28bac965f63ec33988390e0e1b8c5974ddb8e06433464083a11aaa63ec33988390e0e1b8c3498b2f86fa4eca17dd4913222376c59798fb05f620e438194790ce60df494d54798d0e1a4cc8790cd1aad376e17d8b2f0e06163c6c54b2f8b2a0bea452c5bb0b7a4aaa17dc8390dc664741d0875111662154bbf8b2f2ce215643a587010dfa1c0c36586c51bb61534b4d8769114a0beca3c4ddb907263ec371991d07422cbcb38855d0e0e0cacbce86fd1bb5647637e8ca2b23733dcc8cc6c31945645e3818c80b22b0cacbef55df8c325dfaa48d8fb10725244aef99150dfa380aaefd5df30d564562ca9490b2270e9c1d08a54acc710742575491a9222cbe41c87010dfa1c0c5978db31b4a61ac34396631169644637e87030955643e3438695176152463818a7f31f652444588779321b0df49d15491a92220e2a9ec70730d654f4b2a4877874221dac85cb7f07562e42c83c2a5053d20e6c8387030b2a364a29ec8390a79642630b8aaeb20f1bf470359058c2e223a969c2ab06ca0e5c9d192d311555dee389977ab20702bc3b857dfafbe524ac7dc7030e0263ec6c65901889208ec31d5875aa025964c3a93bcacbb1a6cb2e581986566062c7fc65d0ec563f61959561079d63ee2ca86fd0e0237d2c2cc3bb0ebd220e30d8882abbf22d445993f910aa61626d0c66b0c463682ab3d5df112136c6383956730d53686355885310fe142442a96549b3f36846d886191b5134a66cf8d289b4b36cc6da86231b4963e6454886d2e5d63de42a977f1911387e30d86171c3d61663839858b1eb1a7c25758f3888e109ac78c3e70a3d63be34382b106f2587ac76c6ff07fe121cb3e84e0ae0f114cb8358eb86621bac39458e985624e32c73c59b27231c449c858e5874a4b52c71c7070e9963860b6808b088e114425858df8556091cbfe56518e26))))) (q (q (q (ReplayFast.packedGroup 6 0x1744136827b042e3b5a356c6190c2e3802067c0cf0ed231021dfc6ab269e56f2130c39f072a29ba067c965077e0e4c13086dd0b9617344bc8c010d5a2f0c1c38cf11a0e2c341cf839d14de2e5447d89412f12033a4a0c6610b9a25045ef8c1d2ca63bfc77b93251375250632b866116c20a7a47dc97918021ab41c3896506563442356c8fb12ca0efc1ce86ac91f725e44b283bf04c21b7447d894118122d64c6b48fb8ba2172c0fe8979188a198436e83bf07260d6c4b28261073e322c50588ff146223ecc9b4c8b8b9627f45ac8aaa988b259413085cb1a0e282c5864c0192ca0efc1c982610cc21b742e585d106a6341c586839d172a30040fe8a0b1811300632b86610dba1b24bd783032f120a6a4bcc3bf072a25964bc8c1d188a25e4bc48af9077e0e4c32b866117be322c5c182a312ca172c65782610dba1b2476481e718020c1cafd8b511ca2062475c4c458b9a32dc2e58c45195d25e62e68cb70b9632bc1df826112f2311477f83c91dd125e61df83930cae19844bc829b1706322e4b18965077e0e4c33086dd18b60e8c1ad993714c1311630c8cbe877f32941df8c418b96173431894ac97bf17342e88b6d8462084a5accb5900a6195c33083b727962d621dfc3bf0ed12d86afd994896b31b746454941978625020ddc0ef2e59033e330865728421b6c36e85cd0ba2173c97882fd053a0a6c1e080cf037a06ecaa34b51807e17442e7809d021e00ca598c34b071924b60b98a9a8d5b2b442e58bdf04c217440fe8a0b16d90efe5a883bf16620e1c49686570cbe172c2e686311c4e0cac7938bed1c4234445b08e2b1c0219d4a0087170d0a0ac43fd8ee910c221b414685f70d5a39dc2048499097612cc6c04b5184c240ec7138efe96632cc462285cb16a217345ac82610ba207f475e8c410c2e18c477f4c459662172c13085d103fa3af462082b11db63074130993d1dfd3076ac18ab096630c8c59849798b9a174411a8212877f098460e8ef11e1225e436482610cae198436e83c1077e13f418197af2f12633a4bccc1d04c23bc44bc84fc96630cac62249798dba19841ac8ef1166217343648bc306060c14c9b92f112f12cc602880531661307660e86c904c21b7418185cb0ba2325c03981f8992f1b74330892d192e0d642e686c904c20c0c978865706c62e54bc4829d053606dc1e04c9786c6098436e8bc30cc2325c5ca8353326e0f0a64bc2610dba2f0c3648305021e4d5c04e85cd06064bc432b86612f120a724bcd4e5166124b62e685d104da085c49683bf1daa0984779832b12f1282e19181e71d7924b6496826d056d24b613685cd192e24b41018a0b1d2a64dc1e18ee32cee09d47334e9584da098433086dd06b60f0c7668edb062206d474a4ecd8b9a080c1538b58992f17342e8826d042e3b342e685d104da085c1308ecf06560a9c5b04b5d927a01bca0e4b319d320c447694b258e2e1a441d497b892f338ac65f820317d90986aa094ad0ed209844bc8c971af2550432b86610b960cdcaac80af2b9e389c7648ee907c60a74afd8e5104be2d445ae8b25166155662e586510b9e1b24997937b080d0986aaa8c972ab21dbc1305559aa821daca56cf4f1c4f64f42e585cd1c0261bc7134e1d9c3a110421f8f3c9c3b55647a3497992f208e464b86db0d92569419e80871b6f148cb874daf887611047964da79d825ae476b4d798b9a1744b464c8bb26e5f1a506cc8b0de636da496c965141a080c4964c978ba2172cab48e1d327a387464b95411e6252b4b5399310b9a36bc34285cb1b4e19ac1908d792b3d64c61bc8b30ad4f194436496a725921da464b56a78db61b2429382f5066d52b6aa094ad09fe5a9c2878e8ead4f0bd44fb54ad8ed21944b534ecb8b5e1dba70ec5cb1c3a17347138ecb0c323802765ccbb0ca21b2419b8e0132621bcca568d0c992f55042e58f4f1e663b2c2ea8c971c3964de0bb817926ad310670e99371881653e07e95cca79309049e447f5847e1fd2ca6ce4908e63caaca5c5cb0b9a09042278636b0bb617439459499db63af412f8e42b28f206c2074ef79d9e17d477b594588fe100aca1c5cd0b9e151421358f18a326502c57c15f0389175e43f884d0db61b2437698f10bad2c9632892b90cbe1b6c2e585cf0d920bd429198af0ab216e424595fb1649560e2e585cd0106560ac9fc6852cc164f62e6993e9af30ac45984b258cae197c25a85cd327a3d047a58e77093635e45928d810dce5542ca0c44d2e1d64fe64b993d8c46185c7154c978b96173464b8e20b2771b3c36d85bd0a995e262e585d12f1164e607781c4b26f079c5ae59358b7a5052c99c65f0db6172c32885cf0d92112c226848b0a46101ac98c76930c964be24880dcb25b500c22884eaa793114c3fa535d89e64d7215ac0fb05694eb622893c8a343468490c825f200d17ee9d693590bf564ae2c785891b2964a61c58de8b24f19e4b6147cd8f9a1f5a8cfd20f233e097c800592587220d522f2c64f0bc9648e15382b1123964862278798b23f622c395591789e615fac88c4d909616436839849d2531638e95592a1093241e2bcdc69f08b612e2b50d00122ee060c871560b8d26638aadcc6990e366072529d3872d4256e21e3c6e50cda1a1c3838a532c160f141e39644ac17294c372866d0d0e1c1c2f0979b116a0f2cb054a538cda) (ReplayFast.packedGroup 6 0x3942d984312ea21332586c6c90d9e1b6c2a68523161a3a2c0c38eb2961b197c32b80bd09662c347578eb11cfa142c6a94b0d8cbe195c05e84b3030e36ac7434a6f9d6a29bc0c38e8c94df3ad479c89971e7e10c407286cf0db60a34c78854d1e8a16dc50587971066133c233952e94170394aad96d5032a051caf3428d932e17342489325051926ee36d86c90a45265e2e585cf089665120aec15d2dea004c32f86db0b9619442e786c932665c3c2018523091625e62dd974692cb033c36786db0b9a4c942ab895fa7ce4faa49ece8d031a393a146c28d1e7e126479c49379e863d342da8f4890d3257c43485310a663a7a434cf370a723a823c6c15f2dfd175e07a81c68ad7113429143338db6172c2e786c90a465c620aec0130666057408798f1008e02f432b865f0b9617342e78f451e7e12d42db843d01ca4c9479c84990ad6100c49b844f1c9e3d2c01a84730322133c78d882f26065cdc77e456b8cbe19445ae848a82bb043c2eb84ff31e2011c2e585cd0b9e112c201846708fe05749928f451c9e3ce401a808f01c206440b284331e364c1498182fd1dfa3b1c0ad82250f0601b43c688452afe3b9c1f085af0b7e15ac60e945282bb172c2e7844b080602f426c84db31e21b3c32b865f0db617340ae84b88baf5c3c043812c8667004c32b865f066624f404b80552e4a12bc14689968667004cc7885cb0ca217342e7833308965c3c20183e12eea4c94b9984bb0d9e195c2e586510b9a1b242df96930eb6033c9ed88691ad635a46b3866b0d0a185c2eb86a890d3127479d415d913e15440ae8853835a071a199c65f002663c405e86570ca2173425a848b264a0a3405f8d650b6216cc79e428d8936127479a40bf8b9e004c2e584070ca217346898d691ace165c6b796291636033c6b68d6b05621a34429401380260a341994013866602fc36486db0a3e194432f848500263a14bc395eb1d5a009c05c8868920b0c5448248fb8b96173470744158b1a163c69e433386663ab420a886983123922313c58f1b89105600996a91d090cce36d8f2f00263a1436784151c9224f402898f71d3a0ccc4e2441580263a140f480a9082a197c328848d1cd63cbc32b8f2b096a65342d9849b1a29105607e80131d0a10540b481ce882b004c74286db0d92147cbc343e182ca5d320f4c04f16a105860d9970481671594c4585688027004c0c68e4901ea197c32880bf0165004e0b08ee500263bd40f4818d1c9203d40b08ee500263bd40ab85cd0ba207240ca81b1036a06dc7568e9d1cd63cbc082833302721ea40e78795010a084c3878ed683d30f24791416180263bd42e685d103d22db476b401391f6004a05fc5bf1e65004e009865f0ca202ce2428187031a3ab4abd8e48802705847728013017e1e2c07a80ef1c9239ac1f0808f329a02ca1f0c5cb0ba2097cab48ec082c321a40c68e48817f3cac07580e501d225e477240139af21e9401b8ed70096058474e81510c4e25943bf801313763caa009c0131dae058474e81510c4e00dc02587a512ca1dfc06f810307c209b406f87a5103a114422284531e5a3ca479896c10a6a17d40ca80bf082a64bc73540139dae058474e81510c4e00dc02587a512ca1dfc06f89bb00263caa4ddc0eb2b9e3b92009c7a502c2259474e8ed70f8620741f08451088a114c7968f291e6214d4af485f50026104a1f0c1611d3a1e9408186cf0dba1b542e686c913763cb483b83e11e525b040ca92fe9377058474e87a513760ccc79749bb82de221c0ca960292cb3a742e685cf085a25949e48f31086a3ca42128427095214ac7978e6b034a221a4b2c5cb0b9a26ea0b0d54d12ca3c8c0b096889377518cb51496582c23b5c4b282732d323b924b2c3930d9e195c33087f31dca0a6c47d8f2b12ca1d8c06783a116f925962e585cd0d4e18c479848fb9e6616fcca747f382c25a62313c22120763cc2199c52b0b9a173c29985391e5a63cc79441e983d203ec19983111d3a057c3f981c48667189c81d8f311e661c9419947f3836a06cc79188fb1cd5189e3138f310b96173465986ad1959189e07d81e904da08fc15e41e99e6607a40ad8333b1823cb20f4c1e90666189c10f978900963b04b5281d328b90cce19983111d3a04344dd4627843e172c2e6842d1e66189c74e831125ea189c74e806900ca10b479896a31b5e10d407f85b91e5213ac24884a91e5e39ac0d280c72ba21e4a313c5cb0b9a10b431392f51e61189e2168daf086a650c7944333af120ccc1868f2306223a7407d969086673a140ab969f043e08040258ec103a60b7c10287c30f121edc3f98da7066607a481d87770c4e3cc2146c5bd1e6507a610f80df12ca3b040e9828d1dca07a43c48941040a3a74186815f2d123c8a146c0e3079203ac7358f231e563ccc0db85bf039107a63da81e90fe625947608061043e0a3473580e11c9250ec01389bb06660b6416f96811d0926ee188830d1d3a3c8c0af81b502890a3602787b503d21fcc4b28ec100c2087c33086dd051a3c8c18683c506663c3416c82df1d0a2d441ad8388851b0a3415b41e983d22596bc48ee501c6039c73595fb1c9107a6100832b06623b046d381e9055e3b944dd8f2b01d239244b280e51cd526ee2e585cd2e7a3cc430c8623196125e67358e4912cb0254a1d4941843e0c4410248fb8b9a)) (q (ReplayFast.packedGroup 6 0x3c4886808100964404aec82152b1a181c87d914304be106c4784007808e409c02591012bb23a947518007008a0a3c0ed8281041d106e65786a722190a06aec804b2202106c30391431d4a011c8138007008a10843058ea3051e0914256889d095244e4118910d0d4e247c4e589590e320a0450981b72d8d0a06023804b07661a5414093270ea9106eaec804b2202001c7528047204e01147519889051d011606d802b0052027c050931730361092003c047204e012c88095d91d4a3a8c1488289052a0a5ca1b828f221a44bc33380d92d7e450c00395d907be115c02288bb134611dc20d92b7041a575c4ac803314260eac4ba84a582ee0b54be3441b808e012c026841b307e280c509868f094911de45d83df008a5094211860b04160834045816d2a95001e023902700964404aec800700ae3a9475186a72272451422284a909ce13ac23385af0b7244f43048291052e199c98884770a5644d428489b28c1312a462280db0c12117c04f8666995f012c8808047204e0a2464bc2312a71322e22284a909cd3116079844509525aec2124c41806a011c9ef4c1d833a5aca604c081010a4c0405a4bdf858e0becb764b6d810a0224987812d05f65dc25b0c7330e6e0e32289c5130a361b825aec55909761702586cb0d251212649424b0d893a126c9414997b2565b8249ec65f0ca21232434c165038d178e2f1888690a7074c03280630f921ef440882092d720c9c31547f587ae103a3e3c7c7026d18d621a93988ad74b64b574407887a133c9e78564866714d417f41e98a6a3c420aec6e7240d02fe6cd86191b31004e00981e9066602fc58680ef0d9e1b6c2e681c5039e06dc0d981af0b5e16fc2de8551113e21a470e865f0b9619442e795fb0916101c27f815d1b9e372c30d86191b9905767a38f271d721fd475340bf802602fc0f4833302ba18d442981cf0ad6395432b86db0b961b242df85bd1ce239cc2918e75156e142cb4d8e6d3276354a429c6db0d92021c0b68db682bb1734c788e7302ba227c736893d0a6239d20aec63502ca63c42e68b5d264a05744cb85bf20ee214c5b04b5d8d9e1b6c2a6493d9cee18d40b286570cbe172c2e6889f1cda073c2df8e71096639d46e78dcb092e18646ad47f5821606649b346618b2a371231ac5cb0b9e020c5b6433383d202fc00985cb0b9e113cb8c840309fe18d43308333183a1fd40b28e73039e07142d785bf032a06d40d88e7102ba395c72c843d10d2205608593668feb113c3fa8e613296398c1e48e668667004c05f81e90c6a0ccc330c44f0fea3984ca58e630b9e172c20186570cc21b742e686c931e216f472a8c1d0c6e205411a8e5d060e0a7416f8b5d127a06c40c38e58927b397c7318e6704e60c345b24635802618d422785cb0b9e100c32f8651127918d607781e90b7e18d40e7493dabf6122a0f4c0bf03d124de120931a83d3004c0f4893d0b822c342e585cf126e113c2018c1d039d2db660e840283d3004c225970f0db624f43648523132e39e40f48e5303123aea49ec0430d9e195c33098f10ad630745ef89970b7630245ae804f036606bc5b6875b127a505c9ab4c1d8cbe194407e9678981339540c68e36980312a49924bdfb1e215acca080430cae197c32885cd0ba2173c2458bdf0ada227c2578e79009e0254ab88b6d00652f7e07a816d0ba2173c73c804f012a00cc0e38b6d8db61b740d981af023d24de7a7893711f723ec6f44b5d961a071a2b5c6db0b96173c36484070ad6100a5a8c0f52e59271607a816d0389057632b865f0b9a2d7205fc15d002602fc4e24a0b80e2073a4e2c0bd0086197c2e586510b9a173c5b69325161a271403a842d08961134c99942909160404086840709fe47342d7886914163abc7588eb509322d42505c1891c7639340cb9366938b197c2e586510b9e100c24580fd138a25962dd9414927b259449e49c58ca2197c2e585cf0806122c07e970f09fe2c342e68b6d264a1b6c02380bd00861b2429189c500e60864a148101021a282c7598e3f1d5e3a44219803501c2055429a877705fe1e8c2d7971f2d81282e07e81891c76392c72681970a6a10cca1a9366938b1b6cb8786c90a46194432f85cb0b9e100c24580fd161a17345b6932500864f4c505808b20ee2714029818b0312391c71d8e4b1c9a390417a85351c860c444a649c59d663abc748853513892c3602186db0b96173c043808500e201fc0b6970f161a100a5b6c65f0cae02f425c8b618cc2197c05380430d9e1b6c36e86d50b9619442e685d10b9e1b2402a8443113e50a4201848b09b2136c5b081c702864b84c78942e96c305b409f40bf817a004c32b865f0b9a265c05f8b5d896a4c9205fc15d017d29be5378d64961b62945054a6f8b1e35ba505c6db0d920fe429181652de204aa146cd130b2e35ba05fc65f0026265c32b80bd09660a3436786db14de2c34c78854d16a2282c2338b5d16c216cc05f4b5d9e6a3cdc2da80bf817e3592505c6db0d9e153432f8657017a12cc5ae8f351e6e282c96296d696bb2d745b0cdab1e792d760cf80e5099a1e5c41985b32dd52d4636d86cf0a9a197c32b80bd09663acc6d58eae961b004c5378997051a03d42e585cf161a11340b6840308ce2d447578eb101ca16cc21884cf10561e3c5ae97232db12d7604680b496a3067c0c38e891d0e) (q (ReplayFast.packedGroup 6 0x1af449243b58082010cbea428985120ed423b89d90cf6123c46d82ab0d6911de37186ef0dda11dc4d8448f93b219ec1548247076a19b4343803d00861ad41d2949306f65cd4a9a9371115212ec3828955091e600235ac3b513b219b4343803d00864dd445a886d1afa1aba33dc9d905121a1c00c890f120623543778713074254d21dac5950512165c4c04297875a19ea144c28913b21ce43a5807900ee01ec03e829708ce13b43b3889d0dfe18ec47b858b076a37a214bc9830512276434387390e9600f4020804300f601f4498848709761d9c44e863b0dc60bec49988cd052d0ed631189ea852f19b401f80410d5243b48d1887d05c21de4ade4289807e00f402185970512237c2908297076a121c25d88a4876b165c4c142898dfe0bec2cb89d9007e010c29082890ab21ad414b83b512760e0447a43b58dfe54f41da8986852f00f4021898330f20a5a35ac9d9114e21544ee87072caa275a33dc24d2fc10dbe1b786b48ba71b94378893a8b230e8415893c72f9111de02080430cfe17c220dd2bb0fbd0f1e900846f1fa50d9e343935e86770a949a04019883623ac4ee80190dca524c455880b06f60cec4ab832b07420f3a19dc07b00f20cf420d88eb13ba0064372949311424aec39c874b00ee1a1c15897c90ed20afc3a791e312862244427401991d62774372841b0082010c00c88ef165e0f1c47486150bda19fc2c888dc8033238c47388c5003223b437f88bb13f2079c17d85d3016201e401e804100f60cec23b8fb28033006420d88c505f61b8c2e988e70cf654dc39d88a109d225b41b389328033231417d86cd11760e441298019002e5164b4e8358918b277447586e511ce2314a4948eb9176278a462c8c508362774383803f0086229c42a87270e52156419085250dbe2f0c23e48c591762774462841a91bf00fc02184f30ada1492462c04300821854bb588c513b20f1c4f148bb91ce0a044ee841b13ae231447845d39176106c2e98983076b1d2c03c8077007e00f4020804300f601f44988521090e0a2425d84d9138e0ed445245d39176106c01f803d0082010c03d807d0ba6260c2908487051216e426c863b052e4eec95a48bb91be22ec4c148df91be23ac2e988c511d6174c45d841b0e9601dc03d807d0c7613b43b788f7807a010c804929308de4ab2478c94f0d8625b4448893329fa5844bc04891859a2242476c2fb0df624fa46fc8bb1bd2263446f858b142d23ae47588ed13d123ae47588ed8dfe2272475c8bb130e162c4fc88df8df62272460c3a106560f3245dc41b0e9622ec3b588c1119b27740208931118b276431189d691832774020807b00fa24c431d91a3007e43b445d841b0e0e231450789f10ce6230449c82fb1139231645d88cd113a0bec23b88c4919b0f1c20d48c580f201ec19d925091831b9417082df30b9227603c803f008601f444e48bb80f200fc01e804300fa1becb4285210a4e121c27985b90b05182e19896448837106c30589e6913b1484b0a85268d1f0e3cbd1460b8d4201e401f804300fa1484305875b0d1e182c350875b007e010c2de8520909f0cac198892e8eab1b7c293468f8b0613cc29386fb0ee1182e01f80430c131b1436885268acf0e7c96f44ad86c2213a20dc4ad0ace106a2fdc3312451177606a974f2ca5159e25685670032005c0c04567895a159c4d789dd00f201f4a1e8581286617ec44485dc8bf701e400c8149007e00f44a1896b1182157409a90831f26060c87a45dd807e00f44a5855d0b0f45ec87481832009159e4ee84ad0ace161c4b9888912ad161e25685671e0a12b42b3807b00fa161c2fd863b0ba617722fdc4ad0ace161c03c807d0b5e16142b1803f0086177431190e70a1e4a3a2eec5dd1112177e4b8828112f517764a9828112c1159e4b489b90ace0ef44a388c5039a1d944de83650dca61a44028a82839b01e403b81cc8acf25a44a389b900f200fc01e807b06560e5419e915c895b0fac35083b904a601e403b807b00fa575c977829b00ee01ec15f447d929e24cc19389dc88ef258449f8327142d0fae4e0896314320fac3c3441b92c6270450c888912f90fae50c896311221bcc166897c876b27fc2d0899a852f270c2d08994851f0fac2ed4289807e010c2b6852085031be4c43404580a6013c332865b0545001e02580472bb244048138007008a0a247ca82810cfe4c542b390fb2286325c886825f11e223ac20d85d5227211f489a4281808e409caec8281227203cc64542818502450c20d828e85030a041448f95008a001c02390270096440411a85dd0bbe44d487d846f11be097ca9c910c851f0a247ca88f10162262a140c2891f2a012c88095d9262a159c87d9143083627cc4c585d5050262cc89a4289808e57ec8134281888a110c89c846f226901160259101008a4bc487d8047204e0a24886828104be57ec7ca4281808a011c813804b22020a54003864f2bb223b4478828111fa1d8c38e88f72632186c8a14281809601342fd40c9888662ca022d5d9009644043039143008e409c14a95d7225e0a2488680450d4e44e48a280f3088a12a42df84ea808b25641d08a12800f011c813804b220257647528ea3000e020c0799139008a0a4414a82970192033489786672d7e50948a195d70836327c50983b5119901160239027000e03cc89c80ed1f2a) (ReplayFast.packedGroup 6 0x165c69d449f8f2a2084062800d081d11de1eb842f07e10fae01a80e90f01036625480d887bf05542d882fe878f1cdc1669668876b020cacb433f81aa1a8c1db946e8287050c2ab43358dca1bbc6c943178b42169c54342898b4254f2140c8550fda1c341939781062e1854bec427988b21a2424f427189ce112c290425581fa5cb20e6c4f702f5034e16183270bbd01f6015802f030101ee079959880f3055409c407784aa034c0534043899212fc669404182b214cc0d280b327e2221a01fc3df2e2d00f600b805127e5006e18796ae802f006c00b82810d1d006e44880168033091c1b690ab0efa502a00bc2810032006c03d83eb002e00fc30a803d141e263c1da89f90c2e1d9c504403d807e185400c801707d607342e982890082010c01e8909131225fcad0866d115221b4c1c84c3130a01dc4c3976b0bde17b44c086c50c9e593203bc017007a262401f8623131900f601f8615076a00f447788e90c4623d201ec03f0c2a0ed400c803d123a24643118924807b174c03b868b0de200f40218d7d2e6901de01f8615076a006403b807b057a174c140804113e2648c1c88dd0807f006403b807b057a005c2e98281051201e4020803f00fa262447793ff324627c419f8e0112620cc413889b480fb00fc00c807700f60af400b85d305020a2403c8041055601f44c788f927fe27e4498833f142e26f41988271b206478a03ed8f92b4100fe00c81cd0ba60a04494891d12161bc4344966111a9007682891fb04f646c200bc01d039a006400b890b13421a2c14089ab0cee174c14480410086568415588a910da1abc35584c90c2a266405789a713225ea4bb5899a803b006403b803d008601ec00e803f057a0f1a01fc1cd002e268400e807700fa119c27383eb00f61a9c47b94950c7100760e680171342006448582ab00ee006403d82bd039a01dc03e846709ce483a00bc01904e2247425f807700fa073423384e70ba601e401f8041008601ec00b919d21b60b7c19a9234802f0fac00b801904e2247425f8689050224a433b807700fa073423384e70ba6006c03d801d115221b435486150ecd007633b86f10e7611d42504017803209c448e84bf00ee01f40e6846709ce005c06d803d003a010c212847710e209e424e84751ffd09e600c8271123a12fc03b827890e300f423a8ffc89131274901427980fa073423384e7002e036c244427193b201dc03e81cd08ce139c1f580170032036c140801b008201ec25f8271113a3b0c76290390182234c13c919b2d8a460415e8275231109e6337827704f24e34438887a913b227400c8077007e01ec15e82ab215922762e9801900ee01ec16f889d057a0aac8ed489d80f201ec19f4271897e19bc03b807d039a119c27385d3007e0104021872d0de209c439d84a108ea467417090da894300fc01e80411eee0b847dc4489807a010c83584751ec109c625f866f0d2e116403b807d039a119c27383eb002e006406d801b00f622a4450882910da1abc354861504e21284737840910e218341378211208109c625f866f0032006c03d827104ea21c41078ed888fb199424441cd839a0fae1448a110502287400c892b0ba65684454886d2e5e1854020804308fa27f4bb583ea88fb0a2400c892b05022874ad088a910da5cbc3118a18839b00640e6889d124907360e682ab08f922762e986eb08fa07341408019003601ec15583311252568445388552fda246c107890331925f9a23ec1cd0032648c47741cd8ba60a0400c807900ee01ec15e847d1252283c0e6833512c20c8c1ce91d507765df44bd41cd850211f45078019125201dc03d82bd0d3e174c03c803f007a005c020804301ae234c1d181cd156e0cfc50b898f066219bc8c190a723ae3f0c170846f302111f64ec85d32b4222ac405837708fa0f4a2e9c281003224fc4808939125e0e742e9847d2c5e2362131d1f31fa6098c8c6487d872a583a427c64f0e811d9e10797e68d2b0934a9845df8dea53d2140c28100f201dc0e7448f84064a6a23bcb0d20d641b424b9068850311dc14089d688ef006448b89dd003201dc03d82bd08ee0aac15388ee88ef123c140828900f601f431d85df142211dc30c9495140111de01f803d08ed177e311921a891f0a04144801900ee00fc01e807b00fa1d9449589fd1432284415e863b0556188c23bcfd1031a42ca144c477109e1c1c44e88b710160e9414485df091e5e8c477835d273d177e144884f0d2a11dc477909910fa24e2144c84f0d2a0a0423b82892eae1d9c2ef88e9213221f449a476788ee213cbab83a50e0e227445b880b0d2a0a04c1d89352f461d9c474489dad7a11da427c477109e4dd44ae484f8d2a0a044fa8477116a1f44427897711ea5e5c49d887d870e5e8a427ce0108ee22dc40588b10fee0e94446893b2f4623d43b3c35d303d123e383847712e624e41b4848e8d2b0a24507847705561a5235ac18322b11a561448a1711f21c1c1448a0f08ee1a54bab90992d7a27e449f88b505f621b40208043306e17bc33497b28cf711cc8ff448f858a55aa23bc477091e00641448929123a1a1c46a86b5070e19ea35ac01908ee235448e8687091e0bec01f804125b619ee4819333120d123e17d8019007e01041ae92db1206241c361892488ef006448e801912020064144892911aa006414089190dea)))) (q (q (ReplayFast.packedGroup 6 0x167473843ab87560eb662783b317110eae1d583ad16ed39c6a7c8d6c9cdf126426695f70fe939b60da94e485e30bec17886e09cd739ac736822b043a46ea736ce6b234a08848f04e6b843e08b411491b09ccf537c0194e63b252362a300c6f90cfa1804a244e61b252367272fc0b11459397670084c90986346a72ccca707662f521fbc3f70065002613a8008918b12744624e579f1e12647a94e55836e54aa729cf59201e060c8164e4f8862125c4624e4d9f86429c0c1914c9c973d8480b8183206525ee24e897a9c933924239846d1ff53926946847520012556c71849b092e41c2131c2250452463212ec26304ba2552723d20f248e0f2c93346b58d6a3f4a721c32b0b2139061f980328c97080c2d1840d0c9538fe3188449264a600a71dc3f70bdd38de22584ec95870ac45614e2b934224a2713c5c10d1f05ac07e868e86df09241b74e2189e615bc29247ef821e549a325c0c10d2e4ea4bda87ef0c96636200bc04f002d25ee07088c483bf13cc4bd81df0dc1387621896fc83af075c0fb4569821610f440a988b0ad1375e36686df0a3d374624c95ab2bee10426e7c0492aea031400087769b9711fcbb64db7805a009c12d4daf8e22169496b4dab8586215a16bc02905ad07760ee82129b4f00bc73d4d998ca21d026bec74b1afa2cf26c0d45b30ee02242764d7d9692166c5994b1d89922c726bcc2a90d292636bd6898c81e303c40454d5b9ab63dec0c38faa9ab706240c690909aa759d40df80ef01150b5e01382d69a2b4db40ed97909a13014c11a808a85cf534c1734d0782361b84a46818099ff1a2c34486851749334e26f84dd01153326613859b183d32de5ea84bf17452c7625f8b1c90af177c42b85da995f1b4c1a94043808633242618cc2992f45648bb8c8b8d4e45fa622c0d505f12f7e32a864f30112f5e01d8039006a3eda5bccb7917ae33fa5bcd5a3075a0eac5bc4bc3adde5bc40c04b9d82ae056c872495f92be4fa46f64b6d85f60b341c38e2e96b30dd4a074b2f8df6147a586c2cf03f1287e195873b28d25fb250ed3253065286611582fe942f1b8428f83e70025059e0b382fb010a08e4b76830494270b540bb835494231ba4c8f45d98dce213442a85d90e52078c1908302864f0c9c386872a90f71d143a386cd2a411d3e1238d0886ff119ca97837e88d71a1c12482b107360d843a787cb2ada21ec2354a0f810e52e2504c23b04820c1a501d8a70a452806346868729d127fe1ee840493fb100420186ff0a4527e623f8400934734cc2338597134515a60aa856927e201e24fac3a1281a21da3e3c55d0511002e15882a71739002610e95d10f26030c004800b0f8d031e24d80c693e30eeca6549eb86c6502a4f4c23706051f2e124868705621f2cbfe49e79c465a6c43849e38eca58a44eec64f0eb5276612683650d160aac33698010ff622a41a186b92b79275e96c970293971bec29249c788a613b24e1c12b005a07da4e0c0b90176009ca8149bd8cfe1cdc33382592f2a00ca4dcc03500720ac413244e7889603e427349b58896139a4d8c3972c6126be0e081c30115223e447935926a926ae30b85f6934f002400180e529b203124d1c4151bd5005e00b93ac9343005c5ac499b802e64da4ccc0171dbd265600b98ec9323005cc70498f802e62921fec01707f9263600b92fc87eb005c1fa498b802e53c24c4c0173059107e00b841e8bd3005c2f444e1802e13824c3c01727a5261600b97389307005cb9f417f802e05fa4c0c01725d125fe00b949e92fb005ca4e497b802e4b824bbc017285525d600b942c92e7005ca144971802e4f5a440c017110125b600b937292d7005c9b24969802e4dda4b1c017260d00ce00b80328117005c04549618e6e05f2199c155066525764ae867b88ea19ea4aecfcb08da3f224acc9590b2e0a9c5e749598b2e2d1a4abd1eb23d2126482349559fe2097c8cc4953b2160ecc1d68c56929f1b6cc51801292971cd4c3049478db61b4436b86cb2f95250e00b8451277104de0a98136927f2db40428089025a4c3c01781f5080924ee0aa85350932101a49cc49b0b66069426792c52e0524d61d292d492671d2cc224041887a01022f6c2230bd924be0b48bde92571c34c4e46fd85f61bf247cc66b11f109e625f827892531cdca54426187420982492c65b2b75247e22d8a1e8a771d2c29d48df8dce237a06cc0f301b11fd621787f480ef118c03b491d86f6649a48dc0e1291d246617d94b6922f0beca51430385f60c0a184c2fb06110c1617d8304800f0124003490f835e59da485c36d303d242617d946c920f1bacb1b490385f65eea480c3952f8123f632d987a8fa71b9c3e948f98d0a4e9247bd70f2bc923d638f965c91e3622cc5b48ef8e5a6082476c2fb2c3123ae373964e8d7b1bac35e48e98ce25902473c6eb29f5238e37397a091bf1c1cbce48dd8dce5e9246dc3a12f4d236601d96e291ab014cb5848d3802e115411f93d6919b06b4a7248c5834a05440818539093e375a020c5b500810d161b8834490a361ac428961291770e1c45c48a59f1a11cc899489d8a6a41d2448d137093244e2438c4d9287e12c4bb1929e8efb0e3c1c8834f060f0bec1834767891a122c22580f309d51a3e00b97068bdb097cabf800b03d5144e0b4851317bd174e7f290090e4a40122d3ce070943) (ReplayFast.packedGroup 6 0x50cca4a80a7213a43d2605c59719452bbe14698e312aa168c774919f15dd2b5e353910e92f71144b9d46178c2e2cfa3aac0e701d2483a184cfef0ebd09760738eba814f5bcc0b680a71e7652540e28b3b076a42ca053c0a71e7650cc7a594951e9e0616b7990b2814f3cec0c280a713e250cca4a816d2de606c4487875f0ec25bdc36286d30da21824797830914060cdcae481c300fa100c3aa92bf1dfa09747238ad718160b6a3aac64f216653bc2f541859e76029cb698f3b292a5bcc3aa8f3b292a3cbc6ad828d2d42061424b90de86130c14a338308814f3cec05394950eab5bdc288d6f3036e3b9a053cf3b0a2218243af81b11e761444304875b0cb61974327875f036a50cc72a87552de652547978e9505f6149c3a080a709ee25ea74ac6090ebe1d6c1dd864f265e0e32288d6f31e76113428885171e523a54a199495071e4fbc31890f49d2b50cc1668e9521eb0adc8594f29ade605b479d94951e5e0e241dd985921c61d8436996ff06a205dc0bc864f0e825c244bdcf2912f643b64aa828ca16742cc80450e3877661647f7c7610da6541a4bdcebd227640048719299255625ec8394e1da4b211bc7f74cc3892e3872605c9551d392e5e2dd929e86d739244aa8d1d172e330c1b58c0aa1cf4fecaa150e58b025da48724f23a276472c188924685b70b6c79144b381925b9425950e5889a121a131c26324a13ca622a86392e963d3c77e8073046a078479450db81d203ac0728f588c970ec432550b3831a4092852c5193171427622a8f4f0c7208ec9675085890e1a0497d848b08ba10120edc1db041d0b760a8815722390b6e16e90a705b6425a7cfc18d031e3e7a0c2c18522d206447d74185830606147f85083a4a2486c95692a32526451c0a980eb11b141c68a3910f0d4e44ea836c6a7250141ae32798aca0d30d8c1ba837915a9414607e80f5253d002690791cb248e44ec83980e302a60022826d14b030e4292823d0e3030e45da81ed03d093246aa820c315062248ca81dd13122060c3488e5039843e47021e2c3c523f940ce538859715311ace0b486b2a0133f4c80486a72001409685a90ed0d4e438a806d0b50a1e48027fed87524353acec15838e9553245c796417baf1a50440bd896d15510d361a6825904ae3aca7fdc39106b13f26afd869f096a504c23180b89f73116c99b4fad82a63eb223ec65508f93ede243802b08be52ba7d9c45f014d2496498892527093cd616698d09ccf533410b41dda5e207741834925ad0e2492244c4892099390612c80da9a0b194432f848486030c041824cdf92d639041f24b0dad06284c7334301961a0c0260dc73502363cd461e42e199be306c6828c8685bb3c8c17082dd23053eb618880089eeb05a4ac04e8580923a127a6c0891e993dae16783069e9f115431c8f4d810a16027a5d3092a26160279fc36907063162289cf3f0a253d1639a85cd0e364bdc79fc2ef1e5903c611f80f0934710544d14f3b8b7a571279cc36306fa33da79bc09703993cd61dd817a9e675e143b84f31abe202da794c9691e51350e311861b1a853cbe22384289e5b05a4a2a4f2babae1a84c384e9f864631e2526c6a71f5909861308a4d0736298256cc2b11d3d2b5e56c8ad69e531bfc9b580329e4f56448a74f23a30a474c16f90a89e370ac4570832b15a53ad68a98eb520993ac6758910a87ef0fdca254f11a222487418a91b49e0b0e748ea4ef38a2239f42014e5d9cba37a268bd1df229a16b482243e5806625a41f24b9b8532345c5cd801d15933bcc5644c25984a485a70fce1f1e0a431c16f91969e1b058cb7f4e1f9e0a0b7416d909c9c2f387caed8e169e131bc4ade4f05a32242f417092209dff08dcbee82b69dfb11549cb45d1806e00ec01a8f7483b307dc0ec85d09d0b01347424b1d963a2ba277bc219042a39aa77ac037007200d47b54ef3855659ea773c4b1088e3b8a554c09d09692a967738aa90c362a924a7c6c9129d3ba6774922b22560c448e24ee99dd2445418690fe9dd30c3c18a91b89dcf188cc8447558d9a1d5273ec5cf280d03b607680951cfa55c2380c2ab0e013b9631c8631047660f2771c69f1dbf12d42588461084d3b6e24e923a9db319b43118ea09daf575c350945a9dab0a1415b4ed3ae161c74aeb93250aad17462e886e09d9f0894116918a9d9b03241ec95289d93014c118808a9d8f3b1c8a881a321dd3b1e0ce819722113b1674581f501913b0e7ac8f87032e3e6a68bcd171c1b38346f44ec1886e0fc2078c04f01e12506029808a83a7074c4a04ebd9d7a4ab421a92989d7b10fc21892a29d770384074904c9d6b065c8854eb392d2149c08f8e409d63476c18791f49d5f14e4b654eada10e42b480785ad2161383630d8e0c9a2f39743118d169d4f08dc11e83068d6711542c146b18d6618f43584c57873a0e5c62b43bf8cda1b941df4ea5a16a3a8e0c391589d434e8c37693f49d3f0aac5664e9d85620aac5604e9585f6282497b8638957f0aac55f4cb782a642125cdd67b196e2e6a748c6392b72022a746c43125393a2e02a844301153a26085819b2b353a1e4a586570ec5185e311861716a93a1602390249cfb60bc06d433380920cca73cc2b1167d235e15882ab11ad18d602686349c6f03cc71b4e7784e609dc8064cc9999230ca73ac03b28ed39ce07781ce9ce3)) (q (ReplayFast.packedGroup 6 0x29be0ca81c88617089c1168e6b0616460a4fcc45b31e927761558694933b19fcba0404380860722143c231050d19ce3398ea0818f0394063446b8cde11aa4c8c21b2aed26261ba951e92e70544af7494f84523b3a2ebc1650bad21ce37f8e3a90b3112c4fc46d98d1660021efc04907bd19ee37c91b68cc70554c6645ef805a26222b8c39d10e5144e8fe9159034248620dcd049203e06648164143a0da49e2021d8492b4e15c44d181b9008625e4c2381430a32146c2b787330bde144c38f8ee51339050e3b8851b0ade13cc39994150ede01bc077871d1e8a1b642898f7d0b9e25cc21281428bdf1b246cc457192f2010c0b48487089a14642c243f38cb2198c25c40438086611c0dc85ef0ade5d0c2b881cf0102268c97d83f28bdf010cc2384f30372254c4bc941501020fcea7f899c808706e42f78043282a5eb421083f2808706e4a0a876f0086575c1f9c3b513b9010ec23876f0e3a60bc2798f4b0a4e505407783f3037217bc2b78393036a0eecb6883d9084a2774303876f0e96145c33d8e5d15922b140218d170656061c5718b1c8cf741347258275215a06347e54517978a16345cc43f38372611c2f7894f09e6121caee929f0a2e0fcca0a876f10b201bc73f894b1f6619ea42cc04f253e1dbc3b8871d0ec60eec4a5873f0916117c33dc983071117beada85ef09b650520dcc1af2b4e216474381b90e661becb4292fb0e82193c3288653132212e442c81b90e661bec743968525f61d04328899109ca06b40d896d105f21c7c31890092166561ca0a95c1010219ec10a80f7173648324c8c4f30a8603242898526837306e44d18c43282923f637295bc837321642b78e8711fa1c74c619495069606e4b68807d084923f647e958712f2121c4d148fd90b215bc2798e8711fa020407e90b30c76254c4d148fd832a3a1c42c81ad036215bc275857109e6268c47e84872bba0a7c28b8a6f216634444aa8d0900aa150c0048f290b66126c5bc906690b3500ca0e940310b205b42c280750112264242cce87132e4bec42c8f75325a42ca4ebc9d7110d3e7e8fe910f061e478a743c1b102da3d2c7cf9787260a13cc177876f0e3a3a1a7cfcf4b036206b4c2384f30a4e3b4c3b74f7d89623d3429f4f4f8b1a16246914f4d8cbe195c25a4f4b8e7a1dc279dc73729d53ca639b834f13361b82786cbc50b122eb275dc2751f7d3abeb6f80b49d2b4aacadb92189c8f19940f0896c8db31b6436e85129a9b35bc6a3c5951aa9350e93f924f07924862688d0eb031a401a621d051123d254e37f96088753254c6218d11075232fa621c95317d903de6a180f695df38246b685a11b852b5e621847308ea48d2562d08703123db2526c2ab05622b124eec5bd318225e4ad389dd149a3e9c0c6908c949b29340c690870d4e424a526ca4d1f3527764ee8189154b061c7bb49dd830e06247b686a71ef91d1e2c68c608bdf03f4b6645118cd619c459f4263830e3e7a07bcd4d1a8d029e07b80a71e765bdc0b494952de61444c9c8ee681ef029c07b80fb02d2071479d80f728660ada07bc0a702d203dc13196b72e41098e13180a702d203dc872426381ee5adc053816927aa029c0b480f71e765da4131436b8e8a1d1c36289dc84c75e1c72384aa81ef03dc1318b51014d098e07b8f3b292a098c84e952e84c75bcc07b80a71e765a2ca1996950a3213fca4a8f2f0e9654bc233968527ee374c3b08393077606c464b895504c60dac94c913b25563abc946436b86d64ad42d6907a86d71a9c0c591f284c70d741c482f505fa098c70b836b0cda60445d0426384c6420a1b5c6a71ffa359a07bc0a70a323a54053836b0a3605a479d94952de607141da90090bde5b4c3a0864f0ec252d407b45efade63ceca4a80a702d20dac0e283b52012020407781470a3614647978aa50bde270c87682fd20e606448199123034a498a552c1c52a8a52541da900901de02040a381910312325c982817d272a085456b834b24de3a045524ad7828e532c17e8aef20650dae79d8ad70c9e1d840d880a70a320dac74ad6f3090d0dae79d94952de6391c4ce953b06d5391ea4a92fb0c6226721b5cf3b28662b5c32787611caa5bcc1dd8393014e1d6c334968b032a1464a4a8f2f02d2267422a83b51dfa34241c7962506d6002256bcad7014e391c28c906b1e76525428d87411e5e5bcc0d789550519391e79d876103622b5e79d9495014e146428d8ad72de6267256bc455300618c24ced00901ef062464b40a795ae26740538e4701ee058cb444e479e76267456b80a70ebe5dcc013943a95af5bcc7238f3b292a42744ce8f0d0309280e8ab849b2059267605380f502da26740e2495592aa6434c71499d9e76029c07a816d1c8e50cca4a899d1e9a3d3cb798581057a11346e98761036206124cec0a71d765d4c79d8ebb03621d7c36286d1140657242d78e470c120ffc1f394952dee3cbc84e96f30e0a029c74a84672866065481280371d0a3af47a5899d04323ca40a88ad7228d2676ad2899c9e973af4839929922764aac90780e311893ca64aa935b1e4703940759052933b156410a94bf001227844aa88eb13393aee79d8e4728665254b79909d056e0612004cf2300113a56a1981b72dee5a52723d52f014d06168128187192d029e723816d1676029c79d9495213a0612723d6f31e76) (q (ReplayFast.packedGroup 6 0x1cb434c871b2bae0e4c35f852f059627b4445452f87ee2dda249c74b09260ef4c1795d70d8a1b446508d6d1bf61bb4c818df31b2651442d34493892635b4262cdfb179a1fc465044938d321c6c1fb8bcc88170b2c29794a6849f1fc45e542058b8a1cb433686e50c361c24ade83bf1152229c430886d10aa17e42fb86a92fda1c9c10e840b098a124c0ad878110de0bfc3e4824d049e222410249b5936a1702376c6ed320a61a442e49b5838626d25ddd25f24ba14cc8904b119622371c6718dc30d863232588cb11175f34347044b11962233dcc8c8e0696232c44679866d165222c43bc837d2d8633d2594d35519a12c461cd83710e220dbc7008d6b0dca1a4ca9a8b4286df19b434393b306de1b945a249d98c2a188c322d3f71bed182e34985a12ccd14be31f98690a5e1fac49543f7872e27621c0c3810c8a309c1dd95c50c165994aeb86d107ee272e9a097d1067d0fde6f4838b15220adc4e58387263e284cb41865504b20fdc6ce8d9b175e2ca46418753873a19021fbca912f0a2f543a983f716221aac43f933b1bca32644568bc4939737a41c5833717f2477c8ea8bbb13962ebc1ce8c829777323c1ce8bba939747742998531220a4764b45889f13953146375980e8c1731446f483810c8a309c1dd97151b76379c6f2870b0c36182a5eacbd51c2635046538b4b073a35f634887cc98a30e0461383bb2bad309e6f48c271afa314467d8cf10d0a186c582867105620de4acf4dc9a76e1ae49684d7d9bce61346f44d6590fe5472613c3811aca0ef46138de89acb575c1c04c279afa33b46f38c9913622f12305cde71aca2cf461386890ce20ac4375860a9afb0d8c6764ca986c626c6165832b13610a06161828098430e5431f82cb13db529c297892a8c8b379c6f58ca91bd20e0432283bb225e30821fbcde90c2a186c70689ed07ed308633686e5169a3082699c61b2efd32a61c086450776601a59ac32319d119166f58381166a0ef43228de7225e37a4c03866d0dca308639d88a910c244e259ac64519da379c6f486e50cda1cec45084e91669047e093811e97a71fec34c86d88637080418d4b35978a502c64c47538d161a145e94381870237b21d9c4f529750e063bb838107660e1c17d87530ede4fb256ec0e52ea2556a3a9c77707660e041c3937915220adc79a8b3d06f23f140588d3287670ecc6f3474d88b638aa1d9cc27222a2cf21c0c9971b76379c3888777070257143438b4d07660edcbd889a30ea61d3445988552c42378c7088ca911ba37a23a9c3b704a6257c9a0845b2ca64e1c11893608767448c6f54381870237246108b352f32323a1c0cadd0eee0ecc6f389a3209a37ac343866d07021d343ee8e5887031a1c4af8cc91afa0e0422d934111524e1c152958e87672b746f38deb1e121d4c6648bc5076632624c4d26b225214cc93647cda5ce1f34a71441baf92106c4c4513b910a202c4854571854e006222cc4590ae144e66dd8de531263592707ce0f32391b6e36786daa26f4e8c39d8679167d44d615591338c360efa897c7712ded21f6195887ca2571294095447d913e11f2554c73715512d661558b589bc722c43bc8de287670ecc37897589e131a1ca8747538ea622c43bc8de71cb33c246134753a72239643a95123978a4e8459e5115af3232626f1d3a31bc540960919024a1eb1b7c87a510d8a7249827d6c0e31f59442e13b827b235d440e8ab8fcf030642c2880c18d1f9d387670e9264a18b459c86281831fcd40267ea90b70306456a185c94f0616464c11191e09c1f383c6f44143828647f2571d02515c64022135c44904d63422185c22b061543fe4b4857ea1f70cc41918a5ca1eb25fc1ad50edb19615fa875c037006a3dc236dc6c90dba1b6c50b4d3187b25b72690c55b1a42158c698411b8b961bfc08d499d880a2674a4b5065a0ca45bc0cb912ea1cb02149b04d2d889e34222adc5610ab634b209bc30f026d437e4b494bb006542b6986910687030e046f5509d82064d9a80fc8b310aa22d49fc862312121b7cc544dcf8c4624223bbd01f1bd11346aba8dcf0eee1e4c00184d0a10f03e4843976ca12723c46c95087a93611e2841c6d10a3d41ee04198bc91d715844754fc19fbe3e4c1888fc0a0e741cc2b1855b178141ce5d9856117550a7632a829ca0db62145c9504d8e221c4c64750439a5e11ac599502d8b1e3dd2815d5fb01725db404d84b493eb0cac4fa501f99da1bcc64c4d0d994a1bcc67c4cbb9c0234343798cba9ffb0e94a0696bc9fdf163469c4fbf9ffe43840c191749eaf3efc75dcebb04e609dc7ab4ebb9d763d7a7dfce7703063efc139827720553efe8188275229139de73b90a304ea40527bed8d31ef93dd6703991b1c152fce195833117e53d2e027805509613d164b684b49e530eecc614ed599e62f2ca058c9e9d9f0e846274ec7872e0d0a750c32313e93a1e9ba8bca808759cc0214e6b876e0ada725c6951aed38ee28c8e489ba30adc76a92e29b331bec2c24d25a83209cc13b90429a23069c0d490289887310c8a945e38862178a64bc4311ba11ad635a90b498873f2c0c190ac833b45ac7f9818321a106666218c97033206748144c97a06e068c87c4c43a0ce44c40cb917083733b1c0dc4b9b9bd20e2c6924b7987ae10bc2094b1d88b6508a571c183192d2b16afd941d037d) (ReplayFast.packedGroup 6 0x242c5e58c9f0ae22d0a58acd39161e31845cc86411a6d006669d8e0119422f345a28ad900312c466408bad1b1e364c9ec8d9087f30e0401f828907f238043f8c6f3193d0fe61fc84ff0fe2287e340845b09b2388cbba95fb215a64424a4c36d26650fe61fc8d930de63202068cd970e220342485d5c1056e48647e9818922b206b40d7910f0bca14cc4bc921487f31fc43998681288a388cbba83e707f2004cafd9911156e197476647f18fe21bcc686839b0bc222dc405890b15e11fc669d8e0908b311ac5a24289807e0e0422c828919e61d9405387f1292a33c46688ce319ea5f5c66d47f18eca1bec4f196850da22522144c45919f211643f8828919c6334466d85a11c021ba42ae967118a90a2622c8cf908b200fc3f88ce319a2168466d8cf50aba0a2467788b906ba27d462747f188b233cc01f845919a233e46718cf5165222d43f88cc72f0a28361ae8b031c86313a3f8c86d31d22c0a3a7ce431899131657d8c49098a1642376c2e3116513161958c4888b300fc1c0874f0eca50cc22c84c50fe21d94a4a8bcb1b821bb46fc47f1898a28346ab44c58eca5254a198a1f0fe22c4444484c51b852c466508c9d2fae32323f8cbad1b0632043f88d8e943f3554506cd6d111231c222cc765292a50cc39886fb2c52278cb4286690da2252405384591ad526d6124824d159511665e58b431a7237e422c8c9e929326d428f42c5962a1b0c57440d19b2630641b1839b058a592440180d08f8f30bc3e38c2885cf2d146f985c303ce0b9a3a7c74f19763804489c6c3193d1d3e3a78bae91b730cc5a486bd1bed1f2ea3997ec8e9f00fc3a786871666410c1b1839b04920ac433887cb0d0244ecb1a86af0152115cc5a474f8e9e4d5445b880b0736242c5a286c315e11d3e3438b1b06da09241cd956f12150dbe383871319250a5e5cc859317590a1ebff93f6840b44ec9af40d187360cc41e740b7897e1d3a01fc03f052e33da01fc297040a0e041b7874b007e50cc05b80af1b2902dea1985bf305e1b4436283bd2bae03542588ee7113e147a01fc38106de0a5c01f836311b6244c4a48ca2807f0a5c102836f07021a7c06897f3050e0d8c70180a7038600fc26e85bf2dee06dc0d88897016e0e3c7f88419831245a201fc1c301a21a7c01f81b7035e548cb6386c50da2147c44f84af08323f9c4f6c18922cd10663328eb2807f1a7c39a84b50bca12c47718f4d007e47b444f9309289617e41c78e1d23e2002c58b42878d3e03441b187350b9a5254adc95d7038616fc0db81b10bca12c48f68419135e0a1c1c794311e4d0a1e143823f2fcd25264448beb1c02277471449139b6a2ed46448dad27b236ca46dc53b1b6a2ed464489b11b651c9e7fc818d21b10dbe14b836e8c7f4a7c243889f287d17e670b8e1a86df381cc8c8e0a852f0e04102829701a20dbc46d836f0bf20ef4c1795d70e0a33c41be8cf50c7e1774b2d87268bf30dbc1be84a1189e17e431fc597199517e619586e52b7a229c455885510165fb467895d707260f34b1782ab15790dbe068836f0c7e60bc38283bd2bae0dc4250840b0b2e1b946328c670bf256f2068c69f09b25ef448f943f01a257c444f8911836e575a1b7c36f0c7f165c697436f8942165c205836f16dd102e1ca840a86df0e5c2058c60852f0a5c67c8297040a0e041b7859514190dbe1b790cd0a5f165c69f436f8a5e2f4214bc20507020a5c679836f219a0eb62cb8d3886df3704388837106de1ae4ab58bca86df0dc4bbd8c9e852f08141c0836f052e0eb42ca8cd8875b1c4448883ad269222c43bc863f06fa56f231fc6ef170e4e8457f429786de0a5c31f8911a19a12aa46dc5970b2a33121b7c36f19c6218c458877906fa1c9a431c7111d9e4d221b7c371052e1c441cd836e852f0dc414b88a111b6323214bc66d06e20a5cb0d8597219a34ba3c0c59519b51c9e9d1859719de511466345f9915221842eec6850c3617e42fb82010812177231fc3710cda0a5cb0d88a125761a1c388839b268d14be70292d30b2e37dca228d3e88171b942054493ad8630ba18ccb810d862faa127c88917050816588820519ee380c12783bd2bae0c646ef8c952fd22ce218cc3191c0e0d8c6fe989310c6202c651839531190c666bf8c7b2fd22c8a127cbcf06c6381c4d88ca2840b2c441278ce31b8219b41b88205077a575c6e186e52d8622a4453886110aa124c3448dbf0c3617e4bbf804b0a5d08161b8863f19fe0c646e187271222244c1028bbc8e4f19b4b6188a910da0aac8fb8dbe8c7f1a6438d83f7177114be4a48204892735746998c6e863333fc6b08b9f226a3572127cb11049e33cc1be8493077a575c6788319081a33d4627861b0656553a249c66d06fa33d45c48c4f2d860e74155832b28110c663368cd518961b9450f424f87022c4418c9433292a124c6b58c9f049e37e2249d4330a5e19b4053837119420e542e08bcd0976604218cc4931c021c2c3728c9f30d20caca53863f05960e543f583188ddb1fc464f449386e2029c24986e52b7a22a445388610fda14bc1de95d70dda624c6108c9c8ddb0dc437295bd114e2154354cd691a6631c2297c3710dca56f4454886d0cda14bc35483710dca56f4455880b11522184c498bc9072e0aac1e846a9974235a430d951c8a5f0dc437295bd114213a445387ed0e16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b1a143c37d08fa0a1c372848f115256f4339448f8fb621b4be68c9f092a2d0a143c69106fa32847008b451b260e7424a87cd0fae1dec69d8779110a0a1a23ecdfb1682123c64e40b9815200fc00c83370172591c23e8391139650c415b8b6b06ea474a23ec3bb2c8e0cdc136839128620adc8ea91d3073a0dd45ff40b9870202a401f80192cca1b4c1dd87052bae0df41c889cb06a611f405c83ac89271b94c0743ad856e0cdc2968bcb2b82474a05cc37d0a5a0eb445387ed10aa14bc24986e52fda327c05c8c2c892732847008493185d14be6fc8c9d19d230aa23ec4d913f23f2423e40a9803200fc18d852f0ed2272ca1880a913b21f646ee40a9939650c4054853717022f9c5678beb0bd30de4721453786de5af445b880b1c0e328c5a38379118102a6a1882b70ed233047188bef16c638cc19583792986478c8f9880905ea0d2c3e886b50152637a297c52f003200fc4e5853706de5af49d088b10ef20df42f488fd168914be01f8019139614bc5e845378fb22f2c5dc961b0fba14da2f4d3a1168514de38893490bd114be7048ca5091e2d2218dc31b003219143b483372c8e380c6188ca30d0e14dc29746458636311c1ba83371c66311c1988769072248a2249c32305560e7410183cd30964ff218dc31b07020064249803e8a6f0e841db92328a5b242c5fb832b185d124e1be852d092630b21b7c71106dd124e336882711621de4249452d86fa1bc4296836f0e9e616c6e0452d86fa14b447786450bd114b638886f106fa19b434395a130b622a41c9886d0fb2094c25293410d460a9446a86af09764e1c4b683912d050c6e3b4803f0636006219fc39d07990c6e7028c332b42229c19b84fd1e02493c6e384fd0fda1bc43968ca50e320b0c296888b067e14dc18d452d90aa1fb438c82c3111614b429b92c12a160e745f648ef867e433410083ad193e229c3f698fa904f5f245fb47d9874a0e845bb46a984060e7416183232f6d19ce372873b0cf22d0a2f4c711077f3a1cb5e8b7c816f2ccc60f9799191900fe00c803f0776575c05b8dc5077e381a14dcf2f05350efe6fe8d6f1c062d1c342861b3126216c9af429ba78a10aa05bc03f070200641dd80b7305e50cc12984a526fe4e2436286d30da205e43ec95d70536370c6df83bf16650a6e1ae86a12bae1d2c2f48d6b13b637e47008c9f168602bc206832b123a3644aa788a90c2a18644308df12536080414d8eff03c221cc01945e986ba1d2c05386730dca56f445488a710c221b442a80af0d521a24c498b41193a363cb3098e911ba185441385e88ce70d746fd80af1b261284b10851f1be60f9c35686728fb3006401f80b707224dfa05bc381003200fc1dd95d7016e2ee46e18dbf0dca3234b368dc0877f1b946e0861b327d02de1dd95d7016e0c240bb82b7077e2f2c7008b43193e123e3729914877f029cae09215243214cc298910f241205240438428816f2c041dd95d70e9602dc5e58df91c022d0c05782a7123a1a5c2e282471b2222a447787d110c234e4a738da503c624c46f840b787760df458095d70e961a24ae080b7091e0efc30a86230c3637bc9fb80af1b1d123e1dd95d7179a37ec5a28ca1091e1f6424a40b7ab821a241be80b70dca56f41df88a90c361f4469b8b4130fa2f2205bcbcd1a762d141be80b696030eecaeb8ba11ada35a43728c712cda35aa413d3f71bdd17a669d98931a6d128e9fb85f8892b0e7434894e281730e74994403f8ed2006401f8d6f1b8a128c1668495094a0edcbe38179168e02e470589e51c064d5445a886d06ce18542f48df50c46381a05ccb471c1634f405c80b119460e847fc44959c16371438893db1ade2f3c41388b51c162f3c1d286931f762f3c70182ab10da1f6c5a382b7048e4ed43388eeb10de1254c1c49d9856e47f2251ce0b27b637146b789d9076e094c61883751946382c1d084a31c0527666188e0b1ade1a4c297cbcf1946382c5ac8e02807f00fc29789d90b2a365a4eccb49111e229c42a8ca51c121b94bbf89d91c09223e48e8e08807f00643b48b01007e351c2ca8d83164e16849d08bad076e49fc1d08c80807f2c4444788b10ef200fc599891d1b8500fe588837d111e22c43bc88b510da1a4c01f8287a74619b4b618b45050e37ca447c693111d2c4658d8c71162222c43bc891d1ad92c461d0966f1ad52c061468b010b2e2c3c48e85a696031a4c45092bb111f4d544474a1ba6aa582c6e1490b8662286a447d6511919218e1d2939e8e9f0e8464646458de222cc45888550ef2524c89b85970b2a2ccc5a28b0f164e1c44b1598ea89474d5445987ed116a20a43888693281e4ff415282012bea0a646fe80bd111e103435384a28c17185432243ad875a56842cb8c0c8ae31a7414f403f9c022d0c7018e051ad61c2c37286790c1500661c0803f051200641fc876528661a7c3ad86c531b652546788761072615c46658b07171e35f462a45718d0a2c0c5c48cc70f9a313a1fcc01907f233ac5808ce519ce0de43a743f9803233e400c8cf519e62c0c1bc82b110c622dc40588c1189d00661c08289007e0fe43b29433292a00646468dbf06c62ee44ee8dc080331d9434f875b0d8a636ca4a9433003215c444486e90aba327c64e955115e115c63b29433292a0d8c34f875b0d8a636c815876107262c44b148019162a) (ReplayFast.packedGroup 6 0xb9e0378a0a81a31a4435440b7816e0b9c05b85af266a129205bc0d1183e034461685af01a2332405b98e7116a21b43438b6731ca0aac1ae9585181a0ceebc283ac816f639c45a886d01a202dc1db868717ee0e8419d9341054a561460684c18d021d3219dc5af1992305426184c124ed03462d783750a520cecc8080d0867714a41ba80b70b5e1a1c2ed895f06761a1c312433b991a2ee419d940e8c4b0aaca078c8c8bb714a41ba8ea1191914a61ba859b1d42327c1ba859b1d421d1cc7388b510da166c49a868706ea3a8405b8b770d022bc415886710e9a1abc2618c7081a33a8464840b781a2371c06880b689e3283cba644c181fa570a068cecb01a213047a740d1ad0a16240688cda89830e24b6944a58b12365a251c58d181911f62c48d8287d3163469743ad8b1230621c1cd8f111232721b4cd0f16be38045f58cbd1af238a21b3c61509450cce1c18c3f06d241b479f8d0f203633c2193c6eb064d00fe1c08019007e0eec3b296f68633244c67942f98b1e30c2174c58f1c0d0b9e2c68d3e85930c645c94271a432473c92790791f5a4512125c5310a7244920f2c58f1c15052600c803f019e11f497d81492d0a4cbc327865503ca092c1388e011be230b4198909903ce19141db8e19066e4652138c2c9056254bc17380b1097e3f4c80083db01fe25ec13842e79a76303435e8d348593359c6b68c150d7a35aa125cadb168a2c6c5998b3f16860cc437a86230b4236c20f2ce0911b6381205bc0b71b81052601f80cf06ba11f43c392fb06660eb4252814926f61b8c17c81e50f8e307a0f2c2f905621a4c0f28dc31b7a1c1c6d041e5856219c4349872f0e2216849aa88b511664fe43e8886d0fc620dc42a89b906ce1abc2609817024607942788df313be0b9c0f385db283e189416482e904ca0fa412587730a52578a0a4c333094a0eb40a485931a5d05263889895029215c62c98d3a894b0eb46b38d6d182a35640f395650662048c91e964b05d10eb660c8d831aaa364c6c685a1143622cc3f180d319010cce56d8b4516362c9c59986f70e0e157419885a129b6286a17cce01185a370438381498aba559c96040cf8702006401f847d019e05241d681c12dea06bc0d89305094a094ca2c86cd2592193c19982f8894b0cdc15b84a50d060a141e583c924a9129615b8337118214b46ed95c1074a47521d6c381003200fc067814902f202bc45c81c10b7a16fcb7a81b1260a0eb4b418d9721da01d487f43adaece5774c134149b04a22e43a48393110a1dec1b787190759033e01f8381003211f406781c30382052498284a5035e5bd41a8834b06ba0cdc1b78719121623bc19b835d15de2304296868707a62024401886d25765944578867106ce47dc35786150c4615c4bbb9343193515c62b89045093631d2485c2b71bb60a12252c1c102925bd40d793050e7e1cf425248e3a48a3f8c82e88e322351296152835106960d7419b836f0e32123c14c85712d0e5fac25288ef8a5a1a0e860818d1fc112963188337118214b4158861715e20e849184285a20242c20a4c5bf0b7a07040e1873f0e7a0d7439b88ef050a54bcb89802708be0dbc0a48485158a0f9c1c980132dbe1a0cb0e42858e6e242c57787070e32376c4d084a5076e5f1c09594cd2cea4e0419b81490a5a5fec0df8e4d2fb60a1484d808927560e847128ad718bd242e6ad83db22ae06247e748ef8b7e07040e1873711de54bcb89802708be0dbc0a48485158a0f9c1c983b700265b7c3419347116e202c44ad5c1079e225470048fda182061c8b148ef8b7a070439b88ef1b4604ac36d84a5264257043828e0111821c644fa8b7c91df356c46082b12b820edc19b852d21360e8457848c5a2c606247f048c19ad616846e048958e0e0cc4195871916c90f6e15b86332255033e1c0801908fa00fc0578737066e13f444a817906960d4446081c3038216fcb7a81af035a4c14067929f267e0ccebe882a2819f16fc2de80cf0e7e1cf46cb85230a4213d4a4283db0cce1a7419997cf2eee5d7411f934321d90cce14c96872fd634b477a830b080610b412e88c524924464199923e84bb097486d8fdc918b23147b7907f202242f4471c473127123160c68f5b1fb623147c448d598221af46a448c1adea14da44ac8852f8e129405781c10b7a04ac9c08d96910b13f419b82b707c614dcafd85bf104f345c8ed447d803200fc23e8b6d0032209c01f4863891e0aac1538b42904f06c4b8a472d8e321cb23eec00b16251f5e1538b3688fb0e0400c847d007d1e1e7048ca50f0e365a322cac717962d9c5e686bd178d123eae08bca88fb11f4247952f139619123e6c1b3096911f64e5869b0e6e11f481586458a6e1cb41b786448ef70dd41bc8ae115be238c59f46458a5a1914c27874f86ea2b6a396cac716ee2f2cbcc8b668e335af445b880b074a3ff41e88863055638041988ade8c8b5af445b880b074a14b444a83cd2b822d0a29bc2b7066e0f8c27e8fc3031206348a690a703824c12297c0af1b2d123e34084d91c465d0444f95fb322111f634d868109b22adc98595fb2bb900fe00c803f01520eecaeb89cb08fa123c5e744938c360cac1ce8dc8891f380c7038ca31bfa1d4c5a3447d803200fc1c080a907765bdc4e595d70e9602bc143433f86560cfa143c28716ee2f345e58bc90926)) (q (ReplayFast.packedGroup 6 0xd7417441e98d0213c42f241d98eca1c7427986fb0aa225e42f2941306664b22076c44509d502e605c80b70e3a0cdc07683bb036206d40ec8765052e368cc2385510d960c241c492c905c21a04617893303d10c261b18c02852f07643b28dd9016e03b40da83bb01721c7439a84f30df65b4473e8551084a05b42e694550a4e0a5c0218c2c852f1becbc288b91de5076607681b5017202dc0a4c71d0e9604440ec40ed866e02dcc1f871d2bae1d8c0a487652b5e0fec6ec82150612368cc2384f9035a06cc4c380ed253e0a5a184c149016e1d941fd8dd90e3a1d8c32b864f0e6a13cc37d855f061206b44c380ed257215fc94f833380860b6a184c7350e3a1d8c32b86fb0abe13cc7698526829302dcaeb80b90e9605240ecd9031831052638e8111063e1dc42de8148817302dcc1f80b907260eec0d881b5066e048c3b281d906ea0ba629695af079e217c7868131111a0aac67941d981720eec0d881b502461d946ec80b7066e1c7439a84f30df65b442a88e7d2b4e10942e6855f0712076216dcfef1bcd07661ba852d2011048e19b80b70e3a1d2c1c683750222368c4cb82e1015e0fa2088d3830ee102e605b871d0ec61974aeb983f066e044405c87652b5e0fec6ec8215024606b418f81b3130e03b41ab929f03b2010c0a482978a5a0a5a0eccfef17a9048e05b95d707f63764c1f95af0e3a1d8c32b873509f205b44bc94152b4e1614b748d991aa65b448288ed315523cec30081d905b6387c72e8ac906621f741ba8fd508de487a05cc111016e1c743b1865d2bae602c2df85bd017206b418f835b02924c749928dd3095502e638e980b0b7a1d8c32d864f2bae02e2088c1110eca0e2409142979c9a3d5c14b41239bb202dcc1f83fb2b5e0cdc38e82e9035a0c7c076837502450ba638e95d709f205b42c28d990e3a1d8c32b873509e65b442a88d0702da111c6a94111866e02dc38e87630cb6193caeb983f0e96602c199838d0b7a02e40d6831f02920444170d15b030e42da0a4c4f3143a1482088d90306620b8205cc54f09f24e0c98684aa816f02e40a480b7022212f400c4111816e0524088892718590b969bd84e481730b9405c41e986562fd20a4c47d016e05242d782e90676571439f873d02220eb418481e90d52173a19dc33b08fb052408884a286770ba40a48111067510ae9348535224d03b607a80ed039e057c0df42f997e6305a172c11105f1048e80484d107924312088c0b705ca0444091833708fa10ac00c937b0d8a616223ec0b702460cdc08880b90857249c2d79433292a06c40d783fb2dee085470095af0662350c8f18d252b7d0ba62ed8148824705242d7811105ca02dc39a97e3036206bcae282e707f6575c09182e90d020c24252835113365f3c76b821513a616bc296842b0b1211f42cc8d54894b0e24091442ba0b648bc8858f0c861363540d895d707f60b9c9c093c30a4260bc3b1821507fe19741c4817903fe078487f42e98222635405b81490b5e06c4ae2980b0d8a1b442fd4123816e04443c681490b5e5f8c0d895d72b8a0b941ba82e92f0a368c2159225243a488c88890b7094a361c0918d891b0a31fc37583152fc90ba60a485af2b8a5f8c1ba82e9244a16c49114111816e0444184832fa1c60062184c0b702220cdc17285af124e5714197830907761812184c92706121816700838d06625a146c3924c865f249c1ba832e8bf7148c4cb432f8bf63802088c111029107a61dd8388829302dc1c087650171044605b81e907760e240f481b5036e02dc3ab85af2b8a0cdc17283750e6a0cbc6d183e102ca504c0e7812b029203d40889765090d0cbe0f481b5016e0eec1de85af2b8a0cdc17283750bb65e143028491065e11f2302c3750a5a489491190b7094a56fc6c3812319b260ec6c445db8b5e1dc20f4c5af2b8a0cdc17280b70d5207a41c886810e7a173c2ed80f5039e057c56245db8b5e14b430245cf8e6a26ec9e185292d8e1d8c0df865b01da1d9a0f4c5af2b8a0cdc1728375016e1b340f486a10a5a56bc2ed91d283d316bc35480b72bae0cdc1ba85cf02be073c07a80fb30ee07a22e7c0b70ec61b3c17283370b5e1aa44cb86810e6a06fc2e780d50c49173e2d7852d0b9d1b362d78f328d530c7c0b28e73037d0ba619882e88c8b430c8b281831fc918162c490931fbe45840c190be8b9f368cbf195c506ea05244cb86810c0a4022215c3230662281a0f4d5c52b5e176c26841498b9e17347788e991e2e10ac0f481488c4b57141ba95af0bb61344302d6df2e25176e2ed8d87055641ca2edd2230792494a2afc16528a914a60af95fe89a342a47e28183229d0c6e4dd96270a410b9605b831b05ca0e0400c8765097b0eecc2c87610d8a213a20acd39097a35aa1f4c3230662321a172c3e9016e0c6c19b83750b1a3d3c7f78d3b18c214b405386eb2586158416188931df23bec48387e109de0b94090857e865f0cdc2d781952b5e10540db81b5094a47bc912926920c2001c1979126894b0cdc29692230a66444220ac3370a5a487420a9222865f0cbc191832d0abe038c26844158ac2315c5e6431b882a02e20a4c3230662324a067c2ab0c0902de06780b703ca0c6a067c0b706360be405b831b019e166c31340cf816e0c6c1ba8ea10b1e328a05bc0b707f2033c0a492dd036221ea068c71701a1) (q (ReplayFast.packedGroup 6 0x16dc36e47e1ab1a3dac10747d9ab820b6a3e3c38f1d660b34be38e408f0f1c04c0946cfa0760c3c3674767aeca5bb23b1d90f1ed6096a3a6c9690a4505be0b795d306791d2687d8a3f06562922396d1c7208244c2322d6850c891bde93585b724cd1bd67008d87313d1b768b68ff50306434a131c2631ee2062484546cd9d76063473b46a9887e10f474646458df64beca3e463581f621a22edce5f14e5173e04389c283af075c9a281fe8ae325d41ad4537961a05e401945278e0e58f439544e58a6e4aa2172c2210c69002619b800885bb1a04bba40b78ae2364a04dc2dd196d00262e7809b016e00240e082e51b461394b7a852d0cc5139605b809b0b9e00240e082e51b46176a172d6850df64d749f7856d025617046d3947e8013026c05b8009092214ac0ca8527035a63540d796f50a5a1b72004c527035a02dc272984702ee026cb7a81af0b9e002429581950a5a0b9432244e5813602dc29396f5035e06b42e780090a560654b4284e50a5a191692790c3223a417c7f29247110e126c04780e530bd149e05b809b0b9e00241738dd907f6149c36680f52d9e050456245278136173c05b80090a4e611c0da81770d9a4deca974527ad0a54bc322400987f61ccc2958195063e368cc6a816507c21aa437d812b264606dc293802d04260022371c5b5248d1b768618fe5223a275c82f46a9b1aa1aa22edc52d0bb6430a367c31523790b86170818b031e4222366c09b0c8b14b43224663a18606347f245db830e4592138c9551a99002600482711e4614b48b285db20bd18963128191031e3dfa302c6050316063c84a46259fe206348674605a2d2061c86745fb88fe55f22e7c3910b9d176e24d955b0f2e2004b5545cf83d2026c296922888bf117c788911f062246fa2a9d27f24fa16d493c453f8b3a35b229bc6a72565123e247920e8a4f173438f855e89d72bd45848acd0d2a2d52268cd2523fa46cc13d9052894b1674a7c448fa412414c9008e6f22b11216116903888bf3c44187830d21f9105e85c818d1fad101e2798a170a3e62642a74131826242da1fac3d7085e5b2420943db82ee5302164c2c917dd0eae816877687530eac1d48c5b17061bcc5ca41f1a0fe428418a90b8827713cc2a940b98a9e154438f8424813702e405b809b063e368c09d876f09e616f40bb81f10a9d04ee05c876f02760e4c05c809b063e02dc6d185bd0a9e048c38f84f302ee147c99281c302ca3a2c382835d071230241ed93410a6e28049a388b7101622541e8425d95b2380209dc35d01360c7c05b85bd0a9e048c38f8da309e605dc28f932531aa06fc06a81c302ca3a2c38280b918121cb429b40f38b6a04ba04dc0b90ede026c05c8769117202dc9ae81c30b7a16fc079813b2d36637209dc3371c4614b409d818b0322063c844957b1edd04ee17090b72af604c60c68fd481e70cdc04d80b90ed222e405b935d0b7a16fc098969b0a9e06b40d9813b0316063c80590892122423424d80f282770cdc29682e082630cdc05c8769013616f42df81310316063c09d852d211105de36286cb0aa104ee0d681b1016e4d740e18ac5094904c619b80b726ba16f42df852d094a5bd4170409b8b7a02dc0bb80b90ed24d7409d81c30b7e16bc19b809b0a5a0d3c05b854f0842124429595fb07122b1405a80bb098239ac01484670262085c20383f481370cdc09d852d069e16fc2de813b01721da439f81770a5a57ec05b85af03864d742a7833711fa06fc5b080b70a560e2405a949b017639ac1db809b08ce12140989325262e0974203c1872142404413a848e84bb457c817849b07e905de09d833707c604ec0da852d016e0cdc12e909b01721da49ae81c3071202ec26082b702ed0fd68af8c7d22c242240758159080d097619b813b04ba0f8e296834f869e06240c38f6e869f3e740c6908884bb02dc19b81b501721da49ae873f0e7a04ec5b081c3038216f42df8389016a526c05d802b08be0d6c24286dd263a110cb138e8b264a101434e97f90a5a426c0bbc1310fb20f8a09dc0b90ed216f405b81ad0a9e04ec20b841d0b7e06bc2f296f52eea532420084210e7a3b9402a81c303820e240bb8351069e05e4019825d2eee3b240f0425d866e0ba405b854f0c0214b4712825d0d062b5c69580f711c504ee05c87690e7a06b405b98972dea16f42a781c3038216fc1c4817702f204ec1fa44bd8092198a1fac0b7312e129209dc0552afa110c1ec8e8b264a10141fa862f0275129624383370a5a389456b8d22894732042ca8ca283e31da428f88b92ece032209dc1f1027511f673085891b210be62a1853e81e70be45f98e9e81db03cc07643098e4a4c4a174c30905d24a9c21d928684d709ac30383b4875b133c184c43d06110d5e10b82150052020406d4123a706048a076c4a901d90cee24d849720950c2621b843f251d0ba621c844125150a5e1d0871327c259420f4c37d27b9076655b84aa82932e3c5d8888916f904fe30d862317b104be21e82fe82474c3c09782c7027d02e605b983f0e3a02e4b859665036e06d409181490eca07a40ec98470aa21b2c1c492c883b307a427993bd0aa24ae41ae804316d22ff461d8e0110fa30120a4c123016e02e4b8581b50291048e05b80b92e1606c419b81b5036e0e4c38e9665307e048c3b281d9308e154436581e92592) (ReplayFast.packedGroup 6 0x48242198a6f216a2ce41fc9787168213fc82993670aca1274008994710750fe607e92190b5e16ec90a9209086629bc85a8b390266153c29991590216205403c87ad100216ac543874b07f219825a0c10f035e549259cc1952e5929be2998a6f034a063482995fb1fa517ee27f92150a124804b5685c10a9e5e1c2fd9159165306247e94a6f8a1642721edca6f02be04848878559243216c42998d8b07b60e045444b239636416c9218499247d2c6e58d9057092e416258dc49b1db5285e50b8fb4912322448134b17848e0aa436c44dd81361d9445785c10da24f0c0b284dd025600bc32241db8d364db4333936903b517de38b86ad0bed2c56100820326da38a2589c203054e091cbdb4b1194ba080c51d4b018a16159257dc5390a6244fa197c32f15152bbe27f97208ad7068c18a856b2db5185e158861695c31a44101980c95b7185430d97e71939183648493e48b73111430643af88a216e42c242678cf20ebca45826695af0144a0d4ac989e61bec49d4ac3897238dc257498b872e439c76347e5877600244c583808bbf0dccbcb87e50bbd240e45d890316d9262e38e898a957f0e1c0044a738fa221b45394aa98d0a44ca546c76528652a2e1fc80a894170ac45874a0786623c6a140c39f050118f6372870730b50dde19183770de2503c1e6863d2cae2012401c3a326f912fe1b2824d276213a44018397311910ae177831e882b105426484c31a250ebe33c873a8617282c5038ab483ff0e84511409b8df616f43a283af070e0024b4293ef0aee15e42b685af2a5e16ec59d81c50856020406f955301de41ec72481ff00b20c2c28c84030192198c77a802f26c6255475e814d208e2b8c04d93cc88571bec2de8745075e0e1c00487412d0a4fbc2bc856d1676071404080ef20f607fc2f2842b062e029c69c442b9d2a468458943af8b7a5a14a97856d0b5e00640be86fb0b7a1d04b428579075e10ac2dd81c501de179425f8a8b1a7112fe05384be88572d0c0538b48875f15b42d780190b7a4fbc2ac842b075e2d0a215c56d0b5e00645468e010d0e10aa546c56d0b5e00640be85bd2d0a1c1c5458d3931de29c2545c0b1151510ae54b8cf50856370a545cfaf030e16ec71d8f7e875f289c5818b45167e0ebca484a7391d219ee0f1867a87f300245b683f8949357ec32c4a1d807e02a250cc1651431286e5a881c51433057c1ed497b8b5e00fa32cd44509b2116c43884b50bca4c3432c865d12f6374a363c6c70dae148a09fc13f0d5a2f843118be2827f2f7409f8bda893f039424c849e942f14d4299923e925b24b467c4a07940e3812505ca071516169454a4a078b4a370218bc3172e61280617d955693f325b4b31803293eb0e6c76749d79a1e2e4c4eb8c5893bf2dcc2058bb28aab091432e86650aaa09fa4ecc70d2a11275e2498cf08fbb0e1c4f842c5858a2bea005c00b157e1f724e9cd030656314a4e5c2ab158526f61c3979f0e8526ee3838d928e874bac4818742885736bc5a2424f976e093c5ca424b9776092c21549b99af60aac5d4488d89e660ca18bc3171119075e37293708027004c0eb476780261d9a17cc01305f1157e009855e8a53004c29449a780265152178c01305e1268600990869337004c6e8499580263aba4bdc0131d9925d60098c1a92bf004c61e494b80263cb20b3c01302cd077e00981de927b004c4de4929802624a249dc013129524be009892e8bdf004c2f740a38026028a49cc013271524d60099764922f004c48b492b80265b7a492c0132dd9244e009968e9217004ca824909802657f2483c0132c0123be009952888f3004c23c46678026199a370c0130dc1238e32f8c9e86330c64700457185f60b342b846c18d3e3d1229ec6c10a791cae82a903f0622408a29bd6830a6d1ca63948a190e55225e495881529d921ee455880b10f522561be9638911b35642d28a7886330c64702488599ae2ea46548c7a90fb5554a2f47cb8f961b5243dd81919491c26155833e8dab1c2436a4715813a073236dcc712cb2327225fc17d097e33e44969176897f34fc25f8d708dab1a14c3646c9b206321a32fc32b1c01195e3838711151919462cd93a68b9b11cc2e6409b8642026a05fc68b017d18dea218924869b0d441a643df8a660f7a002c005134d14f638a853c8b9b03a449c45cb81ca24ea2c4c67f13290cceb429084817f0e5c9954013817e162400983e70cbe194436485cb2592569cae2848d0665172e05f89790b12004c1f38d05134502fe2c486d50db637642e585cd07f618dc32b80bf09e254bc7a38f410b6e21ea32bc01307ce195c2e68d05127a57544c397132bf641dc44b45898b12004c1f38d050b7e16ec43e4589802616242de85bb110a24222c4c6d50b9619442e686c90db6238cb49952f0c622234728818d03123a3cbc38eb8817f172c2e680bf0b1a1624477488d8daa1b6c00983e71a0a2234483850911292426c3289078b9a172c07b8d3891f715b425548ef8b961734693489588da3cf243ec6d50db6004c43e889491c71b5436d84aa90f7004c47d887b1735236e04498be91831864484487b90f63d0244ad865111b172c2e68d290b9617346cf488588da3d0a43ec5091e9121ee2378e508b3b166c2ce8992909f1434092483780ea01bc27640bf9bd20e2c05f46dd804201c4096419d833a)))) (q (q (ReplayFast.packedGroup 6 0x51fc22184f3278a191420786d30e66101c1ae873f079e0324bba80f51435103e54d8a971526644c44143cf839215042b48705079e3824c778b44879f07242a0856901364d74a72854f08121bec27986d30e66101c2488705081e644c9a488b5116e218440586d5079e0cac36d456983924d742a3d4e52705150638e89e2881f103c619867d0df632941cf83752a660b8c403440f881e2eba289cc6b0de6333a03bc92b00ed13361cf839514d5123e15b800c885722f49b69501059e51ea207c38729410f6ea58952d0e3a24221e2c60d0a8e535a192ca29153e0c945338a572fd237a2192c325154637a454f83791c86295a192ca9f064a2a841e28a37077260d46f495d714ae29146288a9c878b0de454f867105620f141c98a5707b62a7434c871b162e0fe66f48809067d0f6e54f86411bd10f1654f95d7153a37a42498a56864b2a7c1588739044e0adc3b8800c844f1dc49ca414582be06d4a72814505a20c1210dc6c5210504f61c085d6826f0bdcb43400d801a10aa079d5f92ab5010617786e0801b48641e2910f0a26010490a816d001a414c02780ef002e2664045920f2412113429c92012ae6203442385fa801b010490a816d078a443c289800d01e614ac29c9209133203f4ad4838081e702f40798041242a065409b8451089a111c247413781e6456402092150a2604dca5f8b28826f03cc1e2910f22b2042c0ca800d00aa01bc904849d026e1ea431795cd23c504de3ca88212e0613343fa8fd3241e150490040f3808248540b683c5221e144c00681af20a603cc907849b026e42d4bc3958709fe0fe42d99201070210dc295856f0b9a5b2c7e9920900aa5b3a09bc1af20a603cc907849b1e4606c48fe8041242a05b41e2910f0a26065400681510206393c9048055088e2664a5f8fd32e061e4c3ce87a7027204dc29591e30afa554c27f832481e706c48fe81af20a6010490a816d078a443c28980fd08a2250404591b3053209ec4824041878a443c0ca800d0a66086c8ac81af0362414c079816502d642d444380410f52483c3ca813d1fa60f6c2d5900c827b42d48fe910f0a26065404780e1123615ac13691b30fc20022079c00d1bb20b9c10d9159078a443c29981550092144c207813d039e5b3cbc383e101be3f4c27f920f006a03ca10dc3c5221e0654006821b241e00341f085a8843714cc2da8568827b01ac0d883c5221e14cc0aa8195001a103c10d8f9f027a1eb442283e1228202ca10dc40f0ab20f140068875231a089c10d921b2366014c347920f0b6a0e04135854e881f06c48fe81af20a60f1488785330ab2144c00690b50206010490780fd081e022c4a08ad723660a6413d89148c5f0f148878153032a04e429c92188bf70654b559209092e48622a0c00d137d144e00683fa881f42d421684510896111490a9201241205641eb849d0a62103c40e879b109e129e16c8008878b00340af842b039e0f140d680f50d6905860af8160885700340e443c58a2610ac8f984a723c639b41e245139dda23348ac810d02be003418f82fb29625a2c0e783e1032a06cc489921901ea483c829920912aa3f4c2d9847308622b72253c15f001a614a23ad4e102eb27d45d7400d88ea4854006910f094e15b40ba81ad2d5a3a920bac475242a003488781752b6245620bac475242a16ec9079219001a443c25385452412125c21885730ada14ac0b185132d5629e44238871101a479c0ba451382e200348878475242a129c2a085470ada3bb428996070dc20bec97285a8894f0034887878d22b2129c2d4c1872169129e006968b221d11d6006910f08ea42d4b4585590b8200348878475216a23348ac8189063e5ab47e982fb09e6372c28f449f88a6342223ac18722b20034008910e87f3119c23984a682eb5c342009200822b006405494f70011004608a81ad2961003600885c102ea42d40b2800d22b2004490785af243206247e980f507f2482424f84750a5616a48ac90530b5a1d2c54581c48b53025479885192d2d127e907849b2bf6414a23ac19b02165aac42388490f4e20c43ca813900d20184b6a84cf20a6119ca9143f98336042c21884970a725aac42388490f4e20c424f813920a60184b94952282eb003475140c5a5f65a6a006c011001a480406290b52b0e1702062c18d2dea3f4a006c3e708ea403423a90b5001a57ec1fc400d8022483c2d48175086e16bc8298f23099e20bc41588130f1e0fb400680c5034a48622d4c4912e12414c24d921888eb4864bc384ff0022483c0ba84370b5e2d048298f23034a126cb7c417588ce11bc25340118b5e03f42dd9219242a055429981752402142421c8a6f1d1242d48ac8b3926ce00444d9846708ea129ebe18fd282eb05d485a818722b216ac1fcc18d1fa505d61fc83d90b76485490c80fd026616bc0b28e8b02ea2d04600972b22b217ec38f8e8927061104b4d862f243505d607e9219167205941fc83d90b76485429981330b5e3bb482984a722b2042c04980790f4a1eb40e2818b031200243d7880123e63f4c17d81750b520bbc42c83410922101c00c44a787f203f40b28e8b04320f6402a85bb242a48647769787021e635427f85ab1fa600d407083df0882486c71395e12df634b425380a30066260c0f0830306a206022d5c47f2f850fe690c85bb242a14cc0aa80fd0b5e) (ReplayFast.packedGroup 6 0x294c09f86311336077c90b85b1242509f636298db0e3a0e02122c031017a1a7c48f8085017e09b415b86c531b60cac155839d001a1d5cae691d4817f00c4042869f017a1a0439a845b0cce091415d88af2d8e61443b2839304fa0b5c1bc80be85af5fa45c583792fd20cac15883cd1012201c3e8885511d22374c5881e3171a24c45c3427dad8e0e4c05e88af0eca614434f82bb010a1cd4018832b056e1a0422d8667048a09f4a798abc84fb0cac340845b0cce0aac05f835d2f0a0d8c5828aff0ac6611c121c3fb297a477205fc49305561a2c195824513620f3467888090fb621b42aa827d09760804a6e86b0810b00c434f80bf057661440428b09159a072e1b1862e810b19c405e80bf30a20974b6383930d3e0aec04286810e6a116c333824500620de40e584ad1722033c36c8808839712b467840bf810a02f4340845b00621b1438d98db16aa37a415889270eae129c6178379095a33c44948387056e15045f14085810a02f41ae82d6810b02f434f891f0d021cd422d8667293617cc0188085017e2b34c1f80d504864b8a05fc5f304da0aac1ce8203056e622427583bb23510216042800905f619c434285f308b602f401882b1017e2f34c1f80d509825eac97184bb088a102444f86af0ad621fc681933b0bed02fe24a87d5019d0216256803180626144c1f80d50d8a1c1438d8c9f010a02fc0e58cb315ea0ac41b086850ce2092412d8c692f565e6c26b84bb0812227c357856b10fe32b499d89aa84b742acb06958483971a7c01883bd30a21c6c64f80bf0e62021438281cb0ce20ce412d858d18c9096e01898510e3660fc34f80bd0e6a0354bd5845b0d025e6c4d08243913e12320e5c69f006260fc1de98510e36327c05e80bf0e621c1406a8af3067219bc2888ae92f36227c30040bf806202f40049835189d02162be8031993e190405e876519321d1c05e80bf0486287c34f891f2b9a02f400480bf04860bec0e5869f0d021cd422d8667123e526c17a83872bba12346db84d7113e4b34c87825b0ec600c40968405010a4b1a17ac0bd05af1a04ace800884ff136431f424384860022126c63123ba185c9254243817a1a04b1483692f0a0d7434f873508b6199c0e59889017e247c1c3949b056e3ee424684bb113e0ffc9668631321e327c053824d07265b1c36893c3131e0bd4121424d8a2260445bb41cbabae0e4c38d869f193e2bc45bb97f51012072a0efca4d1cf21c2c47540bf8d3e02f4340873508b6199c68a80bd0d3e247c39a80bf02231a044ca40bf817e02f49f1876506d25c2c1c9869f1cfe1c74340873508b6199c122978509e62b2437d848d07fe04440218c551c0232c465586490dce1ab4203869116f904460ef938105de0b5a05fc0bd27c61d9434f8e7f08b602fca0984b9097610245bb847d05563284088838319e1044630d86d510b61ac205fc1b72e1502f605f80bd0ad204446858cb91c022d6ca189632822315a405e8111171e315470086e506565f7c5834111817a044464f84bf1c0104465e580bd8bba02f434f824d007e1c749c781b502210936b85803e817f50cc1de827e817b1a7c29d80bf017a06543a5845728660ef43b8824d320616bc1ca82cb1b25115e34f853b017e115c05ec2ab0179115e22b8393032a1d2c3148641924e4f8c01f46298ee2640c2d78b7305962eca22bc74b2e165bdcc8189df17550b2e16583650cda1b94205986929061fac449977f0c52225a13fc7712e1625ea126c74b2dee640cb638705017e19b429d87310d3e1b24126833916e509365b98879190902f61b2866d0e621a2c126839704fe1cec35b86b913163b1c05e87fb10da21bcc1c845726a109fe126868b0e6222a445087db10da13a413f98390d7e02f425d97d2817f177405f803e8c5f27ac42f80ce8c1b0bec4c186e086d3013c02a8f4b2f3620da05fc69f271e60fc29d856928620adcb8583930e960d8c1c78771320602fc2f9868506d2186c8f8887d23a60cac1028af6817f183405f8be5311e2ed2306ccb5311e322205fd40b13622c543fd87db017d17ee12e848e8a7714ec2eec5af0e05175e38b82ab115a2b8499d86431ac916aeb16885b11f116a636c8cf08a7715f42b4853b19ea2e246788493189d14ee2b4853b292a1dc450e988f0f0114ee2b48cfd0afa275c29d8ce1311e00fa2bed83f007d0ce62ee933b10fe035419c91f7048a641a2b5c67f30050ce62e286850c36177442e933b067221fc22b93308ad31a7c1dd96f71cfe25ec3b84547a78612aa2a0c39d23c9103e2a7817709e6626ca3f42699572072455a8a31081e2aac37c82b10ce2292c19886eb04d2546c5429447288a4fdc5478a7d0c2a1c2c344964484d32ad45188a750162292c375840f155619f437c82b10ce20dd42a081e3268618542a382690c8e590c53045478f9e0b8c530454181620cc4158837504ca1f4440483d2881f292c35e8ab8880f1fec3fc886110aa597a1e7c3cf080e072437d935d0a82151c7028a95074e22e41ae8e010cfa1c7c18c8c9f1bf222ec9b786ed1859101e20381c901364d74a72854e880f07241e786fb01361504a3f8df107ce0324bc2835d1c02327c18c832b16da2d0c6d58c2c879f1bec0e4809b26ba51fca72854f278a110c1e797851172100a1e7c1c90a8215a438f809b26ba53942a784090df6)) (q (ReplayFast.packedGroup 6 0xb9c2d7828904860e1c125837911c103560048045009e015418084b1019e008c2d78289070e5b4c3a1407586460024022804f00aa0c0425880cf00a2035403a85af0512090c1c3824b06f223fa03ac32301aa285406782f504fa060403a40d593b64d5445a8829009e015402883010b42224400482fb008a12c4067806f00e601d42d7828904860e1c83a976726f214d415e82791416035203ac0cf05ea01c403a827d0b060522121c045019e01c403a809b0b01011606782f50672011405488ca808b090cadc80cf05ea0ce44ed804f00aa0c0425888c3133e0a244a280451352124c486424385ea232c0678339009e015418084b100de01cc1448045297a0af412180d516362784195895082930c0402a804f00a2130c0a48890830316bc0278055060212c406782f505ae273c2cc89ac82bb013c02a830109622694028889105ea233c06780532b720574502895b23920c541019273077a2482067c2f511960b9c56b85bd00de0b9c138807300e2007c06786dd016a60fc15e80751d220c040108f2912de06045718e0112b622244db427185ce2b5c138896f0b7a0154180804f096225544d486f3128909c61738ad70b7a033c36e80550602013c258800900e60b34a5e8305070e09c219cc58f13c90c06038806f039e0c042dd8ad6860301c403781c506720c04038806f039e00242d7971500310ce619189db067216bc180807100de0154028807300ea59d42dd85bf0a9e2f0c05480450572235c006433993ca163c4ea432385ea232a180c30100e201bc716430180e201bc02a805105ce16bc2dd85bf0a9e0cbc0e2415d939a05744d242f580e201bcb9142d78b3a09f2148c3bb051109f61c08324848b4ac499e92a08487235c47982a7124101161dc804517be24e20efc94d122a080c4e440c181820ec439541db855624520aec40d1409052644e929481ab015402780c5818a4812067c56d15ad005e067950108aa4db411a871f0d36607406a93bd02c6022c00b84b12f5a033447a401781aa4ef40b195012ef21c7c34d981d08aa4db411a808b09b6005ca7f960507e61bfc23084630dc22424306803305a622f206ad50109e65de427984fb0d9654049b6871f0d36607406a84af29326484329896d03aa17c460340d58dae1b2ca80936d0d36301c507845b0cfe12e4333829103b5033ea80845526da08d438f869b303a623ca1f857529fe334c4c6808b095e12c4c908653019a23d4ac686cb0be103168278499241502fe1958323185d021604280310cbe021405e8e01017e033c22d86810d3e247c39a8667293612341ff83e7168637c4062867502b9031606280851c0200c46798df92c66575c1de8862818b05bc55f80bc817f05bc06780bd018a2afc05f40c58d3e50fc3b280c51c4502fe0428e0100620cac0b7835d0e1a02fcb85983f0726052412183cd100e201442a87f71422502c66e40bf817a033c34f891f010a00c40ef985101aa5eac38d80be83bf15ec37a8e0106560adc12195cd23b905be17a80ce81ef1d949a940cf817a03dc16b835d019e1d941b540cf810a03dc16b80cf0776545a067c031010a03dc16b8e0106560adc13e824507020de45658b37019e05bc78240f784fa02f4c288a8d0e3603dc9d781de85af09f405e8245010a00c416b8e01056e0cac004803f0b5e0f4c40487d106020e1cc2491d286032e3c58392e719950b5e0188395048a021470089b50656375213ec245010a00c434f873527c65c2cc1f871d1cfe0e4c700832b12660b5c4da827d1ba90b5e042869f1cfe33ca13ec32b2c660d7c5658b2b15be2c945a982fb121613cc2154245848a50cc4314245817a0a943b280f710c5090e7008149054e2c1c4448b2a81ef0ef406a8ed711b6619a065c7d7177d021607b80bd01964f8c3b283692e161a7c38e80850e6a0024126898512163d3a07bc0bd01964f8c3b283690d3e5c2c0428de90716362c5648009130a0932067c32b0ac2090a065c24504fa1a7c2f280bd0196575c1de94950eca0e4c38d80a7010a00c41c080f705f64b241ae95c10a2e1a2c067880910da5fd4ac28b0e81ef0adcae080f70b6e16c4905427d9222032a122c0bd010a032ca4a876501fa13b44e385b88197021405e869f01960ef406a8a8d03be4ebc6c041df81aa0ef4c33975d1dc503de19b852d23b9032e0538085017a00c416b87650702032c329846103be37641fd84271dc6085431c94bd2f5a06cc0db8ee9039e5b1c26481650d8a1b4469794c70ab6601407b824483bf02f43b2808509e1032e05e808505ae1d9405380310d3e1cd40ef83392d8e1b1410d83830caa1cfc33e827d09e212d406581b307f657340e7821502ca117c18090688707077c1c082b70cce62246ec83fb09e21f347729803297a3ba426480f71a4257049094339817a021416b87650d3e093216bc0bd0d3e1d6c3b086c50e82194c01f85af049909f6b3283bb195d093627895ca848b0adc957929d24262bec52641df913e2b0a05fc4d708b60ef406a84c114a601f40df83fb130d021605e80bf0d8a636c34f891f010a0fec15f4085817a1a7c340873508b6199c0428031017e1c7438d86c531b60914053827d03be1d043ab88f106560934786425191760022126c45b01aa4b8c128829930e61aecb46824c83bf1b14340845b04360ecc1f383ff113e) (q (ReplayFast.packedGroup 6 0x52e0a394d7029a052c4a385230a4200bc04394c486eb0ea431e436b8562123a163c09b058d048e18f8122866b026c2bf42bb9396123a0b3c173068e0e643c240f7874e178495e953281a32bb43618b2c80a72c9c6c98d9100a60e0c66d405385762eb40298d97066a364c0298d970e0e0aec5d696bd116a1f4407b82fb01a22c9c97397671a45014e6c980f7059a0bec068873706d636540298d830e3a059c48394bd12310dae07b82bb06d607243b289bc81ef034460c80090762365c1d18d9506ea364c19881c901ee348c59380b1066e54bc7ea43a39b26002453f82bb175a0e8c60c83312f0636421d8c9bb05762eb460c837507d23ff2068c2bb175a0d740688d97076230646c9870706623ff21d8c0d11b2e0aec5d68387066b36549d08b2681a30cd4068838706db00240e4433581a2265a153c863091d03466c982bb175a03441dd8a7f19020cac1538d95066a200c59342a785762eb41c3876518322c9c16185df25f63632068c35d05762eb415380d11b290a9e0298d832e1635546c895d70d2e0aac8998d8e81a30aec5d683870eca3064593875d054e091c6c780d119010aee15d8d97076230641e58d93164e0db43b292fb1b221af46c6436d86da07221e5c3cb05765e2c6cb43b18576365cc1a8d952f160ec21b6c2bb1b2e0db4c1f83cb9b2a0ec66c180531b250aee15d8a7f00124de46c88b2706ba32047218d92857732046c8871331de2c9a029c0531b2e320419583a1057629fc45188b710165fba15dc0530a561ce4c9580a880a714ac0298a7f07623642029c2bb00a50ec63728c8106560e7cb178b2685771ce42d78d83032a364405e8d550716363c34c871b2bae0aec1c98c810596336a1c5c66d0dca624c206885d26761f2c3bc887f2b7a0f2c8fb4053871623c41d8836b06da014c66d43b191e236543728c8129da224c3bc9493164d0e2e38d982f06d5014e6c98d91307e029c1de8d8f0c3632041ca805286db60d4004436b9b222eb46c9836d19b60eec64095d706d50e0ebf48c8086db32046c881cb17590dae2498d8e86d31a141b29132802f108400b4363887a110494b435f82c6092a1abc2fb203d007e00f860c869b007c3f2433f803e27e219cc01f0a6d0ca600f86c08647007c2b84305803e1a3a180c01f0e990bd600f89ae85cf007c87a42d7803e437a15ec01f1c8d0ae600f834c8513007c5864279803e0f92138c01f19bd096e00f893c8497007c4a14243803e52fa10bc01f11a5081600f893683bf007c2c441db803e263a0c0c01f07f905fe00f84e082df007c4c2415d803e260a0a4c01f02fd035600f96ce819f007c4c0408b803e25fa03ac01f12f901ce00f897680e3007c4b84055803e2202027c01f12d5011600f89688067007c0194025803e022a011c4f3132d0086012802100461dc42d780bd008a35bc004983f00324de41ae80bd1ada19b430d86e52d8664fc45397c515d5011605e8d68804700940108023056e00241dd80bd19fe0b6474e8045009e2ea45d2837d00e1013e05e839d009e31ec1be913318f1011674e8055175231ec0228d7680ab3a7467f837d00aa2e94038d133174d015674e837d19fe35a48998c79008b16ac10185d72352187c30e83572b1a085ca6882152092461c01481d123aa0204023803903da0ca405a87b71f8e03843bf4023804a008405e802319e2312c5c2849319a9008e01080bd0046009402a804500df0e5c1ca8b7080ab2ea44dc8e4b18f5011601080bd0046009467f804516e201542c78ba280ab1d2c2d780af00a9011615580452266277463c4025804202f4aeb839307760ef479c86990e3601cc012806f00e2163c3178ba880e335cc1fb8ba280df1a6438d874b0b5e02bc037807080e73a7434c871b15fa312c5c297f510120cfc66a406f80de0092038c8851afd01be1fb805585962e9a012cb7107ee31ea011c37d06c6335a010c0212bae0e4c1dd83bd0d321c6c0428e9d00460154012981480ab2bac56081cb15f90096bfa8b71095a2e12011c36306f22bf2010c7650012008c012802100620154c1f80a704fa31bc63c8c4b0ac22bac1b186850562092412d955118ba1ba43738c6d18e65884bc240558eca0094010803100461a1463c8b7118962bac30d8397040901461fd8dd90c7100860118051010a00842568b850ea63352028c023077a60fc053827d010a0144256839516322c842b0861b00a70cac93d887d245901463428afd19aa19c415883790c360cacacf404f806231d2022cd75195231d2012c765004633c40428b1f1aea0ac4b198c748047007c00482fb077660d41c382cd0fca0d5498f816f2af2029c6b4802500460082012c2b7174e56fc5cf8e9d0049008e0118c70804b158490840238ea635b2010caeb1582124c590401f808a014400f876505cd007e02895b9008a013c02a830109620bd4010801f0046009402988c3318a267c00494330fba2514486896711c20aa41b6869480a7033c17a807100de014c13e80d50389014e02880cf00a616640ae80a70291014e02895b9019e0c0417a806f00a601cc46489cd2866130c15c891503be239415491ac80a3014417382f5019e2324004804f00aa0c042588993139a011403780730b5e0a241c39379057a076c4ab837911c90146022804f00aa0c0425880cf05ea014403a88c30012) (ReplayFast.packedGroup 6 0xf476e80eb002a38d42da80c31e1e110c1ec81b503663c1c73282770936031c56e87930f2e119c41f8833019255f426986ff09fe1a9c2b28f1d0a56109c30185288187019c78980691e2a10f40ca803d1dba03ac2e384970a6203cc0d98e6480d306540338f13007a3b742e485c70b8a00440da81b31d523c1c78c8e65192e09dc02380931e1e031c2f38791020204343ba80371d05019e01e8edd089601a478a8987002208647548163032a06d40d98f071cca09dc071809301861e4c40687b90f8a03fc7688233045e08d47778ebf1e3a0d34033968b1d05058e2dd844b299e261a07fc5c90b8a081c13982751e0e06f473240698896261c00880fd00d201c6a72823e80d30044754821902be00f476e85c90b8a06d40d98f071cca038c13b8c1d0f261f1440f82071da208cc6968eef06923c7201ec5c90b8a01c422580ff007a3bbc0af8987019e3b2410c82371e3a3b4475f80691e2a0d2443288670f121edc104834d061a3a0c7368f0680d35bcc07f816306be033c7648219046e3c7476880691d7d00f611e803c847f3a0c0a8c1871d5101c63f98eef0b8a170c11f8f15089a085c03881511e3a121411b8ed11d7e01a4a6b968b036a06cc7418f071cca0b7c13d959480d300e42e285c300ce01a44298822847f03ec0af87f31dde3c4c00a85c90b8a10f41d98ec9004a3b4410c823f046e012c78e8ebf069200e4432884b102201b43c483eb01ca081c7228e6504da02540d980d68767171c22784431e3a3c3c1a4886510365d8478c403d889603fc01e4221887208821a6c5c90b860b7c0f643498b8a170c392822d088218aa110c5c70b8614341f8421d8b7a3c7a0a8c23100e101a62a28f0f009a005403384352e4d019e2e385c50a56151478784350825017e10e82211dba085c78e40578b8e170c1f88ec108ee10b47898f0f0b761514ae4401580d2019c2e385c3002a004474b815102a63a0c7779787069213fc3df88190765005603080690b8e3aa400a8eef02b6055c0a98f151d063a5ca72968b1e3206540d9852b0a8a3994787849d01e50056754834d1d060cdc0a88e9702b23c54082806100be015c0338e350b92171c2e182d905f60f140ca81b503663c1c73280930eea00543c887bd183a5b6c0f6826d1da2563475f434d80d238d42e385c5079e20741a68e972d160c7c29582fb05d6104c4898f0e869b017c02b806900ce053c2e485c70b8605540858f1507e60d343da87bf0ee6206404980911cca3914077952308ce0fbc7858519089a4e6c49f802487e75b9c78f43cf80d2019c2e385c30f6e1f041a6831f13ee3a5c27f83b382aa0fc478a85191e150d362e485c305b20bdc19c43498b92170cc6a887505b20ce60f68ebe857f3a9c15f4335a09206948fc42e7a0ca0b9c0cf819b20450b9e81881a521e50b7638e980a839713cc2a885570ade1092011d83f178a072c0118cfb194e60fc5a58a912c6638020e5c1cb05ba0de45a6834d16090b7664c81cb00460b745828699073a0aac38e97f507f1008e004871d069a008c48b42dd99e2124c6f441cb8396326215cc855109a0becc5486df0bb1097632581350b46103429e41df94260ce205fc09b16da0fcc37d87332e220f3c96583352f0a1a041d998db2a5a077c9c08521057209741f383ff11de21c418b80bf0e9223f205fc3cf062e54b405f41df87e62db4b8883cf066a54b437d98db01361ccc2af816516a21b4c10d81df05ba09741f38317069202fe17380bf09fa0cc464f885117f50d263a488c4866b0fcc9658b6d2e220f3c37d809b0e660cd418f855f02ca04ac36986d104360714017802d1c5e02040778645080607dc1ae873f0eca4d0c96383fd0bfa509c33382530692115c215826888af0f3c18b8be9037241941e482e6866b54bc1f98b6d2e220cd43a4834e866b0fcc5b692cb013643b433e962906690ff65b684dd07e60f3c04d86fb0e660ff21e7c6fb013613cc9ae947f14320c7c5a8812b081e07142a793bd005a0b7404080fd01de03242f297f6866b0cdc04d86fb0e6614b41e7952d05ce0cd416e834f07fb157c0b2821b0e4204ac0e2802f0106020407e80ef0806270c9a1860309610cd6524952e85cf0c5c88c9163032e062482d95711fc1097637d8e2f0df60d7422b8b6d04ba094c17383b91c022fa419a836f85622d1219ac33706ba0cd4279894706de378465f84fd026a441219ac335063e05945a881c501de117a173c6fb0e660b9c1ad83fd0669097637d835d08ae38045b68733056e097423083c305ce129c19a86870abe1c14b0f44a7866e32fc27e839f23a9118612e82b70df60d7422b8b6d0e66636c26e83db2a5e54ac22fcec3066e0624296914c88af38045b683370e9228b452e82b10b2209a4c6d93892a5e176c15b8fc28857195c38c8a3486df1a1c1b7961e8813196418b4407837e03bc06d42d589ee0b5437043fd8da6157a1f9cb6d00110fa6bcf890287cb188c158866b0fa6078c1818321079a20244368b572f7d0f2e1c382cd0bb10ea606490d72911052e2c6814b07520ec61c081c8875360fc0e4414b82960ea41d1c76519ed052ea19814b07450e0e30c861b1a01052e0a5859300a5052e23383830a56052c97d8cf50706313c5818a6519de33cc15881350c4600348a380fb15610ea639c83a38b2e33da1c1d43d19c5))))) (q (q (q (ReplayFast.packedGroup 6 0x2443ba87c31e2603a40268f0b00023c542268015010208643bf80c3087e3c72034c0011e2a05b40268f0b01ea01a474185192e4101a60a8800380023c54001808f1c8a01a42b695a6811f000478a804d1e16561c038c18d1d0501a60008f15009a3c2cac38e83006e1134789803d1d2e012400a82432bf65f0c23d82191cca03940348f0f08625c9c0564069a90a1eec44f4003809a3c2c0008f15089a00f474b80030a563c6429c8f0f2d3655f4a42867f220e57ecba04003807a3a5c0268f0b00023c54ac38e83020600dc78980490b92171c00188870f4a1ea43ba80691e1e5a6cabe867f00e203c47229741011e5c2473240f1809a3c2c0008f152b0e3a0c01b844d1e2600f474b8049002a090cafd82191cca03949cc4071809a3c2c01e8e971e26000478a95871d06000c0348f0f2afa119c1ec88870f4a1e2c3d587bd0b8610fc78e82172b263b7475f85ed2dea3912034c5c70b8a178a001c195009a3c2c0008f15089a00f474b8e351e3206940d38e651e0e03bcb84890f05261a8c47b879907b2571a000c001007a3a5c0018e65034a3c62001cf130002017c0018e832bf600e60c68e4480071564001803d1d2e00e4754806783363c6201cc5b702ca10f400a978731aa13fc16c80690ac9000e0ca804d1e1600f474b8037007200d47418ebf1c8a03d4afd8e65032e3aa4bc398d5021e5f0c04b886b0a3a076c0f782d680033c4c0338e8302ca10f401e8e97002a16dc000800302163aa4bc398d509fe0b6403880698b6e10f40268f0b007a3a5c0248015107620f4420881b0f1620c402b8f0f088601a406a8e8b1c8a037c07d80ef08e64e6476e8e6509aa0ab4a88406990861ef4422803d1d2e012400a85c90b86086403681ed01d63afc11b8edc80033c4c2db80671d06059421e804d1e1600f474b8049002a01a473280ef00be01e49b380f10f521e8c27f80011042015c7878e8b04325dbc49f8ab11db903c60b2803d1d2e01242e485c700f24d9c3d284ff0eea00d4b908e4480d33c4c2db80671d06059421e803d1d2e01a405580351c8a03d402f8aef26cd017e01e805f1d2d02ae072804d1e1600f474b8049002a17242e3877501561e94248849902723c3c295948480d3023c04980691c89019e0338f18815717242e3944e80cf00f474b8103087a14cc2da850b26cd015e2e385c50a6a104a026c5c70b86013402b8f150872019a035d6c1096e02aa02bc04d0b8e170c0788f1308a205b42dd80572e360fc202bc0f11e2611440b680fd004a08640358e83087610bc02b8f1d1e1e1f0c18296fb0f6e3bbc1a68ebe81e3171c2e1804d00d63a0c2878ec080d701342e385c302d201ac78e843b07de0fc423384ff01fe03c4789406b82d201ac0798f130b86171c02683f109fe03fe1d78f1e81e7170c2e3804d00d60fc427f83ef08ce03c623789c11c8901ae22a81690b92170c0358437085e3c4c78780cf1dba015c07e87c3004a5bec3db8ebf03da07ac16c825f18123912061c03d1d2e17242e28169040a342477793391da102b62e385c509321042055c53516f101c62b2805f8a663c62026c8170f9200ec02b804d09fe017c78a850d1d060594ac080c31d51017e40b87c900ae2064407803b007a3a5c02480150b92171c03880df01f603bc07a806d1dba3994722805f0452088c0478ed11dde3afc3b9813702063a0a038c0711e2605b440b87c900ae203c40d803b007a3a5c0558f0f2ae63c62055c819102e00f474b8049002a17142e184471332086403680e501d6399476e80f11d92052411b8f1d1da23bbc4298ebe80e305b440b87c900ae013427f84512e91015e01e8e970b8a10e421b843b085e3c547898f1d1e1e05b407e849f060a5bec7688eef13223afa026c8190f421f04416880f103600ec01e8e97009217242e385c5009a3a0c08189730ee60b64046800900ae3aa40388e45011e02b40558e652e1203bc24884111e1e036478c8f13099e16bc2da98411e2901c6026803d1d2e3a0c2e3803b101e01242e481030ee6015c034d6f51d51015e7418183012601a2026c80f007600f474b80490b92171c0268101021e1dcc0388ea8809b00ec0b288190256013478a80c31d525bd472280f3043a015a079c80f0f1e206401e8e97009200540ca81af03623c647328f0701c2246c2e6806d04ee3c4c10c824b1db9030e407803d1d2e01242e485c702161dcc038c093012201a673295fb1c89013678c87c1107a00f474b80150a6601342b24057807a3a5c024801510d218d406f8edd00da08a41118eef05ee3afa026c5af0b6a0f84789403d802a38d42e485c70b8600f47858f19009a3a0c086968b0a5601a478785e70a96152478a843900ae0fc440b87c10f7a20f42b285b51e261114b40898705b20bc410c833880af0134741810d00ad01a60268e832d1614ac086803d1e1617142e18b79103a1f0423b805789fe57aa026c0111d5200f4785803b0b92171c082804d0366399402380930ee6203c1108f150a1e015a026cf1902be00f478580150b8a54b4295804d103a20f45bc8f0f0a8a3c5421c850d0aca16bc2da934b1e2501360088ea9020a00f4785803b0b92171c2e187c104423c542a28f0f009a10bc3ba83ef012602442338e652a463912033c50907e100f6008807100223c6475480671e2601a478a843d032a) (ReplayFast.packedGroup 6 0x3b6781838719ea1164074cf0306ba0e1c3ff92fb01d203b469d8a0b098a0e6c379962318c503b62898d5081d31ffc505848f012a1ffc5058a8d01cf2fa400640e58046072204ac09505f61d04329864f1e060e1c3ff80e707820fec12697cf036a003407480e505b6398c021840e81d303941c040e785f61d0432787ff271e039c1d84095812a18cc99140958ffe00343ec82fb0e821954327829f01d207241fd8dd902c2038c1c08d53012a398a074c7ff01cf0fecbe7800d01cb0b6c2c68a0a81c706bc0e440e18b2a014a06cc7130b3d032e52680ca8043065401040cf82b22c02061c133142d015e365805681471d940e4403f807e0a4203bc0a300ed00c60188a54815b0e841bb40ab8e6a0f6a04ac16d1431008e0118380812710cc1b140918e6e0b52047c6c706350236027825a8113009c2f740798d9e1cb2038c1f100e2428c188908080e30c3c186907c80d72a5c0b98cf480d30ffc9c2867f2cfa05fa033c0890ade076a032c56d081d018e1ee899c80c305a4852405db15633ca02bc6d109e6249202ac0ef036662ba024c0951f6d00eeaa981c48007000c30296f50c49000e001926702ca5d3400ac03b0006499c00a916900c2019c2d785bb13122a1c0d8801913e2045201dc01522d2019c5a08e80802b019c8948015033649b200ac0672252042c001926701fa00544b28067225249ac4c48078802b0054935800312f2499a00ac7a50076418c00a925b087214240248067225216bc744926c80931f04001926703123fc4a9180ed08ce015c93040158006499c00a80688077019c894810b0006499c049803b00c6019402e80e101c63fc48f980491b96496a024c00324ce0594067926f0ab21eac40887bd0f921e9407e8067225201248e1806b24c211140128055046e48a4c31919903a61754bad826d06d618b2035c5f500d50126001926701fa0594033912900923c847648231088a49841eb806b0eea17cc0e8821105160a0c23c976c8077024c033912902aa1ea43ca87a50216000c93380fd02ca0124b59826d00e247cc067926f2a32466411b80250896111492d926100760f5c03582e50eea17cc8e181d1042101c6033912902aa1e54001926701fa0594024870f2386127c937844104565ad4620925b1b963fc2001c08f20c601c48b480672252065c046806124da16cc2d6874b04fa0cbc00184092da640ca047c07122d20624afd8ff0800701840b2806722523c84af58da3125e014c0178f0300064434330408d80e245a403484bb0dee01842e0813c80e312ec030816500ce49b42d98071011a26242e08a89038e03bc740408d80e21fbc7f8926d2f0e019c894851924b610dc2e68b4120c501c693685b32f0e12ec030806722520e040d785c120c6146492d84370b9a5bd47f8406180c2023404798d500e25e1a047c06124b60234935843900ce44a48b4926d011e1424744408f811a49ac93685af0b6a0242046c08d0a361d142b68061011e02461f09266811f15b44d184bb2b4e121a046c06124b614ac0b2806722525e1c8b4810b011a0224223845124c2499c936819b2ae620943d6813902a60cf4914408d9e4224bcbc3916900c2496c295816500ce44a42a1858524da49842dd819b07ae499c6618497101a211cb5540618a56019c894808d0a32561c8b4810b011e16bc2dd926724da066c048854324c2125cb558847109220343d38831234e04e41ea8061246e119cb754091811a3c8428c892e811f023428c844d2e89023604680670a9e05dc936926b0e8a16c4b548ff1031245a4bc3840f0842268c1ff8e0e811b02347f88dcb0b81023604684ff2f0e1062046c41902ca019c2a785c101fa3a2c10c85af24d614ac89498d52f0e2d04207938320c63a0426c80e1097a3b142209625060a49ba034c1891fe1000e223800331e5019e033806902e21814a72831f036a495cc61847480e30beca3f40698f1a5a2c3024067802245a202fc3c90019016e027982880af0f5c21783ec809b114c26d8024807b19fc37f83ff2cfa4fdc979939c80731c749c1401588fe548a000c00100720722000c0671e2a017c01e8e9700b63a0c08180690002013478580490b92171c00a80790f4a1dd4038808d2e4a391200ac5af0072019c78a805f00b63a0c000803d1d2e005478c81a50336142c7328ea900ae027406c8f0e8073019c78a805f007a3a5c02d8e83020601a4000804d1e1601242e485c7032a01e43d28775011a5c9401c406780ce3914038c05b00e1019e00085bb000201344df8f0a80b70134785805b0a3205a407f800080b73c5402d80671c89016e02d8001009a3c2c23f89c080cf016cbc380671d51016e27f804d1e16016c72280671d52017c000844b007a3a5c00a85c90b8a170c07e816531aa009416c8f19043216c40478ebf03da1ed43df8789108a15942208f1d060a34b477789911da1023e10c805f00d200f474b8049002a08ec11c82371e3a3bbc76e80e70611019e02f8069007a3a5c02485c90b8e042c04887750f4a019c03c405b809a3c2c6e5800080af10cc02d805680d300040268f0b006a372c72240038e3e1602000c04d1e16000478a844d1e2605b40018ea900d2391401a8091015639940778025011e060c74140ab807a3a5c08581970155023e2e385c9007a3a5c0018ea9021601a472280350092)) (q (ReplayFast.packedGroup 6 0xc942df8f7e819f061c7bc40c782ca031c0cd81711ab5031e0af8165000d00ee2c98adc800f061c7b340058076002459d92cb2ac6071406a8005000e031c07e800925960ccc97d80ed01d241ec02990b30292303c1988662818f001c00280092596558c06a803b1676198c051800d0c4a2cc40b940a3814606240c38f7e814742540c68fae800f001400492cb2ac6035401d98d5000e028c0f881891fc9028e3a49164800f00249658005063e63540e280ef2ac6035400390f9206e06948be401b833e066c8144007800e065c0c48f64800f0c7c0c48f98800b00240e280ef000e0014c6a831f03de006c17381a70352068480e401b801207240e280fd01de028c2de8007000a0c7c98798d503da1794965956301aa5dd481980bf07124ae2002c0070012028c0e280fd01de4b2cab180d50076001400d8f771fba3d840c3818f1f4e060ca5281931fe5006e004819103120634863908d202e42f4a52819321a100160038009039216f405181c501de037c965956301aa00ec59d801b093600140c88189031a11cc063834f217e04c4b6b94a51056105c3c781a92e05031e2d780c7211e432485794a50792434a063c0350936011c0ad843d26b608a410f8225213e5a1c84b4005800e002459d803b2596558c06a81c501be03bc051801b0936011c0e485bd018e3db47bc8f6f0452056c0028f69033e556c0789116800b3de40ad8f6d0452126c02385af00124d8c002852b019e174407881a91ee6529487581e91172076a078c8d1066222fa067c43d26b6164c0974005887a126c023950d1ece06942998005118e5132063c009167600ec965956301aa071407780a3000e006c0e485bd0b5e063c078834f02623f0c7ef94a5087a105c13b81a9018e1e4c41f80cf0a5614cca868f8881e3061c01b800700122cec01d92cb2ac603540e280df01de03f4051801b0936011c0e485bd0b5e055c0798f9b1f5208a4285843d05fe0f7c9ad852b0a623e0423380f11f4a05341ec811913f903ce0c7800916764b2cab180d5014607242de80f30a16058a079c18f00122cec01d92cb2ac603540e280ef0146001c00d81c90b7a046c1168229043e08947e28fbd1fa23ec4a5281fb1f8e14840d480f2823700240e4936312c2055c0c78037000e2cec01d92cb2ac603540e280df01de03f4051801b0936011c2de85af02ee54340e3843d05fe0f7c9e8935b0a623e3c392846708da108c2138f97114a41ec34d86030802046c0bd41c7839216f40e98f9282ef011c2d7852b025e058e7f58fcd294a0f247fa401b8012006c7ad8f511eb2061c0c78f551eba52941e48f5e803700240c88189031a404c8059011201e52941e49014800f00240e485bd0146071407e80ef01be4b2cab180d500762cec003816300363d8c0c6901882c743840c68ffe8037011c341828504522e746ad85af001205dc7bd9003006e063c285843d2ede058c17f87a3294a14ac86a950d1f2a068c00d41778d060a140048d5b0322058ca528176800f00240e485bd038a03f407780df2596558c06a85af00762cecc6a831f02564c3c27f8205038e001c46241c79ec6062481a4007805e00240038f95038e3eaa003c007006a06248ab91790452056c21e82ff0a560742102d17503123ffa0e8c007006a0624239917921ee172c0ad843d03a107c6004874883df0024051930f03920f0405f876883db103c18b41db880a5e14201419383521d22051c0090326076c05192cb2ac6035401d852d31aa0e440f5c1e90261076e00481c9032616f43a581c52596558c06a803b07c60c7c29681bc83a706943a441d1a6b63b848b941c7832e1d220dec8c501fa03bc0e39241037a45820e3c0fd01de071c976818922bd071e21e81bd205e3e742e690f0837b06242d68f5a832700240e280fd01de4b2cab180d5039200eca4a81b3037a064c18f930f058e00e428c80a71e5e121c64f865f16460a320dec009038a03f42e081c8836752549f18ee28327002496581c501fa2cecab194950c720354859803b193e197c3314093a0ea2c8c0ad809327a1060e7f4818d218d05de1e490d482e70f243934163a19606347f641598c9e0a7201dc00900750546380800c829338048128c2e827b4934371924e8243048469f41399ad616646e04115822a43a40c68187200a5bd48bd41378b0e142c7bf81892129048669785a514e1045628590dc821b02ec241899482170b3449a8918820b0bac49a4103a7ee0ffc33f9385091a114caea40ffad0e03fa080c421002e153a07fc6132f1e183a079ca4306622a0204ac6fb00ba1ccc4d380950896086a078cfa308da3e9a076c59308ce03c4076805281e3164c02e80090392014c02e96d3017e0e22076c05d31aa002497d80e983924b2c04d90ec812b0174095930f005e13dc322405d81d23c0c1c38cf301d202542d782fb0e82193c781838701da2d0c02e8019271e381202ec0e9012a3c0c1ae83870ffe4bec1248d39152a017405883470ffa164c3d880530326026c09092cb21d903b63a580e91e060e1c18c40e9a5f603b459f80e91e060e1c5a2835d144e2c0c0b9890115e103b607480e78562039a035ca9700d633d41cc8249310252aa074cf03070e02542d7801905f61d04327938f175e025407492fb01da03c41cd846b167e52445ae934c81e303b478183871419) (q (ReplayFast.packedGroup 6 0x558c9b192cb013e2fa40478ed7042a042c21296f50c720074024806315b6169a036c0a100da294463c8aeb18f61b94401406d9d0a0c840388ee9006e055c86d86a926b601b423988451d763f342c99755003902865b8832b174d023e16680750642243c5a0808f060d027e29680748117027c9c4852d2abe538475982592e265774819800b037101d601685bf0116028404f9563297a01d2050c08b01ae0bec055802d0b7a16fc3b2956317d20284a5e8ed72f62023c5a0877c8143243caeb93632596558c0858425297a08542a78b230142030c5cf40d7811600b406b94b12a5a004406ec1170e3a63fc1ad40d7866e022c01685bd0b7e1d9408e809f00eb4e243a58074813f4e2407780dd01ae1a7c04f9616823b575cc6a811d2e1257ecb8596c704fe151a08ed5d726c64b2c08584250a9e030c5918d6318de29dc60985671abd042eaeb970b1dc50286212854f01862c8c6ae8c6f1b7229da045c009005a04740d780a103860b3415f812302f206b404583510215048e350933e82170bec3b280bd2bae16f42df804900720c0414d810b05e653440f0411d8142070c3b2802d0b7a16fca668009021b0beca708eb304b2526caee8301095502860e08765017a00b4050938901e206fc203802b004e027c144812b05de0d6a078d68b063e1c7419140a18eca02f401695d70b7a16fc0d681af31aa5e1cb7a82fb059a13fc01c829b02164c0c17b80a1263e077c07882b52bba21cc005810d050e17e2086cc250519042e0618b230042357a061c0c31f6a446429891128143094c35095cf053d023e01682530d4238640f981f52bae1a8479582131dfd022e166940480eb0adc4318826805b0eec3ac87650e6a16f4ab194bd005a01d4045852d000a01fc0b28521021a0d3a045c3bb2ac652f41a598d5011501d61dd802d2ac652f43b28da300ea0d2c045d6f50a5a07aa03ac02d1b460eecab194bd0eca14b41c882e0805b00b4024c74b015e014a016c3bb0eae245c16683b9005a3954ab194bd259616f42df87590eca1cd448584f5084601241a5978d1e6e5014085967f02ca121c31c8b3b0b4e002c146895d164630944ab8d2f0e4a22542d1907480930eec9658757122e0b3404582fb01560ee472a95630eb20adc03a8863009101d6a978b51011d012627a87351216108c3a5804900c640cc75a8ec30312280a031c4ff090e0ffc31d9481184a0a1c1b34049809214547568187031a3e6a024c487051900b61dd9563297a4b2c2de85bf07721d5c3ac87650e6a1d2c2d78491005a0bec166891701560124485809109ea05ec15b8fc900c62adc25884b51dbe0ca441c8307057a05943b3972d04d6002c4ae82e901be2f5c81981bd1d6a3b0c4a783ad031220bc8aa975f21dd002e4ac800a80c71cd448594bd01de035cb9680a1060e1f8429098f52b160472024c3bb122e4b2c7e48063090e12aa016c3bb0eb21d940168049038a03bc0ec4049805a1d643b281d9077201fc01683bb259616fc3b280d7009212aa016c3b9077600b4ab192cb0b7a16fc3ac8765270201d403f812301ae51ac04f8ffa8247148455b84b50966118c0c086ff060207341c895ec80eb0ee41dd802d0b7a148496585bf0eae1d643b281c501de2adc25885e5096a12cc1ec84630dfe531c4ba839100e900b6ab192cb0b7e1d5c3ac8735024605946d189a70256071437f802d01de41ec10797e71dbd025616385c102ca02546d1415b888a5622020c2fb0081053e0e48009029b5c540d88b6c829333346348949058904965a48e711679046e039854c821337a429f8e08820f32647388ca4809b040c026938480ef1a8c03b40f381e63f9c0c58fa081e706444f640f18606090450040ed83f22802075c66504b2095c13c40e3846608bc18140cf847a27a2063c16b066e52f4b4c82cd2ac608ccbe383b72be60a6205fc38f000502ce2149495062d012e64f862314b1011e279893a80775394a60400f817e0722003c63302be3e1c0b58f89000e3e04007804b008e3e147a9890f052a031a007c0b302da057c7c981651ece142c01d81c10b5e3e1c0678f9101d610f40b58f89045200dc71e8e39000e3e040a780872ede4e643c182ff27a21e243cf882f0a561c2c3918725024a3e5c00781070212222c7ca93630a623e3c2119717092217cc30384cf09a63e1423884690d4a081c137864c8167057c0a781651ece05ac7c48f8702da3e4c0678f91087a03ac043803b0a1607042d78229006e001c7c082d905be3e0c059878305fe4f44417852b0e4a3e5c7ca93630a623e3c2118491099e119c2368d311f1902ce02596871f0900ee0af8f87019e3e44075816b1f1208a40b28f67006e05b40038f81029e3e4c7c8843d01c607247a9803b008e0e049cc852b108202ca067c15f1f0e057c06785bf1f31033e0b5815f1f12001c7c081c90362031e1e48f8a80773e4c7c885b51f29001e00381c102ca05b401d838100120beca608e62807705940c3803b0b623dea01dc16502da033a003c16502da033c07680c702e2057c0b2816d00fe03c42d78007030e062c1318f77087a00ec7a88d5b1d12164c2ca85c114e22a6458e873f091500ee0b281871eee10f40af800702e216bc0638d5b093600ec74440f181da031c0b283250b6e2a92076c17102ca356c0b2816d019e031c0b285b1030e) (ReplayFast.packedGroup 6 0xa5c45982af02aa04d442a85050e5102ae161837306620224383872f2a7e58ec42b84ef07ce141c6d4809b165d02865fe8c3718760caca9f409f8dce1bac61b40938742327a00bc089002e027c1b990990125027e3838bfd16d20cacc274017811222e400083370d3a327c00b86c5106a30b41958373231e079c6f840018b8600041b98c36802f02240478c9f2ece0cdc00e809f0012014c0508559006259c4349830b002e35aa050c32b11721c1c39780a1181e35141b980ab2c75028619588b901421c7c18587512ce222d42ae93f918460a3c6e640a1a592195432788b9014241bc71240ab8a02488a04fc089011e327cbb3801d01364b2432a864f11721cbc04f80a11bae147ca3f835309de0edc18587511166239c61640a181920ea41058612813f0cac38386d30e3e086c1a980c9076e0c2c3a888b30fda2154bbf86150c220804c7d831d184604d4523408f811e33cc044c5e9013e0e4c1d380ab0112326c35e80a0811302ac04f83a5074e02241298251146502ae4fa809e81435c540048a3e8113022444c809f074a0e9c1c9870713ea22ec0048749146628fc37598eb2fda185452d93432d0e02aa044c09f074a0e9c1c9867105621a1c047801d0b5e1ccc3e8886d0d5647dc30a8623193619f437c88b926860d740f18265014233c45c482610d3a199c0559687041a0bf417680b10032312438f963f009e257c04440ab8d3a3bfcafa40a1a6861be433e873311765a1c00480b114b628cc527869d31061844a38979511dd027e15885e12c4622dc64d880b11720d741e8408f803a1bcc1cd8249013e1a1c15885e12c4622d464d808f1171027e00e87f081272da4198800914720e9ca068707077d023e338835d14e5022e1c383e880eb00140b684ff1b46002496592fb022a101401593632e2604da01dc03b0d7a33d2038c0c506761222036c01d0019012e3b4801d0ee1012623f84e6808f4b2cab1863880770e64bc940379e7202fa018c3a10656149a016c4b1083a0bec2a481411226152c0d6801f01aa05bc25a865d282d00763b2801d009200b40188e01006e16bc0474037993e133419580370dca0d9401cd86930ad00de9df8ab2806300b43b28049003a1d2c0578031194212b45a240318b5e00dc01c803115e200dc1588369193a1a6438d83f7305e2dda018c5af00720d9437295bd115221b4336803b04920ac413381e3008e00c452898e90226293c498804a808f0d940b3403b8b5e2bc401cc3650dca56f4455880b150601b201bc03700722bdc85d8a2e80735fa412483610562059c52f4037806e16bc05e803915ee3ce44d88019307e2b3a01cd7e904920d8433882b10012006417d871d307e2234023947f17020b04992839717a60d0a016c049003a1d9439a85af012600dc01c8cf5005a2c2c62c82b106563ce41c7800900320bec38e983f298251fc15b810523a500b633685af1e725b0c455880b005a2b9c00c983f0e122e22016c2b1155233c434c871b2bae60bc1c9802d171100e600e8cf500921d9400e8093011600dc3728071007200eca7282fb0dfe148483480a107ce3b62038c6e500e241a4ade88a711562154405809f06565dfc46e97ed0c2a028467893f700ea0e7c140962f15a9027e5738bf105620cc41e940718cda1b9479c838f2b7a229c04f80a1189e1b94ade88a710aa0cacbbf861527ee02ac5128a632fbe01c2055d5bd2bbe22aa050c9d314d2326cbf88b3e813f215446e8623189a1c2c15c40939c02342c62a8b0706561c34372837b2fbe24745c488a702961f8c3f68855199653b4bbf85590c2a4fdc680838301a633c4602871b2fce0becc178201007629ac26695150639023e00c856d017a1cd42d7800900320bec38e84f300722234a60947f264a041402081452bad022e00e83a280eb29b45208a63166a01c60a58b8880db0e5416540638b5e006201dc03b007100de2b680a6805b19b4155837b123a091c55485a911510076016801d002200dca5880dd2a5900de016801d002253342de85bf0eca070c00480f102190076016801d00120b3403183552f6206bc01b4063805a007400481c30eca02f403197090f8d018e016801d037e00dc1a886a105465f440914037805a007403a8765017a00dc2df88e32bae0c8415b806306562b64758806d073a2f32036c4652091018e5bb8ca10556018c5798af706fa2aa2031c2ab06f232745548ca2806f00dc195802118ed00de0108e00803b00b4aeb85bf00ea1d9404592cb2ac6027c5f4808f02163b5c00e80a1006e0cac1ce8e0114f62b6419a9108806f327c63c8c7515d631ec1558385155100763b2802d00ea16fc2de808b006e5e1c27f972d01be0c84aeb93632596027c5f4808f0216558c76b8215084a18e477b85af00c601b464f82ab003901b61908ee901821e1c195903d16222aba031c54f1d0a0c84031832b124628ec5e085a30125018e64f8b8116fe2dec1c58b74806f00b403a83210b7e575c3b285bd01164d8c965809f17d2023c08595631dae085431c8ef7084a5bd416c85af00da018c5bb8e85064201c4774803702ae063486d86a91f82395c9cc850b0f3e25ca031c5af0eca00b403a85bf0b7a022caeb92cb2ac618e49b1809f17d25bd4047810b1dae109410a83211dee01b436680c5003a0cec774401d993e00b4aeb87650b7e)))) (q (q (ReplayFast.packedGroup 6 0x174016802100020724042983f318601bc015807d080d017602e800107f65f3c045405d815e00041fd97cf03920174c33886280bb017400080ef039e0594a0a95cd039206bcafd8021015e645c1a7847d07920ac40ce80a080bb008402e808f318601aa047c001039200b40df807d00dd017600081c9005a06fc03e805d00df00b401080011bb21dbc38e95d709f2072cc23405d80020fecbe798491a8500b604f802d00b901ae00083fb2f9e022c084812500d60ac465d402d80020fec6ec815f01aa00840e480af0e66058404f802d035a5f3c3b7983f011e01bc04a88631886394c24d9102812b0004010876f0e66027ca59864f0e3a057c17d805700824b22047c001039200843b7983f07f61c746ec815f01aa1ccc04f81ad011e015c02080f2811f00041fd97cf10c60c4a01dc0f50135008604a80011bb257241fd97cf039202ac3b780b10042380401d86a1077a3b5caeb98772bf606bc0e781651ab500ee00081c907020fecbe7803b10c6023a01dc00103920e0405783fb2f9e4a9401d920a8043025405580010ede02c40e48381015e0fecbe780210986482c43180af00020fecbe781c90d420ef476b95d730ee57ec0d781cf02ca3efa058c00103920e0409c80210b322ccc67184ad1919025600081c9012a027a057c0011bb2072404f95b3012b021404a40ab80ba027a052c001012a027a050c0011679027e000836c81371ccc08880ba80d7000403586c3020d02563b7805c8117000404540938002053a047c5b70b664842045c76f001901be0378b89073a312a044c2dd0ed501d6498979501fd01ae2528cec8077158406540318ede000a00bd24d0a16430a007d395054d001e1bc874e8003001c00780170002017404a968501d1005e000805300ba01d2007c00900020172003d2fb00030004003801d175d001e00080af00a600ec1c38009000e6354007400780761cf439f83870136001c00485230b7e003c05281cc800f000401d83870e7e1cf41ae8017003a001c0188ae506620024134806b100e0b8c57c4031800200ec1c3801d0062001c00b8c3305621cfc39e835d06620f4c404880705c631ac43687d10ce20d7405890ab04ca191c33d400780020074702809b000200ec1c38009002e02bc00e808905622354a9780b1011630e44fd800681171af46194089800200745a4406bb0622be201dc001003a2d2400e8001015e005c45c8031011200ecb8a839300a614441bc8df705620b34399862307ca1f4c0f1830306420f3440383cb0e0a1c2c4858d2e807700040578053000202bc044873301361bec01d86d30abe4e0201dc6fb001222e471798d501d100c6000801d1c09001e2df8be92e2200147e58fcf1f863f3400384c709960cb41ef4017803a3824000c0010062005c01d8a97157e33d201dc0011c0200ecc778713194100c61cd801706ba00047008687006200ec124956f07a100ee0008b44806300041b78e00802f005c0008031152e002417d97672592193c81580091c022d1469d82b106f211ac0588cf51f8a4de415b4031800238043998195006230bc17d9767168a34ec01d82b106f2022c035403b832a2d1469d82b106f263bc03587050e220b344858dc28063065400b88b90002380416c8031011237cc5a28d3b0076079cbcf81fd06fd0226bc280528063065400084ff13ce02da00bc0011c02005cbb3978500a60bec617841b1941005e0008e0100622a5c1d380171172007467a979f01121dec047952f04c6003c6d1408faf860cdcc6a852d0261022645c966b16da5c5416680ed0786020406780e328820562018c0011c02005c004814d19e9005e343834108b20522000c0011686005c45c800100620e6c2f08b3f0c4614444598707011e0ae4044408f8736178459f85110e0e023c6e782c10a060342018c0171172000459f85110062024c050809f15cd028619583a111bd027e31197570e0e0f2c9bc88b32f922aea049c0090063005c45c8001167e024c01880888127005c45c8001167e188c288870705f65d9c01885e12c4622d4459835714164fe41e58fd915fd005e00b80010e7e59ac581801d0de60004578401780121cfc39e835d00022d0c00b8031011f2cfc044d623140e237a018c3a703fd005e00b803115a603dc511403186565f2445988b705c6202cc188a20802f2b7c64f8a2b11c60b8c403983080030074044808f00020d7439e873f070e002464f88e3006230b41718807002e2a52018c09f185a37c41d087070e5e170cb1d98bb01a613bc3ef87e30fce4aec3f48807113621dc4ec8017064e0c2c0998aad0ab261fa000c08f0112007445c80012cd62db43278031012605341858a952e2a0e4c3a888b71016327c195801681270f1c38f883511d900c604780012e2a0e4c45c80890e0e028464d8e1501260cac346936f0d7222dc589880b00622f6a050c08f00025c541c9966b0cd20b34044870701420cac65888c126dd028604780012e2a0e4c044953f029a0becbb38d4b2e2a00741e18f3506f202c40638fd48127023c0009715072622e40448c9b1c2a0caca3c936f116a22dc3ed880b092a04fc018d379154e005e1bc9830800322e404780890e0e1cbc2d783370002024c04f80170c620284198837321324874913813f076e327c16180ab13e627bc5538e150d1a4dbc310940f0062) (q (ReplayFast.packedGroup 6 0x379c01488a109d233cc03e83710632327c76a8345307e2a52009c02500a601f49d1873b1be219dc0094029804a014c03e93a30b1637c4009c0131a7100962ca807c802700a4012805b12624fdc11d83ff0026182429085791dfa05fc31b4013a7ee004c498802907fe3bf429040138026016c01280290056196c081402b87fe18240154013a88a116c012893127ee08ec01e869b002500a601493f7126208ec02686390d36511422d8025002701f400987370e6a5354018404d80524fdc22994428053016c012893127ee08ec1ff86ff08ce13fcbca978f005201c402686390be6013c04992a125220fd4b4586b30489013e38d86990055013649893f7047600942e7402992624fdc11d802500b6173c49893f704760ffc31c8029043605a44e1402992624fdc11d81f700520ffc015863720d6138c05a404586fa01f2012c93103e64fdc11d83ff0cfe01344a985210dae13dc0228455009e4e1424680f90132009477e857926164f02026c93103e64fdc11d86ff024e04a402780690099016e49893f704760ffc33f86ff00ce01ac16681f3078e00f431c8efd1c7e3884229939301d609c417e805b012e0d62035c06709e624c49fb823b07fe1bfc0358525063e021c38f86390892153a043c3ff09e61bfc0358525063e1cdc9fb945701221b8409d808705a615ac2ff808c80d71cdc279893127ee08ec37f8efd0e3e521c370406780ce511c05b80d1006301ac01840d1a7ee24c437f83ff00ce51fc77e871f0e6a0342033c0d309e624c49fb823b0c720ed403340d381a624c4279871f05e2254a069d4470e6a0172068c4f307fe1bfc4a9894b28fd033606684df0bc9033e97881d50e3e107c08d40a180fe0eec05040c7a4fe41e40d19144818b42cca0e818480df16bc17a8573015100d601a8af0802f005c03740c38742030a059c323015500d61ce83a115a1005e0598a2706fa163c2ca8053002e00d41d38b33114622c43bc8b450c7a19ca01ac0c5018e02cc5138af1073e0df406788050ef24e8c59f94470942558401a40cfb0322d12063c37d006e000a062ca2701662d3c1d3837d1bd25584c0c8af0811f023c48b80408097012c00e40c386fa63f2001c041000502ce57880b3168a030c58184bf0816610c56340c3877600742c78b3c8167289c5a2837d0dca606440287792b7a2d0a03ac07f115d00e6195803880db0bec1e2406387760072030c3b9003900e63728365072a00e200ec01d28720074c6180610ebe01fc031406180da00743ae98c300ea018464f40a7848252f2030c061152901b600e98c30b5e01b43af807f003101b6053955f00d9029e00e8075032a54ac3af801d31860654053807f02f901b600e98c30b5e02cc00c8a3500da0aa451340b3803a01fcc2c815080c337045e58d6b00c237e203fc07f003a4e5403f801d054d029ea96819880ff01fc38e83b0810751a4c63407f8b1e01fa040c0370bf501fe01b80c5011101d600e96f680e70b4408f406184061a4412e4017802e2d2201ace0900fe32945d798190b2e201c69f88550069005e03f80170b1e37b201ac07f0dca0f1c6528dff06565dfca30860a802f16bc00b8a9b00fe0dec33c8e0910f65b0a00bc07f001237b40548035114e215445084e900c2014c377852f1156202c7048021059a329419594ed147a15645e897c72f0e031c00b406180fe3294a008cf9078e37fc70486e5301e381201ac88f00fd005600a85bd0542018200ac061010605942c181c30186146407780fb01ea03f406f8081002a3924aae835d028e16bc28c848709fe003402c807304520f2401a80cf0166255403a8d1b1a3218f40538d1e819f06cc0904035a00e451494892ab006a054c21b8e7511b24d6c1ea92a109225c02039d247249e48e488e8fe520be10dc2e6401580c2020c0b28583018603d407e8519090e03ec724801500e6003428c8487141501ce1be80728187018404181650b0102968be9145032e41e2038c1391bcd0186c9a972d01a250542d785bb019e030c05480612f0e5bd4a4a9433090e15dc21482b7014a002c03840d1ae5a64d40d79415019f16bc19740cbaa5e028a04dd0f9034a40da044c09b091d000600080888017000400540c9800223ea062c001044d030e0008a1c818300047ba40bf8002128a05ec001059102a600080a8817700040f240b7800230fa058c001181502be0008d4c81570004c9240a580020a32050c0013015027e000982a81370004a184095800212aa049c0010ed9023e000838e8117000470340858002371203fc0011c1501f60008e0280eb000468e40738002353a037c001145d01ae000838c80bb00041d5404b80ba012c00e949527c61c74965806b09f201fca3294b080d74b2cb4884f880bb012c00e949527c61c740da854f09f211142e0404b800200749c7804b138a2e5c47d404b803a0eec010404180020e4201dc155025d00de000804a805b0004313402b8dfe01d2010c0370003024c04f80010e6607246ec80af004200ac0d881b7014a1c740558759007600b402086812bba121c2458fb308ba007c0ae84f313fe51d40394041805602940558759007600040e48021307e021407281b1015e0fecbe7841510c6454c0c48fca805b0004052802b03926124010983f0e3a0fec04f87332d8a1f84ac682cf02ca015c0208a008057) (ReplayFast.packedGroup 5 0xa64268803d004100b63b7803b2de607241c080bb0b1e00b4328808a807700ec020c05d039200243b798232b5e011201dc1c900120bec0d7805d0e6e0b3401d95c52ce63df417c804326f2014a01dc05d2dea1dbc0e481af00b206c40d68009008e398c6f489d1070213fc29583c700a261241fd85d32f9e1d54006804120e20acc272803b248d011e0e481b10ede154cc2483fb027a5f3c02f4041802600341e4814280470174011802a80730d2c018c0c71a22419c0d29130800700dc001402b82fa001200dc037124d001e0588c60800300048b78007002e06fc0778189158a3fda000c007002e00042d7801d015200040038017003606fc015854f003a007c20784a9006e6282015c01d004f15b400fc0e10181006e0038017037e03bc562809f0caa197412c825301b65dd40648007002e06fc07780db299a153caa4807b01560cfc01580948003001c00b81bf01de006c0008093282a552400f97c7054d007e049927d0b621dda000c0013185006e0038017037e006c00f83812bae03bc2d985b1282a49d4896815b0a7249c200fc007002e006c042803119c6323401c8dc28037001c00b8381005a166c05d4007832a001601b95632596005c00f80270336067c02b81c900b6006c4c385c100da010400380052041009e013815f29ca4b2cab180d51ab5009e0138017006e0292013d5fb0376356a00fc01f006e45f200fc0372ac64b2c02b94bd00c2057c4c3952d29622cec017802702324594027852d003e1c7c023406180b600dc04d801680b700dc0dd95fb0145013e8bb804f0019015e97c87370e6a005c02b8f251d6e0e9c4964057802e015c0d0819f03363a6c02a8e6880af005c75581a703523a4c02a8e5a80a71dbc4aa8e9d0019013e6458012800b057c002404d82da0012001c007000500fe01f8037056e0116ae0800c807f005c01b83b70041005e009803701ce005a01ec03f001e004c1be803d15a200d431e8080807b00f4009403f806e022201ec03706d5003e01b800e8063018c050402b89ee01ca014c6d700ad009601f80a8802700946e08e010026379c03e86e5193e011404180288027004c6798c9f004a3704700840b00f9004e0128dc100fa38043728c9f006e0df400988a10f66030c702807f00c201d4c2c8bcb1ad606ac54a40259c02327c0128a95073e01f41be86e50656004cc2a88aa804b327c0188e05074201f41be802b004a014c5a18679007a013461683c71bf2075c700404d806238140158c9f00fa1bc405680d9054a4d046b5403d9686381403e93a1179500c6015802500a613cc38e8917001100ae679802b06e201f2015c3190096))) (q (ReplayFast.packedGroup 4 0x136404a40218016001c00b802b04aa00140089709003f00e4312400b800e5bd40024007803616ec00485af000e5254054800b003e06c400881af312255242a79787088a501417a835d1d4e003414c84d115b200f405e8375049d007e003801b0b5e5254054800b26da1c7c2dd81c303820024010801f0dae00a406580a3009212044ca81150d3a0aea00fc009122e007a010c3c70041002e003801b0b5e525405485bb00421c7c00d81c1001206541668917078e00fc05984fb00521bf40bc94bd019e0c1a003c009000e00440da800b0042608c733400b800e00440da805500120084c11803d056e1342003c01b0b76070c0e085af001652f405395552d32258c11c800d00460074054854f005a13642548c3509a22b6401e8b890de6001a016c01b0b5e0074054854f00120bec0328425264a4cb4017812d022a34a4940914723a20c5405f4023832a00fa005c195007e006c2dd81c30382002417d85af003a02a4aa4854f088a0bd401184d9083a12a40df802d04624bc4684800d060e5e1c014971d1cf617ac622800a805b01e40034023803616ec2d7801d0152153c22282f52a9200240328425005e1bf403c80be803700b4007801b004500b601681c9008206bc0d881ad007603f4004876f2b5a0f84c248dd9039e56cc08081dd21ca) (q (ReplayFast.packedGroup 3 0x4b2c004800b002a1702005c56d09e602e2004c0cd00ed000600880070036065400480190382012c0059581007e00040068174803316bc0548025003900360ca9823007e00f415b8001001a0aa401a4011800e000c00d96ad31425a2a005c003003616bcc5080a8800f000c00d85c10b5e001c0088055000a0cbc065856d0a8a64444aa80ae800f006c00185c1009a001c00b801900c6002c0374019802e006c2d780190096009a005c01b0386000c16682bf14120312003c16d032a00ac0029563259657cc121801e8007006c00380170b7600ac002801104aa002c01093812786000ca02801f0e2a023a010c01b0042) (ReplayFast.packedGroup 1 0x2600dc00880070036000c00080170056001439b800f26c65e340878033013a00c4bc383c32e5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35026 : (runProg 6 (evenMask 217) (s35026,get4 s35026 0) p35026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5963 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h45 h46 h64 h78 h80 h86 h91 h96 h109 h111 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35026 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z6873 u64 64),(R u1 Z4 1)⟩,⟨Z917,(R Z4694 u120 120),(R Z7666 u64 64),Z917⟩,⟨Z1760,(R Z5326 u91 91),Z1760,Z1760⟩,⟨Z2646,(R (R (R (R Z5832 u45 45) u109 109) u120 120) u124 124),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z169 68),Z3829,Z7044,(R u68 Z169 68)⟩,⟨Z1155,(R Z5018 u124 124),(R Z7796 u64 64),Z1155⟩,⟨Z1966,(R (R (R Z5465 u45 45) u91 91) u109 109),Z1966,Z1966⟩,⟨(R u117 Z2787 117),Z6127,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z387,Z4190,(R Z7224 u111 111),Z387⟩,⟨Z1335,(R Z5106 u86 86),Z1335,Z1335⟩,⟨(R u46 Z2137 46),(R Z5573 u120 120),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2981 121),(R Z6529 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4474,Z7495,(R (R Z650 u78 78) u109 109)⟩,⟨Z1518,(R Z5220 u91 91),Z1518,Z1518⟩,⟨(R Z2292 u124 124),(R Z5751 u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3352,Z6748,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,Z6907,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R Z4905 u86 86),Z7691,(R u4 Z980 4)⟩,⟨Z1808,Z5383,Z1808,Z1808⟩,⟨Z2674,(R Z5861 u124 124),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z214 65),Z3873,Z7096,(R u65 Z214 65)⟩,⟨Z1180,Z5040,(R (R Z7831 u64 64) u111 111),Z1180⟩,⟨Z2000,(R (R (R (R Z5485 u45 45) u91 91) u109 109) u124 124),Z2000,Z2000⟩,⟨(R u117 Z2847 117),Z6214,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z440,(R Z4240 u120 120),Z7250,Z440⟩,⟨Z1394,(R (R Z5145 u86 86) u124 124),Z1394,Z1394⟩,⟨(R Z2184 u110 110),Z5663,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6568 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z721,(R Z4538 u120 120),(R (R Z7565 u64 64) u111 111),Z721⟩,⟨(R u32 Z1560 32),(R (R Z5260 u45 45) u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2418,(R Z5775 u120 120),Z2418,Z2418⟩,⟨Z3420,Z6770,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,Z6965,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),Z4938,Z7718,(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R Z5414 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2723 53),Z5978,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z301,Z4066,(R Z7125 u111 111),Z301⟩,⟨Z1235,(R Z5062 u86 86),Z1235,Z1235⟩,⟨Z2036,(R Z5508 u91 91),Z2036,Z2036⟩,⟨(R u57 Z2928 57),Z6370,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z526,Z4310,(R Z7286 u64 64),Z526⟩,⟨Z1447,(R (R (R Z5167 u45 45) u86 86) u109 109),Z1447,Z1447⟩,⟨Z2219,(R Z5689 u120 120),Z2219,Z2219⟩,⟨(R Z3205 u110 110),Z6666,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u80 Z791 80),Z4586,Z7595,(R u80 Z791 80)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5282 u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2501 u110 110) u111 111),(R (R (R Z5792 u45 45) u109 109) u120 120),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3498,Z6813,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3789,(R Z6998 u111 111),(R u4 Z152 4)⟩,⟨Z1090,(R Z4965 u91 91),(R Z7753 u64 64),Z1090⟩,⟨(R u117 Z1909 117),(R (R (R Z5446 u45 45) u91 91) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2748 117),Z6054,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4148 u86 86),(R Z7160 u111 111),(R u4 Z335 4)⟩,⟨Z1305,(R (R Z5085 u86 86) u124 124),Z1305,Z1305⟩,⟨Z2067,Z5549,Z2067,Z2067⟩,⟨(R u121 Z2945 121),Z6456,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4362 u91 91),Z7348,(R u68 Z580 68)⟩,⟨(R u32 Z1502 32),(R (R Z5191 u86 86) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2248,(R Z5722 u124 124),Z2248,Z2248⟩,⟨(R Z3261 u111 111),Z6725,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z859,(R (R (R Z4640 u45 45) u109 109) u124 124),Z7641,Z859⟩,⟨(R u65 Z1700 65),(R Z5303 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2600,(R Z5815 u124 124),Z2600,Z2600⟩,⟨Z3564,(R Z6836 u111 111),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R Z6883 u64 64),(R u1 Z12 1)⟩,⟨Z941,Z4702,(R Z7672 u64 64),Z941⟩,⟨Z1765,Z5339,Z1765,Z1765⟩,⟨Z2658,(R (R (R Z5836 u45 45) u109 109) u124 124),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z173 68),Z3835,Z7057,(R u68 Z173 68)⟩,⟨Z1161,Z5022,(R Z7805 u111 111),Z1161⟩,⟨Z1973,(R Z5471 u91 91),Z1973,Z1973⟩,⟨(R u53 Z2809 53),Z6146,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4206,Z7229,(R u1 Z396 1)⟩,⟨Z1339,(R (R Z5112 u86 86) u124 124),Z1339,Z1339⟩,⟨(R u46 Z2147 46),Z5579,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3001 57),Z6534,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4498 u120 120),Z7506,(R u46 (R u14 Z661 14) 46)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5227 u45 45) u109 109),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u46 (R u14 Z2361 14) 46),(R Z5758 u124 124),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨Z3359,Z6753,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R Z6916 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R Z4914 u86 86),(R Z7696 u64 64),(R u4 Z987 4)⟩,⟨Z1816,(R (R Z5391 u45 45) u109 109),Z1816,Z1816⟩,⟨Z2683,(R Z5866 u124 124),Z2683,Z2683⟩⟩,⟨⟨Z228,Z3877,Z7108,Z228⟩,⟨Z1186,(R Z5044 u124 124),(R Z7836 u64 64),Z1186⟩,⟨Z2010,(R Z5492 u91 91),Z2010,Z2010⟩,⟨(R Z2880 u64 64),Z6253,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z482,Z4246,(R Z7256 u64 64),Z482⟩,⟨(R u32 Z1400 32),(R Z5150 u86 86),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2188 u110 110),Z5667,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3074 u64 64),Z6602,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z725,(R Z4544 u124 124),Z7569,Z725⟩,⟨Z1564,Z5266,Z1564,Z1564⟩,⟨(R Z2423 u45 45),(R Z5779 u120 120),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3427,Z6774,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3754,Z6973,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4949 u124 124),(R Z7724 u111 111),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),(R Z5419 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z5998,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z315,Z4088,Z7132,Z315⟩,⟨(R u57 Z1245 57),(R Z5066 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2044,Z5525,Z2044,Z2044⟩,⟨(R u121 Z2932 121),Z6394,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4333 u91 91),Z7323,(R Z543 u91 91)⟩,⟨Z1475,(R (R (R Z5171 u45 45) u86 86) u109 109),Z1475,Z1475⟩,⟨Z2230,Z5697,Z2230,Z2230⟩,⟨(R Z3209 u110 110),(R Z6686 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R u80 (R Z807 u78 78) 80) u96 96),Z4604,(R Z7615 u111 111),(R (R u80 (R Z807 u78 78) 80) u96 96)⟩,⟨(R u32 Z1611 32),(R (R Z5287 u45 45) u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5798 u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3505,Z6821,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3795,Z7009,(R u4 Z156 4)⟩,⟨Z1100,Z4973,(R Z7760 u111 111),Z1100⟩,⟨(R u46 Z1926 46),(R (R Z5451 u91 91) u124 124),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2753,Z6068,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),(R Z4166 u86 86),(R Z7166 u64 64),(R u4 Z347 4)⟩,⟨Z1314,(R (R Z5090 u86 86) u91 91),Z1314,Z1314⟩,⟨(R Z2080 u120 120),Z5557,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2949 57),Z6486,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4382,(R Z7361 u64 64),(R u68 Z587 68)⟩,⟨(R u14 Z1506 14),(R Z5204 u120 120),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2267,(R (R Z5727 u45 45) u109 109),Z2267,Z2267⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z6732,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z885,Z4650,Z7645,Z885⟩,⟨Z1720,(R Z5309 u120 120),Z1720,Z1720⟩,⟨Z2607,(R (R (R Z5820 u45 45) u109 109) u124 124),Z2607,Z2607⟩,⟨Z3572,Z6842,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,Z6890,(R u1 Z16 1)⟩,⟨Z966,(R Z4718 u120 120),(R Z7679 u111 111),Z966⟩,⟨Z1788,Z5362,Z1788,Z1788⟩,⟨Z2662,Z5841,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z180 1),Z3858,(R Z7065 u111 111),(R u1 Z180 1)⟩,⟨Z1167,(R (R Z5029 u45 45) u109 109),(R (R Z7816 u64 64) u111 111),Z1167⟩,⟨Z1977,(R (R Z5477 u91 91) u120 120),Z1977,Z1977⟩,⟨(R u53 Z2819 53),Z6170,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4217,Z7238,(R u65 Z421 65)⟩,⟨Z1349,(R Z5131 u86 86),Z1349,Z1349⟩,⟨Z2164,(R Z5585 u124 124),Z2164,Z2164⟩,⟨(R u57 Z3011 57),Z6542,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4514,Z7516,(R u46 (R u14 Z672 14) 46)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5232 u124 124),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u46 Z2365 46),(R (R (R Z5764 u45 45) u109 109) u120 120),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3384,Z6758,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,Z6923,(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z4920 u86 86),Z7703,(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R (R Z5395 u45 45) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z5871 u120 120),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z248 14),Z3882,(R Z7115 u111 111),(R u14 Z248 14)⟩,⟨(R u32 Z1197 32),Z5049,(R (R Z7847 u64 64) u111 111),(R u32 Z1197 32)⟩,⟨(R Z2025 u111 111),(R (R Z5499 u91 91) u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2884 u64 64),Z6270,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z492 u78 78),Z4275,(R Z7264 u64 64),(R Z492 u78 78)⟩,⟨(R u32 Z1407 32),(R Z5156 u86 86),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2194,(R Z5677 u124 124),Z2194,Z2194⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6622,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u80 Z734 80),Z4566,Z7576,(R u80 Z734 80)⟩,⟨Z1570,(R Z5273 u120 120),Z1570,Z1570⟩,⟨(R u46 Z2455 46),(R (R Z5783 u120 120) u124 124),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3456,Z6794,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,Z6980,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4955 u91 91),(R Z7732 u64 64),(R u117 Z1062 117)⟩,⟨(R u68 Z1862 68),(R Z5424 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),Z6022,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z322,(R Z4109 u124 124),Z7139,Z322⟩,⟨(R u121 Z1271 121),(R Z5072 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2054,(R (R Z5534 u45 45) u109 109),Z2054,Z2054⟩,⟨(R u121 Z2937 121),Z6409,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4340 u45 45) u91 91) u109 109),Z7334,(R u4 Z548 4)⟩,⟨Z1481,(R Z5182 u86 86),Z1481,Z1481⟩,⟨(R Z2238 u111 111),(R Z5706 u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3234 u64 64),Z6713,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z811,(R (R Z4621 u45 45) u109 109),(R Z7632 u64 64),Z811⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z5291 u45 45) u109 109),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5805,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,Z6827,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3801,(R Z7021 u64 64),(R u68 Z161 68)⟩,⟨Z1132,(R (R Z4994 u45 45) u109 109),Z7777,Z1132⟩,⟨(R u46 Z1938 46),(R (R (R Z5456 u45 45) u91 91) u109 109),(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R u53 Z2757 53),Z6078,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4175 u86 86) u120 120),Z7177,(R u68 Z366 68)⟩,⟨Z1322,(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),Z1322,Z1322⟩,⟨(R u57 Z2086 57),(R (R Z5561 u45 45) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2953 57),Z6494,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z599,Z4398,(R Z7369 u64 64),Z599⟩,⟨(R u14 Z1510 14),(R Z5211 u91 91),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2272,(R (R Z5731 u45 45) u109 109),Z2272,Z2272⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z6738,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z894,(R Z4678 u120 120),Z7650,Z894⟩,⟨Z1736,(R Z5313 u91 91),Z1736,Z1736⟩,⟨Z2611,(R (R (R Z5824 u45 45) u109 109) u120 120),Z2611,Z2611⟩,⟨Z3579,(R Z6847 u64 64),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z6898 u111 111),(R u65 Z21 65)⟩,⟨Z970,(R Z4726 u124 124),(R (R Z7686 u64 64) u111 111),Z970⟩,⟨Z1797,(R (R Z5374 u45 45) u109 109),Z1797,Z1797⟩,⟨Z2668,Z5856,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z207 65),Z3862,Z7085,(R u65 Z207 65)⟩,⟨Z1176,(R (R Z5034 u45 45) u109 109),(R Z7822 u64 64),Z1176⟩,⟨Z1984,(R (R (R Z5481 u45 45) u91 91) u109 109),Z1984,Z1984⟩,⟨(R u117 Z2843 117),Z6194,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4230,(R Z7245 u111 111),(R u65 Z428 65)⟩,⟨Z1364,(R Z5139 u86 86),Z1364,Z1364⟩,⟨Z2177,(R Z5659 u120 120),Z2177,Z2177⟩,⟨(R u57 Z3015 57),(R Z6557 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z717,Z4526,(R Z7530 u64 64),Z717⟩,⟨(R u32 Z1556 32),(R (R Z5250 u45 45) u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2406,Z5768,Z2406,Z2406⟩,⟨Z3412,(R Z6763 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3721,Z6953,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4933 u120 120),(R Z7711 u64 64),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),Z5407,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2717 u120 120) u124 124),Z5961,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3935,Z7119,(R (R Z279 u78 78) u86 86)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5055 u124 124),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R Z2029 u111 111),(R (R Z5504 u91 91) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2918 57),Z6286,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z515,(R Z4298 u120 120),(R Z7280 u111 111),Z515⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5163 u86 86),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2207,(R (R (R Z5683 u45 45) u109 109) u120 120),Z2207,Z2207⟩,⟨Z3158,(R Z6642 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z743,(R Z4578 u124 124),Z7582,Z743⟩,⟨Z1594,(R (R Z5277 u45 45) u109 109),Z1594,Z1594⟩,⟨Z2497,Z5788,Z2497,Z2497⟩,⟨Z3491,Z6800,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3783,Z6986,(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),(R Z4960 u91 91),Z7746,(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),(R Z5429 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),Z6038,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z329,(R Z4126 u86 86),(R Z7144 u64 64),Z329⟩,⟨Z1288,(R Z5077 u86 86),Z1288,Z1288⟩,⟨Z2058,Z5542,Z2058,Z2058⟩,⟨(R u121 Z2941 121),Z6425,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4355 u91 91) u120 120),(R Z7342 u64 64),(R u4 Z561 4)⟩,⟨Z1498,(R Z5186 u86 86),Z1498,Z1498⟩,⟨Z2242,(R (R Z5717 u45 45) u109 109),Z2242,Z2242⟩,⟨Z3246,Z6719,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4634 u45 45) u109 109) u120 120),Z7636,(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5298,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,(R (R Z5811 u120 120) u124 124),Z2582,Z2582⟩,⟨Z3539,Z6831,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3823,(R (R Z7035 u64 64) u111 111),(R u68 Z165 68)⟩,⟨Z1143,(R (R Z5004 u45 45) u109 109),(R Z7786 u64 64),Z1143⟩,⟨Z1954,(R (R Z5461 u91 91) u124 124),Z1954,Z1954⟩,⟨(R u53 Z2762 53),(R Z6098 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4182 u86 86),(R Z7187 u64 64),(R u68 Z373 68)⟩,⟨Z1329,(R (R Z5101 u86 86) u91 91),Z1329,Z1329⟩,⟨(R u121 Z2123 121),(R (R Z5565 u45 45) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2977 121),Z6513,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z639,(R Z4411 u124 124),(R Z7389 u111 111),Z639⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z5215 u91 91),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2281,Z5746,Z2281,Z2281⟩,⟨Z3331,Z6743,Z3331,Z3331⟩⟩,⟨⟨(R Z913 u86 86),Z4686,(R Z7657 u111 111),(R Z913 u86 86)⟩,⟨Z1749,(R Z5320 u91 91),Z1749,Z1749⟩,⟨Z2635,(R (R (R Z5828 u45 45) u109 109) u120 120),Z2635,Z2635⟩,⟨Z3593,(R Z6855 u64 64),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z6875 u111 111),(R u1 Z5 1)⟩,⟨Z935,(R Z4695 u120 120),Z7667,Z935⟩,⟨Z1761,(R (R Z5332 u45 45) u109 109),Z1761,Z1761⟩,⟨Z2647,(R (R (R Z5833 u45 45) u109 109) u120 120),Z2647,Z2647⟩⟩,⟨⟨(R u68 Z170 68),Z3830,Z7048,(R u68 Z170 68)⟩,⟨Z1156,Z5019,Z7797,Z1156⟩,⟨Z1969,(R Z5466 u91 91),Z1969,Z1969⟩,⟨Z2806,Z6129,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),(R Z4194 u91 91),(R Z7226 u64 64),(R u1 Z389 1)⟩,⟨Z1336,(R (R (R Z5107 u45 45) u86 86) u109 109),Z1336,Z1336⟩,⟨Z2138,(R Z5574 u124 124),Z2138,Z2138⟩,⟨(R u121 Z2982 121),(R Z6530 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4482 u45 45) u109 109),Z7501,(R u14 Z657 14)⟩,⟨(R u14 Z1519 14),(R Z5221 u91 91),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R Z2293 u124 124),(R (R Z5753 u45 45) u109 109),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3353,Z6750,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,Z6908,(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R (R Z4906 u86 86) u91 91),Z7692,(R u4 Z982 4)⟩,⟨Z1813,(R Z5386 u120 120),Z1813,Z1813⟩,⟨Z2677,Z5862,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z218 65),Z3874,Z7098,(R u65 Z218 65)⟩,⟨Z1181,Z5041,(R Z7832 u64 64),Z1181⟩,⟨Z2002,(R (R (R Z5486 u45 45) u91 91) u109 109),Z2002,Z2002⟩,⟨(R u117 Z2848 117),(R Z6222 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4241 u124 124),Z7251,(R u14 Z459 14)⟩,⟨(R u32 Z1395 32),(R Z5146 u86 86),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2185 u110 110),(R (R Z5664 u45 45) u109 109),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3068,Z6570,Z3068,Z3068⟩⟩,⟨⟨Z722,(R Z4539 u120 120),(R Z7566 u64 64),Z722⟩,⟨(R u32 Z1561 32),Z5261,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2419,(R Z5776 u124 124),Z2419,Z2419⟩,⟨Z3422,Z6771,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3730,(R Z6970 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1018,Z4942,(R Z7720 u111 111),Z1018⟩,⟨(R u68 Z1848 68),(R Z5415 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z5986,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z302,Z4080,(R Z7127 u64 64),Z302⟩,⟨(R u57 Z1239 57),(R Z5063 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2038,Z5521,Z2038,Z2038⟩,⟨(R u57 Z2929 57),Z6377,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z532,(R Z4314 u91 91),(R Z7290 u111 111),Z532⟩,⟨Z1469,(R (R (R (R Z5168 u45 45) u86 86) u109 109) u120 120),Z1469,Z1469⟩,⟨Z2223,Z5693,Z2223,Z2223⟩,⟨Z3206,(R Z6670 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u80 Z793 80),(R (R Z4590 u45 45) u109 109),(R Z7596 u64 64),(R u80 Z793 80)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5283,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z5793 u45 45) u109 109) u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3500,Z6818,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3792,(R Z7000 u64 64),(R u4 Z153 4)⟩,⟨Z1093,Z4967,(R Z7756 u111 111),Z1093⟩,⟨(R u117 Z1913 117),(R Z5448 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2749 117),Z6058,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4150 u86 86),(R Z7162 u64 64),(R u4 Z340 4)⟩,⟨Z1310,(R Z5086 u86 86),Z1310,Z1310⟩,⟨Z2071,(R (R Z5551 u45 45) u109 109),Z2071,Z2071⟩,⟨Z2946,Z6458,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z581 68),(R Z4366 u91 91),(R Z7350 u111 111),(R u68 Z581 68)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5192 u86 86),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2254,Z5723,Z2254,Z2254⟩,⟨(R Z3263 u111 111),(R Z6728 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z864,(R (R Z4642 u45 45) u109 109),(R Z7642 u64 64),Z864⟩,⟨(R u65 Z1703 65),(R Z5304 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2601,(R (R Z5817 u45 45) u109 109),Z2601,Z2601⟩,⟨Z3566,Z6837,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3619,Z6885,(R u1 Z13 1)⟩,⟨Z950,Z4706,(R Z7675 u111 111),Z950⟩,⟨Z1771,Z5352,Z1771,Z1771⟩,⟨Z2659,(R (R Z5837 u45 45) u109 109),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z174 68),Z3837,Z7058,(R u68 Z174 68)⟩,⟨Z1162,(R Z5025 u120 120),Z7806,Z1162⟩,⟨(R Z1974 u110 110),(R Z5472 u91 91),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2810 53),Z6150,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4210,Z7232,(R u1 Z398 1)⟩,⟨Z1340,(R Z5113 u86 86),Z1340,Z1340⟩,⟨(R u46 Z2149 46),(R Z5582 u120 120),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3002 57),Z6537,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z4499 u120 120),Z7510,(R u46 (R u14 Z662 14) 46)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5228,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u46 Z2362 46),(R (R Z5761 u45 45) u109 109),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3373,Z6755,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,Z6919,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R (R Z4917 u86 86) u120 120),Z7699,(R u4 Z989 4)⟩,⟨Z1817,(R (R Z5392 u45 45) u109 109),Z1817,Z1817⟩,⟨Z2690,(R Z5867 u124 124),Z2690,Z2690⟩⟩,⟨⟨(R u14 Z230 14),Z3879,Z7109,(R u14 Z230 14)⟩,⟨(R u32 Z1191 32),Z5046,(R (R Z7841 u64 64) u111 111),(R u32 Z1191 32)⟩,⟨Z2016,(R (R Z5495 u91 91) u120 120),Z2016,Z2016⟩,⟨(R Z2881 u64 64),Z6260,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4250,Z7259,(R Z487 u78 78)⟩,⟨(R u32 Z1401 32),(R (R Z5153 u86 86) u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2189,(R Z5668 u120 120),Z2189,Z2189⟩,⟨(R Z3075 u64 64),Z6606,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z730 u16 16),Z4546,Z7571,(R Z730 u16 16)⟩,⟨Z1566,Z5268,Z1566,Z1566⟩,⟨(R Z2424 u45 45),(R Z5780 u124 124),(R Z2424 u45 45),(R Z2424 u45 45)⟩,⟨Z3428,(R Z6776 u111 111),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,Z6975,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1033 53),Z4951,Z7725,(R u53 Z1033 53)⟩,⟨(R u68 Z1857 68),(R Z5420 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),Z6002,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z316,(R (R Z4092 u45 45) u109 109),(R Z7134 u111 111),Z316⟩,⟨(R u57 Z1248 57),(R (R Z5069 u86 86) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2046,(R Z5528 u120 120),Z2046,Z2046⟩,⟨(R u121 Z2933 121),(R Z6398 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4334 u91 91),Z7326,(R Z544 u91 91)⟩,⟨Z1476,(R (R Z5174 u86 86) u120 120),Z1476,Z1476⟩,⟨Z2235,(R Z5698 u120 120),Z2235,Z2235⟩,⟨Z3211,(R Z6702 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R (R u80 (R Z808 u78 78) 80) u96 96),(R Z4607 u120 120),(R Z7622 u64 64),(R (R u80 (R Z808 u78 78) 80) u96 96)⟩,⟨(R u32 Z1617 32),(R (R (R Z5288 u45 45) u109 109) u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5802,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3527,Z6823,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3797,Z7010,(R u4 Z157 4)⟩,⟨Z1102,(R Z4975 u120 120),(R Z7762 u64 64),Z1102⟩,⟨Z1928,(R Z5453 u91 91),Z1928,Z1928⟩,⟨(R u53 Z2754 53),Z6070,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4167 u86 86),(R (R Z7171 u64 64) u111 111),(R u4 Z353 4)⟩,⟨Z1317,(R (R Z5091 u86 86) u91 91),Z1317,Z1317⟩,⟨(R Z2081 u120 120),Z5558,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2950 57),(R Z6489 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 (R u68 Z589 68) 80),Z4386,Z7364,(R u80 (R u68 Z589 68) 80)⟩,⟨Z1507,Z5206,Z1507,Z1507⟩,⟨Z2268,(R (R (R Z5728 u45 45) u109 109) u120 120),Z2268,Z2268⟩,⟨(R (R Z3313 u96 96) u124 124),Z6734,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z887,Z4652,Z7646,Z887⟩,⟨Z1729,(R Z5310 u124 124),Z1729,Z1729⟩,⟨Z2608,(R (R Z5821 u45 45) u109 109),Z2608,Z2608⟩,⟨Z3574,Z6843,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,Z6891,(R u1 Z17 1)⟩,⟨(R Z967 u91 91),(R Z4719 u120 120),Z7680,(R Z967 u91 91)⟩,⟨Z1789,Z5364,Z1789,Z1789⟩,⟨Z2665,(R Z5843 u120 120),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z186 1),Z3859,Z7066,(R u1 Z186 1)⟩,⟨Z1169,(R (R Z5031 u45 45) u109 109),(R Z7817 u64 64),Z1169⟩,⟨Z1978,(R (R Z5478 u91 91) u124 124),Z1978,Z1978⟩,⟨(R u53 Z2820 53),Z6172,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4219,Z7241,(R u65 Z422 65)⟩,⟨Z1353,(R (R Z5134 u86 86) u120 120),Z1353,Z1353⟩,⟨Z2166,(R (R Z5655 u45 45) u109 109),Z2166,Z2166⟩,⟨(R u57 Z3012 57),Z6545,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u14 Z673 14) u16 16),Z4520,Z7520,(R (R u14 Z673 14) u16 16)⟩,⟨Z1553,Z5233,Z1553,Z1553⟩,⟨(R u46 (R u14 Z2366 14) 46),(R (R (R Z5765 u45 45) u109 109) u124 124),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨Z3385,Z6759,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,Z6926,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z4922 u91 91),(R Z7704 u64 64),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R (R Z5396 u45 45) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z5872 u124 124),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨Z251,Z3883,Z7116,Z251⟩,⟨(R u32 Z1200 32),(R Z5052 u120 120),(R Z7848 u64 64),(R u32 Z1200 32)⟩,⟨Z2026,(R (R Z5500 u91 91) u124 124),Z2026,Z2026⟩,⟨(R Z2885 u64 64),Z6274,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z493,(R (R Z4282 u45 45) u109 109),Z7266,Z493⟩,⟨Z1418,(R (R (R Z5157 u45 45) u86 86) u109 109),Z1418,Z1418⟩,⟨Z2196,(R (R Z5680 u45 45) u109 109),Z2196,Z2196⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6626 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u80 Z736 80),Z4567,(R Z7577 u64 64),(R u80 Z736 80)⟩,⟨Z1571,(R Z5274 u124 124),Z1571,Z1571⟩,⟨(R u46 Z2456 46),(R Z5784 u120 120),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3460,Z6795,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R Z6981 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4956 u91 91),Z7736,(R u117 Z1064 117)⟩,⟨(R u68 Z1863 68),(R Z5425 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R Z6026 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z323,Z4114,Z7140,Z323⟩,⟨(R u121 Z1279 121),(R (R Z5073 u86 86) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2055,Z5535,Z2055,Z2055⟩,⟨(R u121 Z2938 121),Z6410,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4346 u91 91),Z7337,(R u4 Z554 4)⟩,⟨Z1495,(R (R Z5183 u86 86) u120 120),Z1495,Z1495⟩,⟨Z2239,Z5708,Z2239,Z2239⟩,⟨(R Z3235 u64 64),Z6714,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4622 u45 45) u109 109),Z7633,(R u1 Z814 1)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5293,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2560,Z5806,Z2560,Z2560⟩,⟨Z3534,(R Z6828 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3803,(R Z7026 u64 64),(R u68 Z162 68)⟩,⟨Z1134,(R Z4999 u124 124),(R Z7779 u111 111),Z1134⟩,⟨(R u46 Z1939 46),(R Z5458 u91 91),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2758 53),Z6082,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4176 u86 86) u120 120),Z7179,(R u68 Z367 68)⟩,⟨Z1325,(R (R Z5097 u86 86) u91 91),Z1325,Z1325⟩,⟨(R u121 Z2112 121),(R (R (R Z5562 u45 45) u109 109) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2954 57),Z6498,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4406 u120 120),(R Z7380 u111 111),(R u14 Z602 14)⟩,⟨(R u32 Z1511 32),(R Z5212 u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2273,Z5736,Z2273,Z2273⟩,⟨Z3317,Z6739,Z3317,Z3317⟩⟩,⟨⟨Z899,(R Z4679 u120 120),(R Z7651 u64 64),Z899⟩,⟨Z1743,(R Z5316 u91 91),Z1743,Z1743⟩,⟨Z2613,(R (R (R Z5825 u45 45) u109 109) u124 124),Z2613,Z2613⟩,⟨Z3581,Z6850,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z6900 u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z4727 u124 124),(R Z7687 u64 64),(R u4 Z973 4)⟩,⟨Z1799,(R Z5379 u124 124),Z1799,Z1799⟩,⟨Z2671,(R Z5858 u120 120),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z208 65),Z3864,Z7086,(R u65 Z208 65)⟩,⟨Z1177,(R (R Z5035 u45 45) u109 109),(R Z7824 u111 111),Z1177⟩,⟨Z1986,(R (R (R Z5482 u45 45) u91 91) u109 109),Z1986,Z1986⟩,⟨(R u117 Z2844 117),Z6200,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4234,Z7246,(R u65 Z430 65)⟩,⟨Z1365,(R (R (R Z5140 u45 45) u86 86) u109 109),Z1365,Z1365⟩,⟨Z2178,(R Z5660 u124 124),Z2178,Z2178⟩,⟨(R u121 Z3036 121),(R Z6558 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z718,Z4530,Z7533,Z718⟩,⟨(R u32 Z1557 32),Z5251,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2407,Z5769,Z2407,Z2407⟩,⟨Z3413,Z6767,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3725,(R Z6958 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4934 u124 124),Z7712,(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z5408 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2718 u120 120) u124 124),Z5962,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z3959 u120 120),Z7120,(R (R Z280 u78 78) u86 86)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z5058 u86 86) u91 91),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2030,(R (R Z5505 u91 91) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2920 57),(R Z6290 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z517,(R Z4302 u124 124),(R Z7282 u64 64),Z517⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5164 u86 86),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2212,(R (R (R Z5684 u45 45) u109 109) u124 124),Z2212,Z2212⟩,⟨(R Z3180 u64 64),(R Z6650 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z745,(R Z4579 u124 124),Z7586,Z745⟩,⟨Z1595,Z5278,Z1595,Z1595⟩,⟨(R u80 Z2498 80),(R (R Z5789 u45 45) u109 109),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3493,(R Z6805 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3784,(R Z6989 u111 111),(R u4 Z147 4)⟩,⟨(R Z1070 u86 86),(R Z4961 u91 91),(R Z7747 u64 64),(R Z1070 u86 86)⟩,⟨(R u117 Z1900 117),(R Z5430 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2744 117),Z6040,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z330,(R (R Z4130 u86 86) u91 91),Z7146,Z330⟩,⟨Z1299,(R (R (R Z5080 u45 45) u86 86) u109 109),Z1299,Z1299⟩,⟨Z2060,(R (R Z5543 u45 45) u109 109),Z2060,Z2060⟩,⟨(R u121 Z2942 121),Z6450,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4356 u91 91) u120 120),Z7343,(R u4 Z566 4)⟩,⟨Z1499,(R (R Z5188 u86 86) u120 120),Z1499,Z1499⟩,⟨Z2243,Z5719,Z2243,Z2243⟩,⟨(R Z3258 u111 111),Z6720,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4636 u45 45) u109 109) u120 120),Z7637,(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5299 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z5812 u120 120),Z2585,Z2585⟩,⟨Z3540,Z6832,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3826,(R Z7036 u64 64),(R u68 Z166 68)⟩,⟨Z1146,(R Z5009 u124 124),Z7789,Z1146⟩,⟨Z1957,(R Z5462 u91 91),Z1957,Z1957⟩,⟨(R u53 Z2763 53),(R Z6100 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R Z4186 u86 86),(R Z7212 u111 111),(R u80 (R u68 Z377 68) 80)⟩,⟨Z1330,(R Z5103 u86 86),Z1330,Z1330⟩,⟨(R u121 Z2125 121),(R Z5568 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2978 121),Z6515,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4414,(R Z7391 u64 64),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1515 32),(R Z5217 u91 91),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2289 u124 124),(R Z5748 u120 120),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3339,(R Z6745 u111 111),Z3339,Z3339⟩⟩,⟨⟨Z914,Z4689,Z7658,Z914⟩,⟨Z1750,(R Z5321 u91 91),Z1750,Z1750⟩,⟨Z2639,(R (R (R Z5829 u45 45) u109 109) u124 124),Z2639,Z2639⟩,⟨Z3594,(R Z6862 u64 64),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R Z6877 u64 64),(R u1 Z9 1)⟩,⟨Z938,(R Z4696 u120 120),(R Z7670 u111 111),Z938⟩,⟨Z1762,(R Z5336 u120 120),Z1762,Z1762⟩,⟨Z2648,(R (R (R Z5834 u45 45) u109 109) u120 120),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z171 68),Z3832,(R Z7052 u64 64),(R u68 Z171 68)⟩,⟨Z1158,Z5020,(R Z7800 u111 111),Z1158⟩,⟨(R Z1971 u110 110),(R Z5468 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2807 53),Z6138,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4196 u91 91),Z7227,(R u1 Z392 1)⟩,⟨Z1337,(R Z5108 u86 86),Z1337,Z1337⟩,⟨Z2140,Z5575,Z2140,Z2140⟩,⟨Z2999,(R Z6531 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z658 14),Z4486,Z7502,(R u14 Z658 14)⟩,⟨(R u14 Z1520 14),Z5224,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R Z2294 u124 124),Z5756,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3355,Z6751,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,Z6910,(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R Z4907 u86 86),(R Z7694 u111 111),(R u4 Z984 4)⟩,⟨Z1814,Z5389,Z1814,Z1814⟩,⟨Z2679,(R Z5864 u120 120),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z219 65),Z3875,Z7101,(R u65 Z219 65)⟩,⟨Z1182,Z5042,(R Z7834 u111 111),Z1182⟩,⟨Z2003,(R (R (R Z5487 u45 45) u91 91) u109 109),Z2003,Z2003⟩,⟨Z2869,(R Z6224 u111 111),Z2869,Z2869⟩⟩,⟨⟨Z464,(R Z4242 u124 124),Z7252,Z464⟩,⟨Z1396,(R Z5147 u86 86),Z1396,Z1396⟩,⟨Z2186,Z5665,Z2186,Z2186⟩,⟨Z3072,(R Z6592 u111 111),Z3072,Z3072⟩⟩,⟨⟨Z723,(R Z4540 u120 120),Z7567,Z723⟩,⟨(R u32 Z1562 32),Z5263,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2420,Z5777,Z2420,Z2420⟩,⟨Z3424,Z6772,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3732,Z6971,Z88⟩,⟨Z1023,Z4945,Z7721,Z1023⟩,⟨(R u68 Z1851 68),(R Z5416 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),Z5989,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z303,Z4082,Z7128,Z303⟩,⟨(R u57 Z1242 57),(R Z5064 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2040,Z5522,Z2040,Z2040⟩,⟨(R u121 Z2930 121),Z6379,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4328 u91 91),(R (R Z7291 u64 64) u111 111),(R Z540 u91 91)⟩,⟨Z1470,(R (R (R (R Z5169 u45 45) u86 86) u109 109) u124 124),Z1470,Z1470⟩,⟨Z2224,(R Z5694 u120 120),Z2224,Z2224⟩,⟨(R Z3207 u110 110),(R Z6678 u111 111),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R Z4592 u45 45) u109 109),Z7599,(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨(R u32 Z1607 32),(R (R Z5285 u45 45) u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5794 u45 45) u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3501,Z6819,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3793,(R Z7006 u111 111),(R u4 Z154 4)⟩,⟨Z1097,(R (R Z4971 u45 45) u109 109),Z7757,Z1097⟩,⟨(R Z1919 u109 109),(R Z5449 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2751 117),Z6061,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4156 u86 86),(R Z7164 u111 111),(R u4 Z341 4)⟩,⟨Z1311,(R Z5087 u86 86),Z1311,Z1311⟩,⟨(R Z2077 u120 120),(R Z5555 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2947 57),Z6462,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R Z4368 u91 91),(R Z7352 u64 64),(R u80 (R u68 Z583 68) 80)⟩,⟨(R u32 Z1504 32),(R Z5193 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2264,(R (R Z5725 u45 45) u109 109),Z2264,Z2264⟩,⟨Z3293,(R Z6730 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z869,(R (R Z4644 u45 45) u109 109),Z7643,Z869⟩,⟨Z1706,Z5305,Z1706,Z1706⟩,⟨Z2602,(R (R Z5818 u45 45) u109 109),Z2602,Z2602⟩,⟨Z3568,(R Z6838 u64 64),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,Z6888,(R u1 Z14 1)⟩,⟨Z956,Z4708,Z7676,Z956⟩,⟨Z1782,(R (R Z5355 u45 45) u109 109),Z1782,Z1782⟩,⟨Z2660,Z5838,Z2660,Z2660⟩⟩,⟨⟨Z175,Z3841,Z7062,Z175⟩,⟨Z1163,(R Z5026 u124 124),(R Z7807 u64 64),Z1163⟩,⟨(R Z1975 u110 110),(R (R (R Z5473 u45 45) u91 91) u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2817 53),(R Z6158 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4212,(R Z7235 u111 111),(R u65 Z415 65)⟩,⟨Z1346,(R Z5114 u86 86),Z1346,Z1346⟩,⟨Z2151,(R Z5583 u120 120),Z2151,Z2151⟩,⟨(R u57 Z3003 57),Z6538,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4502 u124 124),(R Z7511 u64 64),(R u46 (R u14 Z670 14) 46)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5229,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 (R u14 Z2363 14) 46),(R (R Z5762 u45 45) u109 109),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨Z3375,Z6756,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,Z6920,(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R (R Z4918 u86 86) u124 124),Z7700,(R u4 Z990 4)⟩,⟨Z1818,(R (R (R Z5393 u45 45) u109 109) u120 120),Z1818,Z1818⟩,⟨Z2692,(R (R Z5869 u120 120) u124 124),Z2692,Z2692⟩⟩,⟨⟨(R u14 Z237 14),Z3880,Z7112,(R u14 Z237 14)⟩,⟨Z1195,(R Z5047 u120 120),(R Z7842 u64 64),Z1195⟩,⟨Z2022,(R (R Z5496 u91 91) u124 124),Z2022,Z2022⟩,⟨Z2882,Z6262,Z2882,Z2882⟩⟩,⟨⟨(R Z488 u78 78),Z4252,Z7260,(R Z488 u78 78)⟩,⟨(R u32 Z1405 32),(R (R Z5154 u86 86) u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2190,(R Z5669 u124 124),Z2190,Z2190⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6610,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u80 Z732 80),Z4552,Z7572,(R u80 Z732 80)⟩,⟨Z1568,(R (R Z5269 u45 45) u109 109),Z1568,Z1568⟩,⟨(R Z2425 u45 45),Z5781,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3430,Z6777,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3757,Z6976,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4952 u91 91),(R Z7726 u64 64),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R Z5422 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),Z6010,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z317,(R Z4107 u120 120),Z7135,Z317⟩,⟨(R u121 Z1268 121),(R (R Z5070 u86 86) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2051,(R Z5529 u124 124),Z2051,Z2051⟩,⟨(R u121 Z2934 121),Z6402,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4336 u91 91),Z7332,(R Z545 u91 91)⟩,⟨Z1478,(R Z5176 u86 86),Z1478,Z1478⟩,⟨(R Z2236 u111 111),(R Z5699 u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3232 u64 64),(R (R Z6706 u64 64) u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u80 Z809 80) u96 96),(R Z4608 u120 120),(R Z7626 u64 64),(R (R u80 Z809 80) u96 96)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R (R Z5289 u45 45) u109 109) u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5803 u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3528,Z6824,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3799,(R Z7013 u111 111),(R u4 Z158 4)⟩,⟨Z1129,Z4977,(R (R Z7767 u64 64) u111 111),Z1129⟩,⟨(R u46 Z1935 46),(R Z5454 u91 91),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2755 53),Z6074,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4171 u86 86),(R Z7172 u64 64),(R u68 Z361 68)⟩,⟨Z1319,(R (R Z5092 u86 86) u91 91),Z1319,Z1319⟩,⟨(R Z2082 u120 120),(R (R Z5559 u45 45) u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2951 57),(R Z6492 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R (R Z4390 u45 45) u109 109),Z7365,(R u80 (R u68 Z590 68) 80)⟩,⟨(R u14 Z1508 14),Z5207,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2269,(R (R (R Z5729 u45 45) u109 109) u124 124),Z2269,Z2269⟩,⟨(R (R Z3314 u96 96) u120 120),Z6736,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z888,Z4656,Z7647,Z888⟩,⟨Z1734,(R Z5311 u124 124),Z1734,Z1734⟩,⟨Z2609,(R (R Z5822 u45 45) u109 109),Z2609,Z2609⟩,⟨Z3575,(R Z6845 u111 111),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,Z6892,(R u1 Z18 1)⟩,⟨(R Z968 u91 91),(R Z4720 u120 120),(R Z7681 u64 64),(R Z968 u91 91)⟩,⟨Z1790,(R (R Z5365 u45 45) u109 109),Z1790,Z1790⟩,⟨Z2666,(R Z5853 u120 120),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z3860,(R Z7067 u64 64),(R u65 Z202 65)⟩,⟨Z1172,(R (R (R Z5032 u45 45) u109 109) u120 120),(R Z7820 u111 111),Z1172⟩,⟨Z1981,(R Z5479 u91 91),Z1981,Z1981⟩,⟨(R u53 Z2821 53),Z6186,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4220,Z7242,(R u65 Z424 65)⟩,⟨Z1358,(R (R Z5135 u86 86) u124 124),Z1358,Z1358⟩,⟨Z2171,Z5656,Z2171,Z2171⟩,⟨(R u57 Z3013 57),Z6549,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z705,(R (R Z4522 u45 45) u109 109),(R Z7521 u64 64),Z705⟩,⟨(R u32 Z1554 32),Z5234,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 (R u14 Z2367 14) 46),(R (R Z5766 u45 45) u109 109),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨Z3386,(R Z6761 u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3716,(R Z6929 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4929 u45 45) u109 109),Z7706,(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),Z5401,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2715 u120 120),Z5914,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3884,(R Z7117 u64 64),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5053 u120 120),(R (R Z7852 u64 64) u111 111),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2027 u111 111),(R Z5501 u91 91),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2914 57),(R Z6282 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z512,Z4290,(R Z7269 u111 111),Z512⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5158 u86 86),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2198,(R (R Z5681 u45 45) u109 109),Z2198,Z2198⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6630,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u80 Z737 80),(R Z4574 u120 120),Z7578,(R u80 Z737 80)⟩,⟨Z1572,Z5275,Z1572,Z1572⟩,⟨Z2459,(R Z5786 u124 124),Z2459,Z2459⟩,⟨Z3488,Z6796,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,Z6983,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4958 u45 45) u91 91) u109 109),(R Z7738 u111 111),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),(R (R Z5427 u91 91) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),Z6030,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z327,(R Z4122 u86 86),(R Z7142 u111 111),Z327⟩,⟨(R u121 Z1280 121),(R Z5074 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2056,(R Z5539 u124 124),Z2056,Z2056⟩,⟨(R u121 Z2939 121),Z6414,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4350 u91 91),Z7338,(R u4 Z555 4)⟩,⟨Z1496,(R (R Z5184 u86 86) u124 124),Z1496,Z1496⟩,⟨(R Z2240 u111 111),(R (R Z5709 u45 45) u109 109),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3237,Z6715,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4624 u45 45) u109 109),Z7634,(R u65 Z840 65)⟩,⟨Z1659,(R Z5294 u120 120),Z1659,Z1659⟩,⟨Z2576,(R Z5807 u120 120),Z2576,Z2576⟩,⟨Z3536,Z6829,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3805,(R Z7028 u111 111),(R u68 Z163 68)⟩,⟨Z1135,Z5001,Z7782,Z1135⟩,⟨(R u46 Z1942 46),(R Z5459 u91 91),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2760 53),(R Z6090 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R (R Z4178 u86 86) u124 124),Z7183,(R u80 (R u68 Z371 68) 80)⟩,⟨Z1326,(R (R (R Z5099 u86 86) u91 91) u124 124),Z1326,Z1326⟩,⟨(R u121 Z2117 121),(R (R (R Z5563 u45 45) u109 109) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2955 57),Z6502,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4407 u120 120),(R Z7385 u111 111),(R Z625 u45 45)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5213 u91 91),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2275,(R Z5744 u124 124),Z2275,Z2275⟩,⟨Z3319,Z6740,Z3319,Z3319⟩⟩,⟨⟨Z905,(R Z4682 u124 124),Z7654,Z905⟩,⟨Z1744,(R Z5317 u91 91),Z1744,Z1744⟩,⟨Z2623,(R (R Z5826 u45 45) u109 109),Z2623,Z2623⟩,⟨Z3589,Z6851,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z6901,(R u65 Z23 65)⟩,⟨(R u4 Z976 4),Z4730,Z7688,(R u4 Z976 4)⟩,⟨Z1802,Z5381,Z1802,Z1802⟩,⟨Z2672,(R Z5859 u120 120),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z212 65),Z3866,Z7089,(R u65 Z212 65)⟩,⟨Z1178,Z5037,Z7825,Z1178⟩,⟨Z1995,(R (R (R Z5483 u45 45) u91 91) u109 109),Z1995,Z1995⟩,⟨(R u117 Z2845 117),Z6202,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4238 u120 120),(R Z7247 u64 64),(R u65 Z431 65)⟩,⟨Z1366,(R Z5141 u86 86),Z1366,Z1366⟩,⟨Z2182,Z5661,Z2182,Z2182⟩,⟨(R u121 Z3037 121),Z6561,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z719,Z4532,Z7540,Z719⟩,⟨(R u32 Z1558 32),(R Z5254 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2409,(R Z5770 u120 120),Z2409,Z2409⟩,⟨Z3415,Z6768,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,Z6959,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),Z4936,Z7713,(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),Z5410,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z5963,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z281,(R Z3963 u124 124),Z7122,Z281⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5059 u86 86),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2032,(R (R Z5506 u91 91) u124 124),Z2032,Z2032⟩,⟨(R u57 Z2922 57),Z6358,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z518,(R Z4303 u124 124),(R Z7284 u111 111),Z518⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z5165 u45 45) u86 86) u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2215,(R (R Z5685 u45 45) u109 109),Z2215,Z2215⟩,⟨Z3197,Z6654,Z3197,Z3197⟩⟩,⟨⟨Z748,Z4582,(R Z7587 u64 64),Z748⟩,⟨Z1599,Z5280,Z1599,Z1599⟩,⟨(R u80 Z2499 80),(R (R Z5790 u45 45) u109 109),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3495,Z6806,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3786,Z6990,(R u4 Z148 4)⟩,⟨Z1087,(R (R Z4963 u91 91) u124 124),Z7749,Z1087⟩,⟨(R u117 Z1903 117),(R Z5443 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z6046,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z332,(R Z4142 u86 86),(R Z7151 u64 64),Z332⟩,⟨Z1300,(R Z5081 u86 86),Z1300,Z1300⟩,⟨Z2061,(R Z5547 u120 120),Z2061,Z2061⟩,⟨(R u121 Z2943 121),Z6453,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4358 u91 91) u124 124),Z7344,(R u68 Z574 68)⟩,⟨Z1500,(R (R Z5189 u86 86) u120 120),Z1500,Z1500⟩,⟨Z2245,Z5720,Z2245,Z2245⟩,⟨Z3259,Z6721,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4638 u45 45) u109 109) u124 124),Z7638,(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),(R Z5300 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2598,(R Z5813 u120 120),Z2598,Z2598⟩,⟨Z3543,Z6833,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3827,Z7040,(R u68 Z167 68)⟩,⟨Z1151,Z5011,(R Z7790 u64 64),Z1151⟩,⟨Z1962,(R Z5463 u91 91),Z1962,Z1962⟩,⟨(R u117 Z2784 117),Z6106,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R Z4187 u86 86),Z7217,(R u80 (R u68 Z378 68) 80)⟩,⟨Z1331,(R Z5104 u86 86),Z1331,Z1331⟩,⟨(R Z2131 u109 109),Z5570,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2979 121),(R Z6522 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4418,(R (R Z7396 u64 64) u111 111),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z5218 u91 91) u120 120),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2290,(R Z5749 u120 120),Z2290,Z2290⟩,⟨Z3341,Z6746,Z3341,Z3341⟩⟩,⟨⟨(R Z915 u86 86),Z4690,(R Z7659 u64 64),(R Z915 u86 86)⟩,⟨Z1752,(R (R Z5323 u91 91) u120 120),Z1752,Z1752⟩,⟨Z2644,(R (R Z5830 u45 45) u109 109),Z2644,Z2644⟩,⟨Z3595,Z6863,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3616,(R (R Z6882 u64 64) u111 111),(R u1 Z11 1)⟩,⟨Z940,(R Z4699 u124 124),Z7671,Z940⟩,⟨Z1763,Z5338,Z1763,Z1763⟩,⟨Z2649,(R (R (R Z5835 u45 45) u109 109) u124 124),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z172 68),Z3833,Z7056,(R u68 Z172 68)⟩,⟨Z1160,(R (R Z5021 u45 45) u109 109),Z7803,Z1160⟩,⟨(R Z1972 u110 110),(R (R Z5470 u91 91) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2808 53),Z6142,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4198,Z7228,(R u1 Z395 1)⟩,⟨Z1338,(R (R Z5111 u86 86) u120 120),Z1338,Z1338⟩,⟨(R u46 Z2141 46),Z5576,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3000 57),Z6533,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4490,Z7503,(R u46 (R u14 Z659 14) 46)⟩,⟨Z1533,Z5225,Z1533,Z1533⟩,⟨(R u46 Z2360 46),(R Z5757 u120 120),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3357,Z6752,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3683,(R Z6914 u111 111),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R (R (R Z4913 u45 45) u86 86) u109 109),Z7695,(R u4 Z986 4)⟩,⟨Z1815,(R (R Z5390 u45 45) u109 109),Z1815,Z1815⟩,⟨Z2680,(R Z5865 u120 120),Z2680,Z2680⟩⟩,⟨⟨Z225,Z3876,Z7107,Z225⟩,⟨(R u32 Z1184 32),(R Z5043 u120 120),Z7835,(R u32 Z1184 32)⟩,⟨Z2009,(R (R Z5490 u91 91) u120 120),Z2009,Z2009⟩,⟨Z2878,Z6226,Z2878,Z2878⟩⟩,⟨⟨Z476,(R Z4244 u124 124),(R Z7254 u111 111),Z476⟩,⟨Z1398,(R (R (R Z5149 u45 45) u86 86) u109 109),Z1398,Z1398⟩,⟨(R Z2187 u110 110),Z5666,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3073 u64 64),Z6594,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z724,(R Z4542 u124 124),Z7568,Z724⟩,⟨(R u32 Z1563 32),(R Z5265 u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2421,Z5778,Z2421,Z2421⟩,⟨Z3425,Z6773,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3753,Z6972,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4948 u120 120),(R Z7722 u64 64),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),Z5417,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),Z5990,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z306,Z4085,Z7131,Z306⟩,⟨(R u57 Z1244 57),(R (R (R Z5065 u45 45) u86 86) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2042,(R (R Z5524 u45 45) u109 109),Z2042,Z2042⟩,⟨(R u121 Z2931 121),(R Z6390 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z541,(R Z4330 u91 91),(R Z7292 u64 64),Z541⟩,⟨Z1471,(R (R (R Z5170 u45 45) u86 86) u109 109),Z1471,Z1471⟩,⟨Z2225,(R Z5695 u124 124),Z2225,Z2225⟩,⟨(R Z3208 u110 110),Z6682,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),Z4598,(R Z7604 u64 64),(R u80 (R Z806 u78 78) 80)⟩,⟨(R u32 Z1608 32),(R (R Z5286 u45 45) u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5795 u45 45) u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3503,Z6820,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3794,(R Z7008 u64 64),(R u4 Z155 4)⟩,⟨Z1098,Z4972,(R Z7758 u64 64),Z1098⟩,⟨Z1924,(R (R Z5450 u91 91) u120 120),Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z6066,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4158 u45 45) u86 86) u109 109),Z7165,(R u4 Z346 4)⟩,⟨Z1313,(R (R Z5088 u86 86) u91 91),Z1313,Z1313⟩,⟨(R Z2079 u120 120),(R Z5556 u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2948 57),(R Z6482 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4380,Z7353,(R u68 Z586 68)⟩,⟨Z1505,(R (R Z5200 u45 45) u109 109),Z1505,Z1505⟩,⟨Z2266,(R (R Z5726 u45 45) u109 109),Z2266,Z2266⟩,⟨(R (R Z3311 u120 120) u124 124),Z6731,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨Z882,(R (R Z4646 u45 45) u109 109),Z7644,Z882⟩,⟨Z1712,(R Z5308 u120 120),Z1712,Z1712⟩,⟨Z2606,(R (R (R Z5819 u45 45) u109 109) u120 120),Z2606,Z2606⟩,⟨Z3570,Z6839,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,Z6889,(R u1 Z15 1)⟩,⟨(R Z964 u91 91),(R Z4714 u120 120),(R Z7677 u64 64),(R Z964 u91 91)⟩,⟨Z1787,(R Z5359 u120 120),Z1787,Z1787⟩,⟨Z2661,(R Z5839 u120 120),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),Z3854,Z7063,(R u1 Z176 1)⟩,⟨Z1165,Z5028,Z7810,Z1165⟩,⟨(R Z1976 u110 110),(R Z5474 u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2818 53),Z6162,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4214,(R Z7237 u64 64),(R u65 Z418 65)⟩,⟨Z1347,(R (R (R Z5130 u45 45) u86 86) u109 109),Z1347,Z1347⟩,⟨(R u46 Z2154 46),(R Z5584 u124 124),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3010 57),Z6541,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4506,Z7512,(R u46 (R u14 Z671 14) 46)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5231 u120 120),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u46 (R u14 Z2364 14) 46),(R (R Z5763 u45 45) u109 109),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨Z3382,Z6757,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,Z6921,(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R Z4919 u86 86),(R Z7702 u111 111),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5394 u45 45) u109 109) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2696,(R (R Z5870 u120 120) u124 124),Z2696,Z2696⟩⟩,⟨⟨(R u14 Z243 14),Z3881,Z7113,(R u14 Z243 14)⟩,⟨(R u32 Z1196 32),(R Z5048 u124 124),(R Z7846 u111 111),(R u32 Z1196 32)⟩,⟨(R Z2024 u111 111),(R Z5498 u91 91),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2883 u64 64),Z6266,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4254 u91 91),(R Z7262 u111 111),(R Z491 u78 78)⟩,⟨(R u32 Z1406 32),(R Z5155 u86 86),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2193,(R (R Z5672 u45 45) u109 109),Z2193,Z2193⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6618 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u80 Z733 80),(R (R Z4558 u45 45) u109 109),(R Z7575 u111 111),(R u80 Z733 80)⟩,⟨Z1569,Z5270,Z1569,Z1569⟩,⟨Z2454,Z5782,Z2454,Z2454⟩,⟨Z3443,(R Z6778 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R Z6979 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4954 u91 91),(R (R Z7731 u64 64) u111 111),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),(R (R (R Z5423 u45 45) u91 91) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),(R Z6018 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z321,(R Z4108 u120 120),(R Z7136 u64 64),Z321⟩,⟨(R u121 Z1270 121),(R Z5071 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2052,Z5531,Z2052,Z2052⟩,⟨(R u121 Z2936 121),Z6406,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z546,(R (R (R Z4338 u45 45) u91 91) u109 109),Z7333,Z546⟩,⟨Z1479,(R Z5177 u86 86),Z1479,Z1479⟩,⟨(R Z2237 u111 111),(R Z5703 u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3233 u64 64),(R Z6710 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u80 (R Z810 u78 78) 80) u96 96),Z4620,(R (R Z7631 u64 64) u111 111),(R (R u80 (R Z810 u78 78) 80) u96 96)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z5290 u45 45) u109 109),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5804 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3530,(R Z6826 u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3800,(R Z7015 u64 64),(R u68 Z160 68)⟩,⟨Z1130,Z4978,(R Z7768 u64 64),Z1130⟩,⟨Z1937,(R Z5455 u91 91),Z1937,Z1937⟩,⟨(R u53 Z2756 53),Z6077,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R (R Z4174 u86 86) u120 120),Z7176,(R u80 (R u68 Z365 68) 80)⟩,⟨Z1320,(R (R Z5093 u86 86) u91 91),Z1320,Z1320⟩,⟨Z2083,(R (R Z5560 u45 45) u109 109),Z2083,Z2083⟩,⟨(R u57 Z2952 57),Z6493,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4392 u45 45) u109 109),(R Z7367 u111 111),(R u68 Z592 68)⟩,⟨Z1509,(R Z5210 u91 91),Z1509,Z1509⟩,⟨Z2270,(R (R Z5730 u45 45) u109 109),Z2270,Z2270⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z6737,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z892,(R Z4677 u120 120),(R Z7649 u111 111),Z892⟩,⟨Z1735,Z5312,Z1735,Z1735⟩,⟨Z2610,(R (R Z5823 u45 45) u109 109),Z2610,Z2610⟩,⟨Z3577,Z6846,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z6895,(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z4722 u124 124),(R Z7685 u111 111),(R Z969 u91 91)⟩,⟨Z1796,(R Z5370 u124 124),Z1796,Z1796⟩,⟨Z2667,Z5855,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z206 65),Z3861,Z7083,(R u65 Z206 65)⟩,⟨Z1174,(R (R (R Z5033 u45 45) u109 109) u124 124),Z7821,Z1174⟩,⟨Z1982,(R Z5480 u91 91),Z1982,Z1982⟩,⟨(R u53 Z2822 53),Z6193,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4222 u45 45) u109 109),Z7243,(R u65 Z427 65)⟩,⟨Z1363,(R Z5136 u86 86),Z1363,Z1363⟩,⟨Z2176,Z5657,Z2176,Z2176⟩,⟨(R u57 Z3014 57),Z6550,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z716,(R (R Z4524 u45 45) u109 109),Z7525,Z716⟩,⟨(R u32 Z1555 32),Z5247,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 (R u14 Z2368 14) 46),(R (R Z5767 u45 45) u109 109),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨Z3390,Z6762,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3719,(R Z6931 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z4930,Z7707,(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),(R Z5404 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2716 u124 124),Z5954,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z277 u86 86),Z3886,Z7118,(R Z277 u86 86)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5054 u124 124),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R Z2028 u111 111),(R Z5502 u91 91),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2916 57),(R Z6284 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z514,Z4291,(R Z7275 u111 111),Z514⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5161 u86 86) u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2202,(R (R Z5682 u45 45) u109 109),Z2202,Z2202⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6634,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u80 Z739 80),(R Z4576 u120 120),Z7579,(R u80 Z739 80)⟩,⟨Z1593,Z5276,Z1593,Z1593⟩,⟨(R u46 Z2465 46),(R Z5787 u124 124),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3489,Z6798,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3780,Z6985,(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),(R Z4959 u91 91),(R Z7740 u64 64),(R u117 Z1067 117)⟩,⟨Z1871,(R (R Z5428 u91 91) u124 124),Z1871,Z1871⟩,⟨(R u117 Z2742 117),Z6034,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z328,(R Z4124 u86 86),Z7143,Z328⟩,⟨(R Z1282 u91 91),(R Z5076 u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2057,Z5540,Z2057,Z2057⟩,⟨(R u121 Z2940 121),Z6418,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4354 u91 91) u120 120),(R Z7340 u111 111),(R u4 Z560 4)⟩,⟨Z1497,(R Z5185 u86 86),Z1497,Z1497⟩,⟨(R Z2241 u111 111),(R Z5713 u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3244,Z6718,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4626 u45 45) u109 109),Z7635,(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5297,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,(R Z5808 u124 124),Z2581,Z2581⟩,⟨Z3538,Z6830,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3806,(R Z7030 u64 64),(R u68 Z164 68)⟩,⟨Z1137,Z5003,(R Z7784 u111 111),Z1137⟩,⟨Z1951,(R (R Z5460 u91 91) u120 120),Z1951,Z1951⟩,⟨(R u53 Z2761 53),Z6094,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4179 u86 86) u124 124),(R Z7185 u111 111),(R u68 Z372 68)⟩,⟨Z1328,(R (R Z5100 u86 86) u91 91),Z1328,Z1328⟩,⟨(R u121 Z2119 121),(R (R Z5564 u45 45) u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2956 57),Z6506,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z637,(R Z4410 u124 124),(R Z7387 u64 64),Z637⟩,⟨(R u32 Z1513 32),(R (R (R Z5214 u45 45) u91 91) u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2279,Z5745,Z2279,Z2279⟩,⟨Z3325,Z6742,Z3325,Z3325⟩⟩,⟨⟨(R Z911 u86 86),(R Z4683 u124 124),Z7655,(R Z911 u86 86)⟩,⟨Z1746,(R (R (R Z5319 u45 45) u91 91) u109 109),Z1746,Z1746⟩,⟨Z2634,(R (R Z5827 u45 45) u109 109),Z2634,Z2634⟩,⟨Z3591,(R Z6853 u111 111),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,Z6905,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z4904 u86 86),Z7689,(R u4 Z978 4)⟩,⟨Z1805,(R (R Z5382 u45 45) u109 109),Z1805,Z1805⟩,⟨Z2673,(R Z5860 u124 124),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z213 65),Z3868,Z7095,(R u65 Z213 65)⟩,⟨Z1179,(R Z5038 u120 120),(R Z7826 u64 64),Z1179⟩,⟨Z1998,(R (R (R (R Z5484 u45 45) u91 91) u109 109) u120 120),Z1998,Z1998⟩,⟨(R u117 Z2846 117),Z6206,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z436,(R Z4239 u120 120),Z7248,Z436⟩,⟨Z1367,(R Z5143 u86 86),Z1367,Z1367⟩,⟨(R Z2183 u110 110),Z5662,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3039 121),(R Z6565 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z720,Z4536,(R Z7556 u64 64),Z720⟩,⟨(R u32 Z1559 32),Z5259,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2411,Z5774,Z2411,Z2411⟩,⟨Z3417,Z6769,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,Z6962,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4937 u91 91),(R Z7715 u111 111),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z5413 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z5966,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z289,Z4057,Z7123,Z289⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5061 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2033,(R (R Z5507 u91 91) u124 124),Z2033,Z2033⟩,⟨(R u57 Z2927 57),Z6361,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z523,Z4306,Z7285,Z523⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5166 u45 45) u86 86) u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2217,(R (R Z5686 u45 45) u109 109),Z2217,Z2217⟩,⟨Z3199,(R Z6662 u111 111),Z3199,Z3199⟩⟩,⟨⟨(R Z757 u111 111),Z4583,Z7588,(R Z757 u111 111)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5281 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u80 Z2500 80),(R (R Z5791 u45 45) u109 109),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3496,Z6809,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3787,(R Z6991 u64 64),(R u4 Z149 4)⟩,⟨Z1088,(R Z4964 u91 91),(R Z7751 u111 111),Z1088⟩,⟨(R u117 Z1907 117),(R Z5444 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),Z6050,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,(R Z4143 u86 86),(R Z7157 u64 64),Z334⟩,⟨Z1302,(R (R Z5084 u86 86) u120 120),Z1302,Z1302⟩,⟨Z2065,(R Z5548 u124 124),Z2065,Z2065⟩,⟨(R u121 Z2944 121),Z6454,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R (R Z4359 u91 91) u124 124),Z7347,(R u80 (R u68 Z577 68) 80)⟩,⟨(R u32 Z1501 32),(R (R Z5190 u86 86) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2247,(R Z5721 u120 120),Z2247,Z2247⟩,⟨(R Z3260 u111 111),Z6722,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4639 u45 45) u109 109) u124 124),(R Z7640 u111 111),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5302,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2599,(R Z5814 u124 124),Z2599,Z2599⟩,⟨Z3563,Z6834,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3828,Z7042,(R u68 Z168 68)⟩,⟨Z1153,(R (R Z5013 u45 45) u109 109),(R (R Z7795 u64 64) u111 111),Z1153⟩,⟨Z1963,(R Z5464 u91 91),Z1963,Z1963⟩,⟨(R u117 Z2785 117),Z6125,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4188 u86 86),Z7221,(R u68 Z379 68)⟩,⟨Z1334,(R Z5105 u86 86),Z1334,Z1334⟩,⟨Z2136,Z5571,Z2136,Z2136⟩,⟨(R u121 Z2980 121),Z6526,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4470,(R Z7397 u64 64),(R (R Z649 u78 78) u109 109)⟩,⟨(R u14 Z1517 14),(R (R Z5219 u91 91) u124 124),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2291 u124 124),(R Z5750 u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3351,(R Z6747 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z916 u86 86),Z4692,Z7661,(R Z916 u86 86)⟩,⟨Z1755,(R Z5325 u91 91),Z1755,Z1755⟩,⟨Z2645,(R (R Z5831 u45 45) u109 109),Z2645,Z2645⟩,⟨Z3596,(R Z6871 u111 111),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35026 ok35026)
