import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s27850 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 10773096719422698307588) (lf 8412724190796216795166) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5973352521) (lf 8855473106447699329120) (lf 5973352521) (lf 5973352521)) (node (lf 16980484325) (lf 103365904662576) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812062219) (lf 14362402902) (lf 1812062219) (lf 1812062219)) (node (lf 33538124898341) (lf 8412634127599762243630) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192777) (lf 1859804) (lf 62128917192777) (lf 62128917192777)) (lf 2040053)) (node (node (lf 10403094675) (lf 1135024762768031830) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328744) (lf 13825114190) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 15101305037) (lf 90169483231246) (lf 15101305037) (lf 15101305037)) (lf 3244301)) (node (node (lf 33537319477261) (lf 1117005965339246620) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216705583) (lf 8855446073854818779212) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243913) (lf 96767089967126) (lf 62129454243913) (lf 62129454243913)) (lf 3162439))) (node (node (node (lf 1204359) (lf 139646432673799) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 8412499018511429255212) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980291) (lf 1022398488668962828) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 107764756545596) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000833945388945089052676) (lf 16912523388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 112162668904506) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544308436063486623764) (lf 7969669056758351577100) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 13872496542763149099064)) (node (node (lf 10256777031044749778950) (lf 1144046255673950320) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 103366442385556) (lf 17046683732) (lf 103366442385556) (lf 103366442385556)) (node (lf 1576312651909808158) (lf 127552879132686) (lf 1576312651909808158) (lf 1576312651909808158)) (lf 3293463)) (node (node (lf 17044242358287) (lf 1117018059967332380) (lf 17044242358287) (lf 17044242358287)) (node (lf 13356277955) (lf 1080977167783460942) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803301) (lf 8560009910810986151962) (lf 136905372803301) (lf 136905372803301)) (lf 3539285))) (node (node (node (lf 122887) (lf 1144001175697211422) (lf 122887) (lf 122887)) (node (lf 7046832169) (lf 7896125292435443646508) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849541) (lf 1022405086409916438) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312605488510795824) (lf 13153992772) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113811198713999) (lf 1144026464598868044) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943850287122169894) (lf 9371864826031473524794) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 118761685827734) (lf 792710505600253964) (lf 118761685827734) (lf 118761685827734)) (lf 1711436586065690684)) (node (node (lf 3825475609) (lf 11677319196) (lf 3825475609) (lf 3825475609)) (node (lf 1405189058262794264) (lf 136354743648356) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1876195) (lf 990879888884105236) (lf 1876195) (lf 1876195)) (lf 3162407)) (node (node (lf 87421577519247) (lf 112160789856286) (lf 87421577519247) (lf 87421577519247)) (node (lf 918844288368394372) (lf 9150666037728258162766) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 892971) (lf 91270202834976) (lf 892971) (lf 892971)) (lf 3506533))) (node (node (node (lf 1253511) (lf 12483354682) (lf 1253511) (lf 1253511)) (node (lf 3959808043) (lf 8412553062806469427246) (lf 3959808043) (lf 3959808043)) (node (lf 5302214727) (lf 15235055652) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 15571058792) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 1144027563506122759) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 8486529196882861523002) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136903762043033) (lf 118756651761676) (lf 136903762043033) (lf 136903762043033)) (lf 2089150)) (node (node (lf 102815008776339) (lf 16912449564) (lf 102815008776339) (lf 102815008776339)) (node (lf 104466222637226) (lf 8412643151291691417676) (lf 104466222637226) (lf 104466222637226)) (node (lf 1892455) (lf 9932767252) (lf 1892455) (lf 1892455)) (lf 3277113)) (node (node (lf 123705863954585) (lf 9150503881753393463326) (lf 123705863954585) (lf 123705863954585)) (node (lf 127007486173379) (lf 1117024657037197396) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071986468854513834) (lf 91270471270436) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3424627)))) (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (node (lf 125905692565667) (lf 8486529181489698734110) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 9298240002412830916708) (lf 14564270279) (lf 14564270279)) (node (lf 16980484269) (lf 108863462883376) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624254603) (lf 15033491552) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350157) (lf 927837186387722286) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839167571) (lf 5903624713299868942348) (lf 5839167571) (lf 5839167571)) (lf 8523817079)) (node (node (lf 14161240211) (lf 1144037459580928096) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 126457662455886) (lf 3959840803) (lf 3959840803)) (node (lf 138553499295948) (lf 96766553096206) (lf 138553499295948) (lf 138553499295948)) (lf 3244303)) (node (node (lf 10478020865789331144716) (lf 139646433132572) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819325087) (lf 9150611993433217990732) (lf 12819325087) (lf 12819325087)) (node (lf 62129454227529) (lf 104463671476246) (lf 62129454227529) (lf 62129454227529)) (lf 3440973))) (node (node (node (lf 1335443) (lf 918821194328277022) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 9371783753541599313964) (lf 15503515811) (lf 15503515811)) (node (lf 1695947) (lf 1022424876948422668) (lf 1695947) (lf 1695947)) (node (lf 16175194319) (lf 14765490236) (lf 16175194319) (lf 16175194319))) (node (node (lf 112711552868493) (lf 17046741118) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884109) (lf 123157785346106) (lf 130304812884109) (lf 130304812884109)) (node (lf 1761367) (lf 6789095450437302304780) (lf 1761367) (lf 1761367)) (lf 136905574121688)) (node (node (lf 118208171532435) (lf 918821190502694940) (lf 118208171532435) (lf 118208171532435)) (node (lf 134153036398740) (lf 131955757547606) (lf 134153036398740) (lf 134153036398740)) (node (lf 6510288929) (lf 5903651739295679725588) (lf 6510288929) (lf 6510288929)) (lf 3490077)) (node (node (lf 2080595983) (lf 1144040757645852700) (lf 2080595983) (lf 2080595983)) (node (lf 14161600707) (lf 8855401038958056620110) (lf 14161600707) (lf 14161600707)) (node (lf 136904835899561) (lf 96767358402586) (lf 136904835899561) (lf 136904835899561)) (lf 3211609))) (node (node (node (lf 1171591) (lf 927836090164428844) (lf 1171591) (lf 1171591)) (node (lf 12416524455) (lf 1144008871808499756) (lf 12416524455) (lf 12416524455)) (node (lf 121509793800333) (lf 15234940950) (lf 121509793800333) (lf 121509793800333)) (node (lf 1085498367919587504) (lf 127556503011396) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7600770206283894702214) (lf 963883575726948359) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155303) (lf 8855364999165921312826) (lf 105015240155303) (lf 105015240155303)) (node (lf 66526426882133) (lf 7969840193544191967244) (lf 66526426882133) (lf 66526426882133)) (lf 139104127525053)) (node (node (lf 10805780631) (lf 1035923578652311580) (lf 10805780631) (lf 10805780631)) (node (lf 2039993) (lf 136354877866086) (lf 2039993) (lf 2039993)) (node (lf 1876069) (lf 91269397528596) (lf 1876069) (lf 1876069)) (lf 3375405)) (node (node (lf 720663361889681550) (lf 123155906297886) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1026932878649892996) (lf 9372081009808703979598) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 614443) (lf 990895282852429856) (lf 614443) (lf 614443)) (lf 3457383))) (node (node (node (lf 1253509) (lf 1116994971229945914) (lf 1253509) (lf 1253509)) (node (lf 11611234467) (lf 113261375242286) (lf 11611234467) (lf 11611234467)) (node (lf 113813011087502) (lf 15235219512) (lf 113813011087502) (lf 113813011087502)) (lf 2007251)) (node (node (lf 10805715087) (lf 139646903238740) (lf 10805715087) (lf 10805715087)) (node (lf 62125695688745) (lf 9372026955618059157562) (lf 62125695688745) (lf 62125695688745)) (node (lf 1008925627905540248) (lf 81373390077966) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227907)) (node (node (lf 12550660251) (lf 963882476215304220) (lf 12550660251) (lf 12550660251)) (node (lf 1548349) (lf 9298086866831360507980) (lf 1548349) (lf 1548349)) (node (lf 108203214755541699262988326) (lf 127553281785876) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440955)) (node (node (lf 123156108132504) (lf 8412643126002923978782) (lf 123156108132504) (lf 123156108132504)) (node (lf 8486430125394151096454) (lf 9150593984532266614870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194637) (lf 108862657576996) (lf 7584194637) (lf 7584194637)) (lf 3424633)))) (node (node (node (node (lf 548875) (lf 136348368306183) (lf 548875) (lf 548875)) (node (lf 8412490009117514285188) (lf 9371981904228622581790) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 9298240003512342544486) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 127555160834096) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 15435874309) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238057828838834188) (lf 8412679163596036030510) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134467) (lf 6936642381429482881036) (lf 14430134467) (lf 14430134467)) (lf 8523800663)) (node (node (lf 10182728842672787832836) (lf 1117019159478976517) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685090965) (lf 139651802185806) (lf 12685090965) (lf 12685090965)) (node (lf 8523620431) (lf 104463134605326) (lf 8523620431) (lf 8523620431)) (lf 3178773)) (node (node (lf 34636831121435) (lf 1117010363385823260) (lf 34636831121435) (lf 34636831121435)) (node (lf 140200551866527) (lf 9298194953222417596492) (lf 140200551866527) (lf 140200551866527)) (node (lf 66528037642313) (lf 118757322850326) (lf 66528037642313) (lf 66528037642313)) (lf 3211601))) (node (node (node (lf 106501) (lf 963857190602063902) (lf 106501) (lf 106501)) (node (lf 2751782949) (lf 117659287601196) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1022401787338113038) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 972881979022901310) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828891648401540) (lf 963882479369502796) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486540) (lf 136351925076026) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511405016791359471638) (lf 84671790792716) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 136904768684216)) (node (node (lf 1253401) (lf 1035914782559158300) (lf 1253401) (lf 1253401)) (node (lf 12819161239) (lf 125359358771296) (lf 12819161239) (lf 12819161239)) (node (lf 123709890961569) (lf 693635711844433940) (lf 123709890961569) (lf 123709890961569)) (lf 3244321)) (node (node (lf 4228112407) (lf 1144050653250650140) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 9150593980134220103758) (lf 55531042021443) (lf 55531042021443)) (node (lf 9150666052579048063144) (lf 104463939911706) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3318163))) (node (node (node (lf 335877) (lf 11678031918) (lf 335877) (lf 335877)) (node (lf 15637749925) (lf 9371981911925203976236) (lf 15637749925) (lf 15637749925)) (node (lf 1062970472097464460) (lf 15234973722) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974965) (lf 1044956073117417542) (lf 974965) (lf 974965))) (node (node (lf 1187857) (lf 1026933973664432206) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 963872580610719802) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526963769429) (lf 7969849200743446724620) (lf 66526963769429) (lf 66526963769429)) (lf 139104060407996)) (node (node (lf 12416393365) (lf 13825064988) (lf 12416393365) (lf 12416393365)) (node (lf 34638576115755) (lf 138554572243056) (lf 34638576115755) (lf 34638576115755)) (node (lf 107598678076771388835266596) (lf 103364025614356) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457327)) (node (node (lf 855771350710796430) (lf 136350046027806) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 56630687948871) (lf 1035951066443415636) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 7969849211738563002400) (lf 1941707) (lf 1941707)) (lf 3506539))) (node (node (node (lf 1384593) (lf 13825515598) (lf 1384593) (lf 1384593)) (node (lf 12550791339) (lf 125356003328046) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412365) (lf 1022425980218163268) (lf 53331750412365) (lf 53331750412365)) (lf 8389599349)) (node (node (lf 11879587985) (lf 1008923973335646294) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 117661435084876) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1117015867454455960) (lf 990874390923231246) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3383707)) (node (node (lf 18143888236565) (lf 1080976068271767580) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570745373) (lf 1080976068271833164) (lf 68723570745373) (lf 68723570745373)) (node (lf 131407143297191) (lf 8559982887014198624278) (lf 131407143297191) (lf 131407143297191)) (lf 3350935)) (node (node (lf 2617548835) (lf 9298086841542593069086) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 9150621006130030886998) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 6789194543922755797030) (lf 7315693613) (lf 7315693613)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 117653515763719) (lf 1204357) (lf 1204357)) (node (lf 10847144904496058220550) (lf 9372080983420424912926) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5167996939) (lf 9372081023002843512934) (lf 5167996939) (lf 5167996939)) (node (lf 8523735143) (lf 118759604551736) (lf 8523735143) (lf 8523735143))) (node (node (lf 42333143965709) (lf 16643981317) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460059301) (lf 8855464071760653877294) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933972369477) (lf 81373255860236) (lf 48933972369477) (lf 48933972369477)) (lf 13872496543863466164312)) (node (node (lf 1237015) (lf 1144040758115811430) (lf 1237015) (lf 1237015)) (node (lf 12684927125) (lf 15435874388) (lf 12684927125) (lf 12684927125)) (node (lf 5839118367) (lf 108861181181966) (lf 5839118367) (lf 5839118367)) (lf 3162391)) (node (node (lf 2214846487) (lf 1080987063388209180) (lf 2214846487) (lf 2214846487)) (node (lf 140200551768223) (lf 9372062994310682837068) (lf 140200551768223) (lf 140200551768223)) (node (lf 136904835916005) (lf 6936696432321592819738) (lf 136904835916005) (lf 136904835916005)) (lf 3391829))) (node (node (node (lf 1155205) (lf 1035914784640122910) (lf 1155205) (lf 1155205)) (node (lf 3288670245) (lf 131952938975276) (lf 3288670245) (lf 3288670245)) (node (lf 12248998395249496195084) (lf 1022405086275698708) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1974385) (lf 127556100358206) (lf 1974385) (lf 1974385))) (node (node (lf 81605370651179753903570950) (lf 1035940073541779532) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637904994343) (lf 7896125300132025040954) (lf 34637904994343) (lf 34637904994343)) (node (lf 118211661586583) (lf 7969714092754625363980) (lf 118211661586583) (lf 118211661586583)) (lf 2072701)) (node (node (lf 5972893719) (lf 1144001175226662940) (lf 5972893719) (lf 5972893719)) (node (lf 104465954029718) (lf 138553498501216) (lf 104465954029718) (lf 104465954029718)) (node (lf 15101296800) (lf 6789122476433113088020) (lf 15101296800) (lf 15101296800)) (lf 3195173)) (node (node (lf 105014166282395) (lf 8855220868584682405918) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681079912863791333380) (lf 9150611994532729618510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150666052578913616040) (lf 118757591285786) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375461))) (node (node (node (lf 598041) (lf 1035923578652311559) (lf 598041) (lf 598041)) (node (lf 8560118009301034123428) (lf 102266258800686) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535523139655) (lf 124809335013408) (lf 44535523139655) (lf 44535523139655)) (node (lf 974931) (lf 1802320) (lf 974931) (lf 974931))) (node (node (lf 5435957263) (lf 1117005966212005966) (lf 5435957263) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 8855401027962940342330) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103972048137830297584074776) (lf 107761535320076) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 8523735103)) (node (node (lf 14564139161) (lf 15301640220) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 139654889193596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003074085041039229092) (lf 107762072190996) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195187)) (node (node (lf 87046200935750735069642768) (lf 8265060166213724373022) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821735768226848774) (lf 1080990361923141716) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958059) (lf 990910676015448096) (lf 1958059) (lf 1958059)) (lf 3441009))) (node (node (node (lf 1646761) (lf 1106004) (lf 1646761) (lf 1646761)) (node (lf 6862972516324592599178) (lf 138550143057966) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843434513) (lf 15235334214) (lf 62127843434513) (lf 62127843434513)) (lf 8389566549)) (node (node (lf 1812111379) (lf 1035945571099918422) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849681) (lf 131955086458956) (lf 132503030849681) (lf 132503030849681)) (node (lf 14765670554) (lf 6493974567954688507918) (lf 14765670554) (lf 14765670554)) (lf 3260681)) (node (node (lf 33537051025429) (lf 113255335444508) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091053) (lf 9150548943038434689100) (lf 16980091053) (lf 16980091053)) (node (lf 1908841) (lf 7969714098252183502870) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 11476967587) (lf 8486466131094915432478) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 9372026971011221946454) (lf 7047028807) (lf 7047028807)) (node (lf 16175177957) (lf 101166210285606) (lf 16175177957) (lf 16175177957)) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 8855446048566051340318) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094345) (lf 9150666047623862812768) (lf 7047094345) (lf 7047094345)) (node (lf 15906676941) (lf 104465416306736) (lf 15906676941) (lf 15906676941))) (node (node (lf 9597722763) (lf 15033171973) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 8486421103894734667822) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 15571116136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16980549861)) (node (node (lf 14161191059) (lf 1144031962022789206) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 117661569302606) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16980386013) (lf 7305658328797149446158) (lf 16980386013) (lf 16980386013)) (lf 3260685)) (node (node (lf 33537050976269) (lf 117653516222492) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705567) (lf 9150593979034708475980) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129454243881) (lf 101165136543766) (lf 62129454243881) (lf 62129454243881)) (lf 3227975))) (node (node (node (lf 1204363) (lf 10603446277) (lf 1204363) (lf 1204363)) (node (lf 15503532199) (lf 102266124582956) (lf 15503532199) (lf 15503532199)) (node (lf 1679563) (lf 1022401787203895308) (lf 1679563) (lf 1679563)) (node (lf 7449731119) (lf 108864268189756) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017446539126980612) (lf 16912449543) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812916909) (lf 113262180548666) (lf 130304812916909) (lf 130304812916909)) (node (lf 102762974708232082422267924) (lf 82472767504396) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 136905641238745)) (node (node (lf 10256777031044682629126) (lf 1144046255808168048) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 134153036562596) (lf 123159664394326) (lf 134153036562596) (lf 134153036562596)) (node (lf 1576329145255313438) (lf 5903633724897170210836) (lf 1576329145255313438) (lf 1576329145255313438)) (lf 3326231)) (node (node (lf 34636696870935) (lf 1144039658134208540) (lf 34636696870935) (lf 34636696870935)) (node (lf 13624713411) (lf 1117005965339295822) (lf 13624713411) (lf 13624713411)) (node (lf 132506789388489) (lf 87971265249306) (lf 132506789388489) (lf 132506789388489)) (lf 3359063))) (node (node (node (lf 188423) (lf 1144001175831429150) (lf 188423) (lf 188423)) (node (lf 7046897705) (lf 8855364991469339918380) (lf 7046897705) (lf 7046897705)) (node (lf 112713566560397) (lf 1022425977131155478) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192074417) (lf 8560262135479863541828) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113810124955787) (lf 113258623828046) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943850287122169870) (lf 927843783457488954) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118211594469526) (lf 990888684440387596) (lf 118211594469526) (lf 118211594469526)) (lf 14020088513050675347516)) (node (node (lf 5972959257) (lf 927837185984806940) (lf 5972959257) (lf 5972959257)) (node (lf 1405189058262794264) (lf 138553766936676) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1892579) (lf 87970862596116) (lf 1892579) (lf 1892579)) (lf 3211559)) (node (node (lf 105014032031895) (lf 113260301500446) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412634141899923931268) (lf 9298239990318203011150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909387) (lf 792721500716531744) (lf 909387) (lf 909387)) (lf 3539301))) (node (node (node (lf 1384583) (lf 927843786880041018) (lf 1384583) (lf 1384583)) (node (lf 3959775267) (lf 8486340039101441851438) (lf 3959775267) (lf 3959775267)) (node (lf 5302181903) (lf 15235072038) (lf 5302181903) (lf 5302181903)) (lf 679987)) (node (node (lf 5436088337) (lf 117656670355540) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 8855464078357723643962) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136904298930377) (lf 1044956069225103372) (lf 136904298930377) (lf 136904298930377)) (lf 17114710206)) (node (node (lf 10671579283) (lf 17046683676) (lf 10671579283) (lf 10671579283)) (node (lf 104466222637210) (lf 8486430127586663841868) (lf 104466222637210) (lf 104466222637210)) (node (lf 57731273252903) (lf 990910675210141716) (lf 57731273252903) (lf 57731273252903)) (lf 3309881)) (node (node (lf 123705863954577) (lf 927828390294700062) (lf 123705863954577) (lf 123705863954577)) (node (lf 127008023044291) (lf 1144046255204073556) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941613) (lf 96768029491236) (lf 1941613) (lf 1941613)) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 1105925) (lf 286727) (lf 286727)) (node (lf 15369281699) (lf 8855464062964560855070) (lf 15369281699) (lf 15369281699)) (node (lf 15638012103) (lf 9372026978707803340900) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 11811815472) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403045515) (lf 15301640197) (lf 10403045515) (lf 10403045515)) (node (lf 33538124849165) (lf 8412643134799017001006) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933443) (lf 6051198665889813790732) (lf 5704933443) (lf 5704933443)) (lf 8121147495)) (node (node (lf 945840594210685075) (lf 1117018059967332359) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3959840787) (lf 131955220676686) (lf 3959840787) (lf 3959840787)) (node (lf 6510272591) (lf 101164599672846) (lf 6510272591) (lf 6510272591)) (lf 3260687)) (node (node (lf 1302559) (lf 1026938369496236060) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 9371972922318135263308) (lf 17114325179) (lf 17114325179)) (node (lf 62129454227497) (lf 107762206408726) (lf 62129454227497) (lf 62129454227497)) (lf 3457357))) (node (node (node (lf 1597587) (lf 927828393583034398) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 112161729380396) (lf 15503581351) (lf 15503581351)) (node (lf 13893197963) (lf 1022425976460066828) (lf 13893197963) (lf 13893197963)) (node (lf 16175194287) (lf 127555966140476) (lf 16175194287) (lf 16175194287))) (node (node (lf 774698310208405636) (lf 17046683655) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 125356808634426) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973401671) (lf 6936669403027247153164) (lf 5973401671) (lf 5973401671)) (lf 136905574121656)) (node (node (lf 14429642899) (lf 927828389891653660) (lf 14429642899) (lf 14429642899)) (node (lf 12819308711) (lf 136353804124246) (lf 12819308711) (lf 12819308711)) (node (lf 6510223393) (lf 6493947549655459119124) (lf 6510223393) (lf 6510223393)) (lf 3522845)) (node (node (lf 4228112411) (lf 1117024657037197340) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 9150548944137946316878) (lf 14161633475) (lf 14161633475)) (node (lf 136905372803273) (lf 101165404979226) (lf 136905372803273) (lf 136905372803273)) (lf 3227993))) (node (node (node (lf 1237127) (lf 963864887183458348) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 8855401020266358947884) (lf 15637749927) (lf 15637749927)) (node (lf 1062970472097464516) (lf 1022405086678351898) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507124990128) (lf 972886377069412422) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7600842263877932630150) (lf 963883579015348302) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524477583) (lf 9150512904345811009594) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106603545) (lf 990895281510252556) (lf 48934106603545) (lf 48934106603545)) (lf 139104597410012)) (node (node (lf 12416393367) (lf 12482723868) (lf 12416393367) (lf 12416393367)) (node (lf 16711622825) (lf 138553901154406) (lf 16711622825) (lf 16711622825)) (node (lf 57731139018789) (lf 96766955749396) (lf 57731139018789) (lf 57731139018789)) (lf 3440941)) (node (node (lf 855771900802187414) (lf 125354929586206) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1630279) (lf 1008923970718318676) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 103364830920736) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342697))) (node (node (node (lf 1384581) (lf 13690830853) (lf 1384581) (lf 1384581)) (node (lf 12550774955) (lf 11677630510) (lf 12550774955) (lf 12550774955)) (node (lf 130855776895118) (lf 124809335242812) (lf 130855776895118) (lf 130855776895118)) (lf 1859795)) (node (node (lf 11879456911) (lf 139647037456468) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688721) (lf 9372062984415078187066) (lf 62125695688721) (lf 62125695688721)) (node (lf 1117015867454570648) (lf 5903633721598635327502) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3416479)) (node (node (lf 12550627475) (lf 1008918473160097820) (lf 12550627475) (lf 12550627475)) (node (lf 33539064438813) (lf 9371873843126332932172) (lf 33539064438813) (lf 33539064438813)) (node (lf 108203214782563297027211302) (lf 5903651740395191353366) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473723)) (node (node (lf 123156108132496) (lf 8486430102297896402974) (lf 123156108132496) (lf 123156108132496)) (node (lf 8486466154191170060422) (lf 9371954913417183887446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194605) (lf 118758262374436) (lf 7584194605) (lf 7584194605)) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 229381) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 9150666011339979096094) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9372026979807314968678) (lf 1663051) (lf 1663051)) (node (lf 8523751535) (lf 103366441533496) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624369291) (lf 15436128358) (lf 13624369291) (lf 13624369291)) (node (lf 97318390292645) (lf 9150548926545760272430) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 7231790286609372577804) (lf 14430134419) (lf 14430134419)) (lf 7986798679)) (node (node (lf 83418980732527781374738436) (lf 1117019160351539302) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16443220153) (lf 14362001492) (lf 16443220153) (lf 16443220153)) (node (lf 6510207007) (lf 990899679691046926) (lf 6510207007) (lf 6510207007)) (lf 3195157)) (node (node (lf 2214846491) (lf 1135024762163740700) (lf 2214846491) (lf 2214846491)) (node (lf 12819226783) (lf 9371981929517390020684) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642281) (lf 14765178902) (lf 66528037642281) (lf 66528037642281)) (lf 3244369))) (node (node (node (lf 172037) (lf 963857190736281630) (lf 172037) (lf 172037)) (node (lf 3288670247) (lf 123156845821996) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 1022405085873045518) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718415) (lf 12751339582) (lf 17114718415) (lf 17114718415))) (node (node (lf 1171471) (lf 1026932874152804428) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 138550948364346) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311441748167) (lf 6493974566855176880140) (lf 119311441748167) (lf 119311441748167)) (lf 1024123)) (node (node (lf 1677910037) (lf 1080950779503951900) (lf 1677910037) (lf 1677910037)) (node (lf 12752191654) (lf 126458870415456) (lf 12752191654) (lf 12752191654)) (node (lf 15101296856) (lf 990876590349172756) (lf 15101296856) (lf 15101296856)) (lf 3277089)) (node (node (lf 4228112399) (lf 1144052852273938460) (lf 4228112399) (lf 4228112399)) (node (lf 55531042054213) (lf 9371954909019137376334) (lf 55531042054213) (lf 55531042054213)) (node (lf 8855486620552901755048) (lf 107762474844186) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342687))) (node (node (node (lf 204817) (lf 11678048302) (lf 204817) (lf 204817)) (node (lf 12416589993) (lf 9150666019036560490540) (lf 12416589993) (lf 12416589993)) (node (lf 8707854107422429315212) (lf 1022408385615937568) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 14765572166) (lf 958563) (lf 958563))) (node (node (lf 1140973581) (lf 1035941172919189582) (lf 1140973581) (lf 1140973581)) (node (lf 105015105872015) (lf 1116994970223018042) (lf 105015105872015) (lf 105015105872015)) (node (lf 66526426865737) (lf 104463000387596) (lf 66526426865737) (lf 66526426865737)) (lf 1139544861982818492)) (node (node (lf 14563877013) (lf 688156) (lf 14563877013) (lf 14563877013)) (node (lf 34638576115739) (lf 139654083887216) (lf 34638576115739) (lf 34638576115739)) (node (lf 130307766132901) (lf 7231979442191768993812) (lf 130307766132901) (lf 130307766132901)) (lf 3244337)) (node (node (lf 1318945) (lf 138549069316126) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 1080987063388209236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 104464342564896) (lf 1941675) (lf 1941675)) (lf 3285391))) (node (node (node (lf 1646737) (lf 13825531982) (lf 1646737) (lf 1646737)) (node (lf 11745452171) (lf 126455514972206) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 15235317828) (lf 62127843434573) (lf 62127843434573)) (lf 8121131109)) (node (node (lf 792721505079378060) (lf 1026938371710943318) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 97318524526761) (lf 123158993305676) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832787659) (lf 82472901722126) (lf 14832787659) (lf 14832787659)) (lf 3178761)) (node (node (lf 18143888236557) (lf 1117004865827602460) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 1144026463994544204) (lf 12685107373) (lf 12685107373)) (node (lf 1071984270166999238) (lf 84672461881366) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3547567)) (node (node (lf 2885984291) (lf 1008893184392724510) (lf 2885984291) (lf 2885984291)) (node (lf 4899528773) (lf 9298194958719975735382) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 8560081975002093977638) (lf 8389501005) (lf 8389501005)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 123151744991239) (lf 1335429) (lf 1335429)) (node (lf 10847144907794660253702) (lf 95669054717996) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5302214723) (lf 9298276037806919712880) (lf 5302214723) (lf 5302214723)) (node (lf 7449927759) (lf 14765457464) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217707533) (lf 16644087928) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915728511141) (lf 9150620984139798331438) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972369429) (lf 5682272791614206427148) (lf 48933972369429) (lf 48933972369429)) (lf 13872496543863466164280)) (node (node (lf 10256524826167014998022) (lf 1144040757645852679) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16443220133) (lf 16107044948) (lf 16443220133) (lf 16443220133)) (node (lf 8523538463) (lf 9530114062) (lf 8523538463) (lf 8523538463)) (lf 3211543)) (node (node (lf 34636831121423) (lf 1117015860944044060) (lf 34636831121423) (lf 34636831121423)) (node (lf 1144019321196232862) (lf 9372081008709192351820) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 136905372803303) (lf 720660608143589402) (lf 136905372803303) (lf 136905372803303)) (lf 3424597))) (node (node (node (lf 1220741) (lf 1080950780913909790) (lf 1220741) (lf 1220741)) (node (lf 3825541157) (lf 136350985551916) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386380) (lf 1022420479438716948) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129454063665) (lf 891820483728162884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81605370723237347941498886) (lf 1117004866700378188) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189316623) (lf 8412634134196832010298) (lf 26941189316623) (lf 26941189316623)) (node (lf 118761685926086) (lf 990879888347234316) (lf 118761685926086) (lf 118761685926086)) (lf 1711436586065756268)) (node (node (lf 2214797333) (lf 11543085084) (lf 2214797333) (lf 2214797333)) (node (lf 12752044182) (lf 139653010145376) (lf 12752044182) (lf 12752044182)) (node (lf 15101264032) (lf 6936696429023057936404) (lf 15101264032) (lf 15101264032)) (lf 3227941)) (node (node (lf 88521357582479) (lf 9150368773764572102686) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681115943860034904068) (lf 9371972923417646891086) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909421) (lf 14765211674) (lf 909421) (lf 909421)) (lf 3391845))) (node (node (node (lf 598057) (lf 1116988373152940039) (lf 598057) (lf 598057)) (node (lf 1400875) (lf 7600896323561772761134) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1044959918857977888) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 15570108496) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 1135020364721520718) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 9150548933142830039098) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709622509769) (lf 108861046964236) (lf 123709622509769) (lf 123709622509769)) (lf 14093884496544902529086)) (node (node (lf 1269787) (lf 15435874332) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 927853679062138956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8707908163813707907236) (lf 891794095449096212) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178809)) (node (node (lf 10625756950164884652056) (lf 8412634118803669221406) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 118211393167559) (lf 1117019159478976596) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859787) (lf 118757993938976) (lf 1859787) (lf 1859787)) (lf 3457393))) (node (node (node (lf 7379454317793767374980) (lf 14362001413) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1417261) (lf 139649654702126) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 1859664) (lf 62127843418185) (lf 62127843418185)) (lf 7852564565)) (node (node (lf 3422724115) (lf 1080981567239487574) (lf 3422724115) (lf 3422724115)) (node (lf 132503030833321) (lf 136353133035596) (lf 132503030833321) (lf 132503030833321)) (node (lf 14765605018) (lf 720654011073822734) (lf 14765605018) (lf 14765605018)) (lf 3293449)) (node (node (lf 33537051025421) (lf 1008919572671741980) (lf 33537051025421) (lf 33537051025421)) (node (lf 138551150198956) (lf 9298122895628379537484) (lf 138551150198956) (lf 138551150198956)) (node (lf 62129454243941) (lf 990879889018322966) (lf 62129454243941) (lf 62129454243941)) (lf 3260741)) (node (node (lf 11476983971) (lf 8855401012569777553438) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 9372081014206750490710) (lf 5436416069) (lf 5436416069)) (node (lf 16980517101) (lf 103365233573926) (lf 16980517101) (lf 16980517101)) (lf 3473789))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 548869) (lf 548869)) (node (lf 10773348921001831055364) (lf 9150593953745941037086) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047159881) (lf 9372026976508780085344) (lf 7047159881) (lf 7047159881)) (node (lf 15906676909) (lf 107763951239216) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403029131) (lf 15033475168) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 9150503890549486485550) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901350691461298454544) (lf 78074720927756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2072821)) (node (node (lf 10403111059) (lf 1144031961552699399) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026295952) (lf 123159127523406) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16980353229) (lf 91268994875406) (lf 16980353229) (lf 16980353229)) (lf 3162383)) (node (node (lf 10478020867438799962132) (lf 123151745450012) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 69823216607263) (lf 8486529206778466173004) (lf 69823216607263) (lf 69823216607263)) (node (lf 66527500754985) (lf 103364159832086) (lf 66527500754985) (lf 66527500754985)) (lf 3260743))) (node (node (node (lf 1335435) (lf 10604290078) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 7600896322462261133356) (lf 11745419427) (lf 11745419427)) (node (lf 13758980235) (lf 1022405085738827788) (lf 13758980235) (lf 13758980235)) (node (lf 16175194343) (lf 12617121852) (lf 16175194343) (lf 16175194343))) (node (node (lf 95117487743115) (lf 16912539772) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577741) (lf 12482936890) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308434414017740820) (lf 5903651734897633214476) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 136905641107641)) (node (node (lf 10671562903) (lf 1144050653720461432) (lf 10671562903) (lf 10671562903)) (node (lf 134153036562580) (lf 125358687682646) (lf 134153036562580) (lf 134153036562580)) (node (lf 1843297) (lf 6789077440436839301140) (lf 1843297) (lf 1843297)) (lf 3162395)) (node (node (lf 2080595991) (lf 1080990361923141660) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1144027563506171982) (lf 14161584323) (lf 14161584323)) (node (lf 132506789388457) (lf 90170288537626) (lf 132506789388457) (lf 132506789388457)) (lf 3424599))) (node (node (node (lf 319495) (lf 11543085061) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 9371873825534146887724) (lf 11342766245) (lf 11342766245)) (node (lf 121509793849485) (lf 1022435872735952918) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507124990184) (lf 118760409858116) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 113811198828687) (lf 963883575726948357) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943849737030778894) (lf 7896134307331279798330) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1777753) (lf 96766418878476) (lf 1777753) (lf 1777753)) (lf 1711436585663037500)) (node (node (lf 5973155865) (lf 963865983540641820) (lf 5973155865) (lf 5973155865)) (node (lf 1515689) (lf 139653278580836) (lf 1515689) (lf 1515689)) (node (lf 1859779) (lf 7231862348601457147924) (lf 1859779) (lf 1859779)) (lf 3227943)) (node (node (lf 105014032031887) (lf 10603888670) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026930679425286276) (lf 9372026966613175435342) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909355) (lf 96767761055776) (lf 909355) (lf 909355)) (lf 3359079))) (node (node (node (lf 1646727) (lf 963872583764852794) (lf 1646727) (lf 1646727)) (node (lf 3959775243) (lf 9150422825756193669166) (lf 3959775243) (lf 3959775243)) (node (lf 113813078204559) (lf 1022418282294476848) (lf 113813078204559) (lf 113813078204559)) (lf 111830139851395718072385586)) (node (node (lf 5436219409) (lf 123151745449991) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 9371972912422530613306) (lf 1450033) (lf 1450033)) (node (lf 136904298930329) (lf 14765096972) (lf 136904298930329) (lf 136904298930329)) (lf 3162371)) (node (node (lf 102815008776331) (lf 927853678659469340) (lf 102815008776331) (lf 102815008776331)) (node (lf 103366643761306) (lf 8855365009061525962828) (lf 103366643761306) (lf 103366643761306)) (node (lf 108203214782563847118798918) (lf 118757188632596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359035)) (node (node (lf 88521290481808) (lf 7896134291938117009438) (lf 88521290481808) (lf 88521290481808)) (node (lf 127008023109831) (lf 1144050653250650196) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194661) (lf 103365099356196) (lf 7584194661) (lf 7584194661)) (lf 3375481)))) (node (node (node (node (lf 548871) (lf 8926167047) (lf 548871) (lf 548871)) (node (lf 11611218085) (lf 9150620975343705309214) (lf 11611218085) (lf 11611218085)) (node (lf 14564270277) (lf 9372063007504822370404) (lf 14564270277) (lf 14564270277)) (node (lf 9298240007367613317292) (lf 118759067680816) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11476787339) (lf 15301910628) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 9150512897748741242926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5704933395) (lf 6493920523659648335884) (lf 5704933395) (lf 5704933395)) (lf 8121147479)) (node (node (lf 1220629) (lf 1144039658604183652) (lf 1220629) (lf 1220629)) (node (lf 1378133375235407890) (lf 136353267253326) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 8523620439) (lf 103363622961166) (lf 8523620439) (lf 8523620439)) (lf 3293455)) (node (node (lf 18144022454295) (lf 1035945568885194780) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015911243935) (lf 8855473095452583051340) (lf 105015911243935) (lf 105015911243935)) (node (lf 66527500738633) (lf 108861718052886) (lf 66527500738633) (lf 66527500738633)) (lf 3490125))) (node (node (node (lf 1597603) (lf 927828393717252126) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 113261241024556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663171) (lf 15234859020) (lf 1663171) (lf 1663171)) (node (lf 17114718439) (lf 990899682912272446) (lf 17114718439) (lf 17114718439))) (node (node (lf 918813498284261508) (lf 17046757502) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486564) (lf 126456320278586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973401623) (lf 693631313797922828) (lf 5973401623) (lf 5973401623)) (lf 136905573990584)) (node (node (lf 14429708439) (lf 86867055984668) (lf 14429708439) (lf 14429708439)) (node (lf 12819308695) (lf 138552827412566) (lf 12819308695) (lf 12819308695)) (node (lf 53332287299617) (lf 6789095454835348815892) (lf 53332287299617) (lf 53332287299617)) (lf 3178785)) (node (node (lf 34636696838159) (lf 1144046255204073500) (lf 34636696838159) (lf 34636696838159)) (node (lf 8338874188302428700867) (lf 9371909873022863589454) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803241) (lf 990895282449776666) (lf 136905372803241) (lf 136905372803241)) (lf 3277145))) (node (node (node (lf 1368199) (lf 1026915281966759980) (lf 1368199) (lf 1368199)) (node (lf 11879653541) (lf 8855464070661142249516) (lf 11879653541) (lf 11879653541)) (node (lf 990904631520952460) (lf 124809334964250) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507124957360) (lf 13288210502) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 7600842271574581174406) (lf 1008919575154917454) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403519221927) (lf 9298086856935755857978) (lf 131403519221927) (lf 131403519221927)) (node (lf 66526963769431) (lf 103363488743436) (lf 66526963769431) (lf 66526963769431)) (lf 139104597409980)) (node (node (lf 14563877015) (lf 927843783054671900) (lf 14563877015) (lf 14563877015)) (node (lf 16711622809) (lf 139653412798566) (lf 16711622809) (lf 16711622809)) (node (lf 107598678076773038304280644) (lf 7969840197942238478356) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457325)) (node (node (lf 855771900802187406) (lf 126454441230366) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 56630151028807) (lf 1080981565829988436) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958125) (lf 7231979448788838760480) (lf 1958125) (lf 1958125)) (lf 3359083))) (node (node (node (lf 1646725) (lf 13691297868) (lf 1646725) (lf 1646725)) (node (lf 11611234443) (lf 117659421818926) (lf 11611234443) (lf 11611234443)) (node (lf 130855776862350) (lf 15235252284) (lf 130855776862350) (lf 130855776862350)) (lf 16376414418)) (node (node (lf 10805715085) (lf 1008923973201428566) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 113263388508236) (lf 62125695672361) (lf 62125695672361)) (node (lf 1117012018962432152) (lf 6936651389728249266190) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3449251)) (node (node (lf 12550627467) (lf 1026932871938015260) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 963882476215369804) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407277777063) (lf 6493947550754970746902) (lf 131407277777063) (lf 131407277777063)) (lf 3506491)) (node (node (lf 1008894837821472912) (lf 8855364983772758523934) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8486466157489772093574) (lf 8855464093750886432854) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389501029) (lf 14765293604) (lf 8389501029) (lf 8389501029)) (lf 3473785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1089564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846892702916925472774) (lf 9372026940224896368670) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5302231115) (lf 9298276032309361573990) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 107764488110136) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 16107044869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 9371909855430677545006) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728707) (lf 666609716033650700) (lf 1728707) (lf 1728707)) (lf 2039929)) (node (node (lf 10182981044251920580612) (lf 1117019159478976519) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416491669) (lf 15033172052) (lf 12416491669) (lf 12416491669)) (node (lf 8523620383) (lf 107761669537806) (lf 8523620383) (lf 8523620383)) (lf 3227925)) (node (node (lf 18144022421519) (lf 1144031961552699420) (lf 18144022421519) (lf 18144022421519)) (node (lf 17114325167) (lf 9150666036628746534988) (lf 17114325167) (lf 17114325167)) (node (lf 108807751488355205487591464) (lf 127553416003606) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3260753))) (node (node (node (lf 303109) (lf 1008893186875850782) (lf 303109) (lf 303109)) (node (lf 3825541159) (lf 125355869110316) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 15234875406) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 118760007204926) (lf 17114718383) (lf 17114718383))) (node (node (lf 43433863667727) (lf 1026932874287022156) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488437388) (lf 139650460008506) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311441748119) (lf 6936696424625011425292) (lf 119311441748119) (lf 119311441748119)) (lf 1040507)) (node (node (lf 2214797335) (lf 1116979577059786780) (lf 2214797335) (lf 2214797335)) (node (lf 12752191638) (lf 131956428636256) (lf 12752191638) (lf 12752191638)) (node (lf 123709823844512) (lf 84672327663636) (lf 123709823844512) (lf 123709823844512)) (lf 3326241)) (node (node (lf 88521357615255) (lf 94568603549726) (lf 88521357615255) (lf 88521357615255)) (node (lf 55531042086981) (lf 8486529207877977800782) (lf 55531042086981) (lf 55531042086981)) (node (lf 9150634525732254580904) (lf 10335420442) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473761))) (node (node (node (lf 335889) (lf 927837185984806919) (lf 335889) (lf 335889)) (node (lf 15637815465) (lf 9372026947921477763116) (lf 15637815465) (lf 15637815465)) (node (lf 1062970472097415308) (lf 1022420480244023328) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 958515) (lf 127556637229126) (lf 958515) (lf 958515))) (node (node (lf 2214731791) (lf 1035941170838618119) (lf 2214731791) (lf 2214731791)) (node (lf 131403384938639) (lf 1144016568389894202) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526426865689) (lf 7305793435686459179020) (lf 66526426865689) (lf 66526426865689)) (lf 2089087)) (node (node (lf 12416458905) (lf 14362001436) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 138555109113976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 128108474179749) (lf 855765298430066708) (lf 128108474179749) (lf 128108474179749)) (lf 3309873)) (node (node (lf 53328528793629) (lf 139648580960286) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217785703672605851654) (lf 1117018059967332436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958115) (lf 107762877497376) (lf 1958115) (lf 1958115)) (lf 3375473))) (node (node (node (lf 1384601) (lf 688133) (lf 1384601) (lf 1384601)) (node (lf 12550758563) (lf 131953073193006) (lf 12550758563) (lf 12550758563)) (node (lf 44535523155985) (lf 124807857963078) (lf 44535523155985) (lf 44535523155985)) (lf 8121131093)) (node (node (lf 1204243) (lf 1026938371845161046) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 125358016593996) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832787611) (lf 5903651735997144842254) (lf 14832787611) (lf 14832787611)) (lf 3211529)) (node (node (lf 33537319477275) (lf 1135019264605519900) (lf 33537319477275) (lf 33537319477275)) (node (lf 16980091067) (lf 8486466156383682871372) (lf 16980091067) (lf 16980091067)) (node (lf 1071984270166999206) (lf 6789122477532624715798) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3178821)) (node (node (lf 3422855203) (lf 8265105202209998159902) (lf 3422855203) (lf 3422855203)) (node (lf 5436416071) (lf 9371981935014948159574) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 96768163708966) (lf 8389500973) (lf 8389500973)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 126450682527751) (lf 1597573) (lf 1597573)) (node (lf 11342766243) (lf 7600842279266732589100) (lf 11342766243) (lf 11342766243)) (node (lf 5302214667) (lf 9372081028500401651824) (lf 5302214667) (lf 5302214667)) (node (lf 7449927727) (lf 127555697705016) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217805837) (lf 16643981319) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 9150666020136072118318) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 5903633720499123699724) (lf 48933972254741) (lf 48933972254741)) (lf 13872496543863466033208)) (node (node (lf 84023517438318590189256710) (lf 1117024657037197317) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16443220117) (lf 16643981396) (lf 16443220117) (lf 16443220117)) (node (lf 8523472927) (lf 118756785979406) (lf 8523472927) (lf 8523472927)) (lf 3227927)) (node (node (lf 2214846479) (lf 1035953265466703900) (lf 2214846479) (lf 2214846479)) (node (lf 1597507) (lf 963883575726997582) (lf 1597507) (lf 1597507)) (node (lf 136904835915977) (lf 7969714100451206758426) (lf 136904835915977) (lf 136904835915977)) (lf 3473749))) (node (node (node (lf 1351813) (lf 1116979577932939294) (lf 1351813) (lf 1351813)) (node (lf 7046766629) (lf 138550008840236) (lf 7046766629) (lf 7046766629)) (node (lf 12249124496039062568972) (lf 15234924564) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488510992464) (lf 108864805060676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81605370723245044590043142) (lf 1117004866834595916) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637904994319) (lf 8486421110491804434490) (lf 34637904994319) (lf 34637904994319)) (node (lf 118761685926038) (lf 87970325725196) (lf 118761685926038) (lf 118761685926038)) (lf 14020088513050675347516)) (node (node (lf 3825410069) (lf 927836086473162780) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 126459138850916) (lf 1515577) (lf 1515577)) (node (lf 827491) (lf 720657309608706068) (lf 827491) (lf 827491)) (lf 3309861)) (node (node (lf 105014166282391) (lf 102265185058846) (lf 105014166282391) (lf 105014166282391)) (node (lf 125907840311491) (lf 9150621001731984375886) (lf 125907840311491) (lf 125907840311491)) (node (lf 893027) (lf 127553684439066) (lf 893027) (lf 893027)) (lf 3424613))) (node (node (node (lf 79791760605869320014184452) (lf 12482723845) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 837765193840148526) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 15235022880) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007667) (lf 14765719640) (lf 1007667) (lf 1007667))) (node (node (lf 3288473613) (lf 1144027563506122757) (lf 3288473613) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 9371909862027747311674) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 136904298930391) (lf 9395896332) (lf 136904298930391) (lf 136904298930391)) (lf 2089198)) (node (node (lf 32437673631771) (lf 16107044892) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559963) (lf 7896134317226884448332) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003056068993060733092) (lf 990900779605344276) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211577)) (node (node (lf 10625756950164884619280) (lf 8486421095098641645598) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 127007486189767) (lf 1135033558256894036) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859755) (lf 14765260832) (lf 1859755) (lf 1859755)) (lf 3482023))) (node (node (node (lf 1006739467) (lf 14362386518) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 7600977388355065577518) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 1044959922616074328) (lf 62128917192781) (lf 62128917192781)) (lf 16980582645)) (node (node (lf 1812127763) (lf 1117010364258517078) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 138552156323916) (lf 132503030833297) (lf 132503030833297)) (node (lf 120960373571738) (lf 990879888481452046) (lf 120960373571738) (lf 120960373571738)) (lf 3326217)) (node (node (lf 18143888187405) (lf 1026933971449659420) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 9371909871923351961676) (lf 1564735) (lf 1564735)) (node (lf 66527500755045) (lf 8560009908611962896406) (lf 66527500755045) (lf 66527500755045)) (lf 3293509)) (node (node (lf 1017906985415508131) (lf 9150548917749667250206) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 5973286981) (lf 8486529217773582450784) (lf 5973286981) (lf 5973286981)) (node (lf 16175177933) (lf 8560118009296671146032) (lf 16175177933) (lf 16175177933)) (lf 3506557))))) (node (node (node (node (node (lf 90119) (lf 3473791) (lf 90119) (lf 90119)) (node (lf 11611185315) (lf 9371954882630858309662) (lf 11611185315) (lf 11611185315)) (node (lf 13490512069) (lf 9371981942711529554020) (lf 13490512069) (lf 13490512069)) (node (lf 16980484301) (lf 8560181059691454447664) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476770955) (lf 15033171975) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 9371864819434403758126) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 5682263784414951669772) (lf 1728595) (lf 1728595)) (lf 2007269)) (node (node (lf 14161207443) (lf 1117015860944044039) (lf 14161207443) (lf 14161207443)) (node (lf 1080961228892078224) (lf 125358150811726) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 139103322218701) (lf 792711605111881742) (lf 139103322218701) (lf 139103322218701)) (lf 3211535)) (node (node (lf 10478020867438799962124) (lf 126450682986524) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819325103) (lf 8855464088253328293964) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642341) (lf 990896381692985366) (lf 66528037642341) (lf 66528037642341)) (lf 3342663))) (node (node (node (lf 1597579) (lf 10603446279) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 8412553061706957799468) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893198019) (lf 1022420478901846028) (lf 13893198019) (lf 13893198019)) (node (lf 17114734831) (lf 118759872987196) (lf 17114734831) (lf 17114734831))) (node (node (lf 112711552835723) (lf 17046683653) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915460010125) (lf 117660227125306) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308436063486509076) (lf 6493947545257412608012) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 136904835801273)) (node (node (lf 10671546515) (lf 10603446300) (lf 10671546515) (lf 10671546515)) (node (lf 134152767963284) (lf 126458199326806) (lf 134152767963284) (lf 134152767963284)) (node (lf 6510288977) (lf 82473304375316) (lf 6510288977) (lf 6510288977)) (lf 3277083)) (node (node (lf 34636696870927) (lf 1117019159478976540) (lf 34636696870927) (lf 34636696870927)) (node (lf 13624729795) (lf 8265105228598277226574) (lf 13624729795) (lf 13624729795)) (node (lf 136904835899593) (lf 91269800181786) (lf 136904835899593) (lf 136904835899593)) (lf 3178841))) (node (node (node (lf 581639) (lf 11543814188) (lf 581639) (lf 581639)) (node (lf 11879653543) (lf 1080958476085788716) (lf 11879653543) (lf 11879653543)) (node (lf 130306960629957) (lf 1044959918186889238) (lf 130306960629957) (lf 130306960629957)) (node (lf 1085498367919587504) (lf 14765555780) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6420178585566483398790) (lf 963883578881130574) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 8412643141396086767674) (lf 97318524510351) (lf 97318524510351)) (node (lf 53332287348821) (lf 101164465455116) (lf 53332287348821) (lf 53332287348821)) (lf 139104664395965)) (node (node (lf 10268893333) (lf 1026916379263352860) (lf 10268893333) (lf 10268893333)) (node (lf 1515673) (lf 131956831289446) (lf 1515673) (lf 1515673)) (node (lf 1859747) (lf 990882087907393556) (lf 1859747) (lf 1859747)) (lf 3309863)) (node (node (lf 105014031999119) (lf 117658348077086) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026932878448541828) (lf 9372062995410194464846) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811051) (lf 7969840204539308245024) (lf 811051) (lf 811051)) (lf 3424615))) (node (node (node (lf 1187973) (lf 1116994971095728186) (lf 1187973) (lf 1187973)) (node (lf 11745468587) (lf 112161863598126) (lf 11745468587) (lf 11745468587)) (node (lf 130855776895174) (lf 15235153968) (lf 130855776895174) (lf 130855776895174)) (lf 2007267)) (node (node (lf 9731956877) (lf 136347495596039) (lf 9731956877) (lf 9731956877)) (node (lf 62125695688749) (lf 9150666026733141884986) (lf 62125695688749) (lf 62125695688749)) (node (lf 1117015867454570696) (lf 127552744914956) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3195139)) (node (node (lf 10671579275) (lf 112155823800348) (lf 10671579275) (lf 10671579275)) (node (lf 104466155389082) (lf 9150512914241415659596) (lf 104466155389082) (lf 104466155389082)) (node (lf 108203214782563847118798886) (lf 14765162516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391803)) (node (node (lf 1008894837821472912) (lf 8265069173412979130398) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7896134315035445444742) (lf 1144052852273938516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389533805) (lf 104464611000356) (lf 8389533805) (lf 8389533805)) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 117656670355463) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 9298194927933650157598) (lf 15369347237) (lf 15369347237)) (node (lf 15638012101) (lf 9372081021903331885156) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 14765391920) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 15301927012) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 9371873826633658515502) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1761491) (lf 6789068428839538032652) (lf 1761491) (lf 1761491)) (lf 8523800679)) (node (node (lf 46731190542357) (lf 1144039658738401380) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685090981) (lf 138552290541646) (lf 12685090981) (lf 12685090981)) (node (lf 6510272543) (lf 990896381156114446) (lf 6510272543) (lf 6510272543)) (lf 3326223)) (node (node (lf 18144022454287) (lf 1080981565829988380) (lf 18144022454287) (lf 18144022454287)) (node (lf 140200551866543) (lf 9150621000632472748108) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500738601) (lf 10066984982) (lf 66527500738601) (lf 66527500738601)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 86870344761374) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 11543412780) (lf 1384489) (lf 1384489)) (node (lf 1663115) (lf 1022399588314824718) (lf 1663115) (lf 1663115)) (node (lf 16040911055) (lf 107764890763326) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891447050372) (lf 927853682350473292) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 131953878499386) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839052823) (lf 990876589812301836) (lf 5839052823) (lf 5839052823)) (lf 1121530463204868280)) (node (node (lf 7895918115861830975622) (lf 963857187447488540) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416508055) (lf 139652339056726) (lf 12416508055) (lf 12416508055)) (node (lf 1585320401054597152) (lf 6936669407425293664276) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211553)) (node (node (lf 2080563215) (lf 1135043453861691420) (lf 2080563215) (lf 2080563215)) (node (lf 1613893) (lf 8412724217184495861838) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063176) (lf 103364428267546) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162463))) (node (node (node (lf 1630343) (lf 1144008872278605868) (lf 1630343) (lf 1630343)) (node (lf 12416524453) (lf 9150620983040286703660) (lf 12416524453) (lf 12416524453)) (node (lf 1062962225558880396) (lf 1044959918455324698) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506990739632) (lf 118760544075846) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 7600842271574514024582) (lf 1008919575289135182) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015240155279) (lf 9371873833230728282170) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526426882073) (lf 7231979437793722482700) (lf 66526426882073) (lf 66526426882073)) (lf 139104597278908)) (node (node (lf 10805780629) (lf 13690830876) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280612) (lf 990895282047123476) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522861)) (node (node (lf 855771900802154638) (lf 131951999451166) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 56630687899719) (lf 1117010363385823316) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941731) (lf 855771895499833376) (lf 1941731) (lf 1941731)) (lf 3457387))) (node (node (node (lf 1253521) (lf 13825064965) (lf 1253521) (lf 1253521)) (node (lf 11745452195) (lf 123156980039726) (lf 11745452195) (lf 11745452195)) (node (lf 1071970524325265550) (lf 15235268670) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2007157)) (node (node (lf 11879456909) (lf 1008923970718318599) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 13690896460) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9150593986187843141784) (lf 7305586271203111387150) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3514795)) (node (node (lf 837756402512576650) (lf 1035940071326973980) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860061) (lf 1008918473160163404) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108608413863) (lf 693636811356061718) (lf 128108608413863) (lf 128108608413863)) (lf 3522875)) (node (node (lf 123156108083344) (lf 9150512888952648220702) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466157489704943750) (lf 9150611998930776129622) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693645) (lf 127554355527716) (lf 7315693645) (lf 7315693645)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 113254932381703) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 9372062969021915398174) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5167996995) (lf 9372063008604333998182) (lf 5167996995) (lf 5167996995)) (node (lf 7584210991) (lf 12348686392) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 16107217008) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 9150593962542034059310) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 990873291277369356) (lf 1728659) (lf 1728659)) (lf 66527500640313)) (node (node (lf 83572884127876) (lf 1117019160485757030) (lf 83572884127876) (lf 83572884127876)) (node (lf 16443187349) (lf 15301640276) (lf 16443187349) (lf 16443187349)) (node (lf 8523538511) (lf 891790796914212878) (lf 8523538511) (lf 8523538511)) (lf 3293461)) (node (node (lf 34636831121431) (lf 1026943867054456860) (lf 34636831121431) (lf 34636831121431)) (node (lf 17114325151) (lf 9372026965513663807564) (lf 17114325151) (lf 17114325151)) (node (lf 132506789404901) (lf 6493974574551758274586) (lf 132506789404901) (lf 132506789404901)) (lf 3342673))) (node (node (node (lf 565253) (lf 1026907585385365534) (lf 565253) (lf 565253)) (node (lf 7046766631) (lf 126455380754476) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 1022401787740766228) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040714415) (lf 14765506622) (lf 16040714415) (lf 16040714415))) (node (node (lf 81604190059559036492267526) (lf 1035940073407561804) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 7600977394952135344186) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 720652911562194956) (lf 119311441649815) (lf 119311441649815)) (lf 1007675)) (node (node (lf 3825410071) (lf 1134993975837704220) (lf 3825410071) (lf 3825410071)) (node (lf 12349390998) (lf 136354475212896) (lf 12349390998) (lf 12349390998)) (node (lf 123709823844512) (lf 6493974571253223391252) (lf 123709823844512) (lf 123709823844512)) (lf 3178789)) (node (node (lf 88521357615247) (lf 95668115193886) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926090784102505085681668) (lf 8855464089352839921742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9150666052579047833768) (lf 990910675612794906) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3514795))) (node (node (node (lf 598033) (lf 963865983540641799) (lf 598033) (lf 598033)) (node (lf 15637881001) (lf 9372062976718496792620) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 1022425977802244128) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 14496235600) (lf 974947) (lf 974947))) (node (node (lf 3288473615) (lf 1080977169192976462) (lf 3288473615) (lf 3288473615)) (node (lf 131404458745999) (lf 8412679170193105797178) (lf 131404458745999) (lf 131404458745999)) (node (lf 103971162662587912732344344) (lf 990899679556829196) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 8523800639)) (node (node (lf 14563942553) (lf 15033171996) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 139654620758136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003074085041039229124) (lf 104463537258516) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162419)) (node (node (lf 10625473221738958618640) (lf 7896125284738862252062) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98531217821732469624815622) (lf 1144039658134208596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958091) (lf 10738073632) (lf 1958091) (lf 1958091)) (lf 3408241))) (node (node (node (lf 1646745) (lf 1089620) (lf 1646745) (lf 1646745)) (node (lf 12550758539) (lf 136351119769646) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192783) (lf 1022435875957178438) (lf 62128917192783) (lf 62128917192783)) (lf 8389566565)) (node (node (lf 1543675923) (lf 1035945570965700694) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849705) (lf 126457528238156) (lf 132503030849705) (lf 132503030849705)) (node (lf 14765670602) (lf 84671925010446) (lf 14765670602) (lf 14765670602)) (lf 3227913)) (node (node (lf 15944730714125) (lf 1144026463994478620) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021037) (lf 8855401037858544992332) (lf 139100906021037) (lf 139100906021037)) (node (lf 1071983720075411622) (lf 720658409120333846) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3195205)) (node (node (lf 11208532131) (lf 8412679154799943008286) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 9150666042126304673878) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 8560118003799113007142) (lf 7315497005) (lf 7315497005)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 139646903238684) (lf 1138823) (lf 1138823)) (node (lf 11745435815) (lf 7895990184446622285868) (lf 11745435815) (lf 11745435815)) (node (lf 13893214411) (lf 9372081032898448162936) (lf 13893214411) (lf 13893214411)) (node (lf 8523735119) (lf 104466221613116) (lf 8523735119) (lf 8523735119))) (node (node (lf 80999653353768227677749252) (lf 16912449541) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 9372026949020989390894) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308436063486623812) (lf 7010438364923710062604) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 113643491687329514818043960)) (node (node (lf 10256777027746147745798) (lf 1117024657037197319) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16443023509) (lf 16912449620) (lf 16443023509) (lf 16443023509)) (node (lf 1576329145255379022) (lf 14765113358) (lf 1576329145255379022) (lf 1576329145255379022)) (lf 3277079)) (node (node (lf 4228128799) (lf 1080989262411497500) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 1008919572671791182) (lf 4765294659) (lf 4765294659)) (node (lf 136904835915945) (lf 990879889286758426) (lf 136904835915945) (lf 136904835915945)) (lf 3490133))) (node (node (node (lf 1613957) (lf 1134993976442454046) (lf 1613957) (lf 1613957)) (node (lf 3825606697) (lf 139649520484396) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531337228) (lf 1022401787874983958) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312605488510992432) (lf 1044942872669454404) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113810124972175) (lf 1144026464464650316) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637770711055) (lf 9150503897146556252218) (lf 34637770711055) (lf 34637770711055)) (node (lf 972895731106496662) (lf 90169349013516) (lf 972895731106496662) (lf 972895731106496662)) (lf 1711436586065756220)) (node (node (lf 5972893717) (lf 1026915279751708700) (lf 5972893717) (lf 5972893717)) (node (lf 171527639466008) (lf 131956697071716) (lf 171527639466008) (lf 171527639466008)) (node (lf 843875) (lf 7969714097152671875092) (lf 843875) (lf 843875)) (lf 3326245)) (node (node (lf 105014166282383) (lf 9150422816960100646942) (lf 105014166282383) (lf 105014166282383)) (node (lf 125907840344261) (lf 9371981930616901648462) (lf 125907840344261) (lf 125907840344261)) (node (lf 893003) (lf 90170691190816) (lf 893003) (lf 893003)) (lf 3457381))) (node (node (node (lf 1187975) (lf 12483338298) (lf 1187975) (lf 1187975)) (node (lf 3959791659) (lf 7896044228741662457902) (lf 3959791659) (lf 3959791659)) (node (lf 5436465167) (lf 1022413883442593828) (lf 5436465167) (lf 5436465167)) (node (lf 811091) (lf 127557845188696) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 1144027563976278094) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 9150593969139103825978) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 136903762043081) (lf 990910674673270796) (lf 136903762043081) (lf 136903762043081)) (lf 17114710206)) (node (node (lf 10404098780955983101962) (lf 16643981340) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015911211163) (lf 8265069198701746569292) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074083391570215076) (lf 108861583835156) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227961)) (node (node (lf 10625756950164750401552) (lf 8855355976573503766558) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 118211393151171) (lf 1144040757645852756) (lf 118211393151171) (lf 118211393151171)) (node (lf 1663147) (lf 127554087092256) (lf 1663147) (lf 1663147)) (lf 3359091))) (node (node (node (lf 1812045835) (lf 14362001415) (lf 1812045835) (lf 1812045835)) (node (lf 26941055131661) (lf 7896125293534955274286) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418129) (lf 15235481688) (lf 62127843418129) (lf 62127843418129)) (lf 16712114405)) (node (node (lf 10134659219) (lf 1117010364392734806) (lf 10134659219) (lf 10134659219)) (node (lf 797232803100295312) (lf 139651667968076) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14094516378) (lf 87970459942926) (lf 14094516378) (lf 14094516378)) (lf 3195149)) (node (node (lf 33537319477269) (lf 1080977167783411740) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638576082975) (lf 8412724216084984234060) (lf 34638576082975) (lf 34638576082975)) (node (lf 66528037642343) (lf 87970996813846) (lf 66528037642343) (lf 66528037642343)) (lf 3342661)) (node (node (lf 1351717) (lf 9371909846634584522782) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 8855464099248444571744) (lf 7047028805) (lf 7047028805)) (node (lf 16175177901) (lf 101166881374256) (lf 16175177901) (lf 16175177901)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p27850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc1e143c1807e0f021e3c03f078d0f1601f83c4879300fc1e4455b8a82156a2afc5410abd39ae2fc8f72997f17fc7c047cd809a1f32144c03f1cd50a161448285197d1b9637280149f7303941fa8f6e9f6f031c046808f0bc13ed67088e0d0d2e37fa7d9c3eb0a8a0ea4336410b8cda042c7d844938922124c0174fb18bba176c04a8ee69f5f18642b34fad811e03227c1c54304563e0a7d5c2fd1aa53e6e347869117e539fe0df853a869b0d347cd45578cfe39fc2ab4fa99b5205cc6624fa782ae07ba7d2c409081a0eb27b0c4e31ec132be0b8817d195d3e8e0a6814b0d593e86272853a9f3f18a47cec41f08d53e6e1a5807a9f3316b41a586aa9f2f0d3409283349f2b18a42d586448e971acc3a54f939cd21ee27c8c26107021884667c6b3199d1be609e86f89f1f19a425a86ac9f1b19dc2f686bd8d661af27c5c5431f051d363ee874c9f1305dc6254d379b2e34dc0bb8cb29f0f18a423646bf8d661afa7c2cd4302ee32f27c1c59b1ee93b1e78a88a89b9b0a542f042c184260b941604d999a8632f40bb8da29aa718a43254ccf8d7a1ffe76387fe996b00ec01c803f1aa637340be8cce99571d9465a81771b311d960b8817d19551d2e3a58764896712cc3364f81807200f417a8267055d3df63408f7c9eff17643254f7d807600f41a483269ef7152c6414f798c5219127bbc06700d60bfa36fc6270dbd3dd631285749ee7150433f85a10aad379e2a58de68f7f1f743df4f718c32159237bc7e30dee017239ac79703b21dc439a4f6f890a3d067a0805c9edb26dc1c089bc9e8b01747a282009ed719dc2f6853d064e0c940ff83690a9e1af47b4c7bd0fd61fe27b3c2c904593d967a68f4b0d593d8e3d387198fde1c627b0c4e500f53d2e0aa8f4a9ebf07647a8cf510e393d763d487138fe21c4a0efc73103bd1c363aa87b10e193b0607b811c8dff3b0437f4f5b96b23d661c08a789eaf012c026833a8fc31fac3f086649eab1c243d5c7e30f553d4e39687058fde1c127a8c7e30e613d3e3f886fe9e9b055c7a5c0f100f53d26025804d066d3d1e37f87f10e353d1639c86f48adb01742b687ac9e833d0437b4f438f563d063f187929e7f0bf403d473b8fc61cea487c90d121e01ea79ec15900f53cee5a185f514693ce612f836d06b13cde24783a907cd3cd619d8333020a052c0974f3384d200ba798c62d0dbd3cbe12f826304011e963f587a48edf1dcc3b747c98fba1f223ffc7ff0eca1b6e35a86db0cb60d52796ce910fe53cae77385e09d9f14fc7674f2981d60322793c5db0cd613f2792c3d10ac93c8e04e83b508793c8620f844a9e3f103c03d4e659cca0d92392c72d0fde1c9278ec7331e3715b402e4e658bbe09d413b8e648ebf1cc43f1875e8ec71ec43b14f198ade16d278bc5fd0c891f3e3e785ca9e2b189c36e4f138a061b3c788c66909ed1fd624a802e8dd71bac3fa4f0f88e619021c7c38f0c6a1b8a786c0c508d53c2e13b816d06c93c26039807703cd3c1e1f281ea9e0b18a47594f0387120d9a275c38906c5139e273807709d53c061c886e28607095417f4301860601c41804eff87161b8a77ec1691cd93bee096833a9df304b42604ef78856109c0174ef58d6a1aec7688ef38d6a1a3c30c86da8ad714fc2b54ef1883e3b72362c6790d893bbe12582450ab11f362a1854704591bc637887cd0b951b0e36185cb0fe620043e64eed812605ac216802e88431094210802e9dd715ec2b34ee98f8e2012773c5450a8e00ba772c7fb0f171f743c54ee38bd611cc20a809d08753b8631f8edf8fea1fdc3eb4edd8c163aca76dc6131db31ad436d4ed79ba6355c0be8cd29dab15043028eb29da704b419a4ed19d8e1ffa3e3c7eb0f8d3b3e1e8856a9d9b0e241b04ecb891e04b42614ec98a62073a763c8010fe51d463ee87509d8b033c066802300de04ba37cc34300ba1d842b6c7d30df10b36026856d059a08b2761c0f103dd02ae01c82a10155076e09d80f90222076c3898ec18fe21cba75fc48f09f13af606d81d680ab040c336405180aa014403f809e9d77150c2b885e09d7307dc1084eb7809e0e9c20f83e69d6b101c2254eb384d61782000c011000212741db4eb1809a092403d4eaf847e0cfa756c2670c163aae21185e09d5305540f24ea7809e102c03d4ea59bbe18ec6eb4ea38a8619b2750c2a70f013a7e3c080ad0c160ab274ec35d02dd3a6e07681e48f0300e405547398fe21ce23b4c7ef0f011d2e37887f30d85171e30086830d9916f62de86c30fe61bc43b287df06aa171c33245bd8b7a170433283550fc21fac3b446ed876a19ec04e853d0aa21ef4376874b0f123a6614885c908793a5e03784e88ddf1e342e586ef0fa13a5631b846e9d27058c0b3802e9d2320043b24e8f825a0742746c471082a10ea731ce6309fd0a462fb82909d17083c1574e89825a12f2743c1cb059e0722742c5410aad3a0e38e87e30e113a0621184fc9cff10343544e7d8d8217041aa4e7b891e39d621484f686af0d5c32a8e749cf3200c3b3c7f70ecd0a4604e82909cef09c41b04e7586b2170435e4e73881e16da738c7050fde1e3a737c4291cdb123c27f4e6b8742101c33f83c49cd320043ff4e67813a061a732c4fd1cc7125424b802e83d7150c318822b0aed07a60f4806f03d516c60378075060d16be2d780790b61) (ReplayFast.packedGroup 6 0x45a856c555078942ae04280aca153086437e8736a14f0e8473e85990789429603e80b901423d3c3835075822241d408e40bb80fa02ea846d08d0e11428e04180e701911b6e7348e910db5428635b90a10f661dac40386daa143195c330909f9db2427673c8354a13710a427f4ee19dc21aea84cc24f04213c7e01f8f1ea12f123c25e50958f321f9a849c7af0d3516ee2dd8ed8a123035c06a8dc2a11f020405c4cf981c6036467c508d8e3a046a845c62104c2333a844c7710e45421e24984bc9dd31a3c7798ee90fa50b0e13082c29cfb101c73e508584d21782841c1f10401420614e8210a0ff0b3c07582fea0fb1224250507b81da02c283cc0e9019941de31782290aed41d6389871aa0e718bc2f05071847a3c6a837c3711fb719e47ed45518bde1542836c06f060941ae1c3827106cd1bee37d86f2a0d308ac19d50678be61b02832c105025d3f5e1a48fd6a0c7182436650618d02415282fc1ff075e157a82ec62f07ca15ca82dc6850d99416619e8334a0af19f4356505586921ab2829c3490645414613382dea09f1a1c336504d84ce1782825c5ed0bea29322a8c3b50aa141261078328a08f07544ae4fdd8d0e3f72822c41f202b18bc80a50438c0641063438e84a07f17d435d503d8992127a81dc20f0ab1199633287f29e3b3c740eb503980f201d427850378bbe0ac281ac0ed089d40ce038807503cd3cae0b6816b06be3caa818c15709e201cc0f6502f87c200ba816c20f0c0a157a815c25f06b140a6262833d0d39409e244849ea04b1bac35d50238bda408633b86baa03f09ac1b0501d810e1e027a5c4231e95406e2808538a03310d43fe90178e52061a80ac3e508cd404e1d283c0a02318b436e500f8ee61e4a806c7bf0a99402e2bc9009898a1a62803ced10d7940163cf87fc8c1b18342f0500387420f9a800c15d1ee13ffe2838fce9ffb10442b94ffb8aee15cc12585b88b3b138c2ce86a89ff306346c44ff78cf23ee23bfc3b70efe01727fac6010d061b2a7f9c40908161aa27f8c7df0d323fbe3d187e48b4f104472745578b4e155a7e8c6011fa13fb604580c69fd719f479c84110d593fa637587e68d8710543614fe784ae16ca7f2c6730afa1a6a3aac7550de93f8e04580ce9fc3173474242f18dea1d541784fdf8afa3b162f78ec49fbb083c1914fdb8bea1af27ecc3b51c8d3f5e34083249fab047c7e9c7190dd13f463418e849f9f181c3654fcd81163ca27e5c08b01913f262e886ca9f8f04140b74fc5883e119a7e1c6350db93f062a68fbf893e3ef63cf87c09f7317cc35d4fb78c0e14143654f7184c23dc27d7c4290a0613da7b8c36f0d7a3dae79683589ecf181c3664f4b8a0213da361c6b304c20dbc3614f398cfa1aaa79ac2550b653cbe33a84d10d313c9624784f69d8b0ed42a64ec184aa16da74fc6330db93a7607580cc88d3175c2344e7d87420faa400c4c90d311fde0238fb88fe31acc7b545bd8d6616f23f7c6b31cf91fae0248fb68fd33d5c79a41db82e2076a3f1c0391d3d0d5e35983568aaf15042ab47df8d263c92376c5f70dd91f7629f8fae8ecb05fc3b247db80863b023e9c53f1ee11f460268f668f9f094c7a547cb806a3cba3e2c6b71e711ef60258ec480030ff400047bb810a3a722b4c53f0ad10d6635b83588a9b14f42a64111806604422b2c53f0ac9080e01a8202840b00d41024201806a08021dcc03707710ede01b83b6814700c4051409f8062027a050c0310141047e021811e823b010c08e41238086048a090c0430241046e021811a822b00cc08a40b7808202da05dc041017502e602080b8817b010405e4217808a085a10cc045043108560228214877700dc1dd421b808a086a089c03302250f5602383d487af011c1eb43d3808e0f4a1ecc04707b1159e29f85668f331fdc3cc47b78fee1eea332c8010cc91e8e40087c48f2b20043d1477b8fa61dea381c7d30e051c2e3e9870a8f0b1f4c3ca47838fa61e1200ac7e300291de63f187788e8b1f8c3a2471d8fc61c7238ac7e30e291dce3f187828e9f1dcc3a7472b8ee61caa3cfc7b70f3d1e363db878c8e531edc39447b38fba1f3a3d8c7dd0fb51ebe3f587e88f371fac3cd47978fd61ef23b8c7710f651dfe3b8877e8f0f1dc43e547778ee21e5a3acc7710f0d1d563d887548e8f1ec43a3473d8f621cf237dc7f10df51b9e3f886e68eaf1fc43bb430d8fde0c32372c7ef0dc91d063f787ae8dfb1fbc3a046658fbe19922e5c7d10b950c363ab830c8df71d64186405d8dfa017237ac6fb00b91bce37a805c8dd31bcc02e40158dd20052373c6e700293eee1da85ef0cf610f404b82b303fe1542775c6110a7e3baa1aac6b706a90d6e35b835a8d771acc35d46c18d661b022a7c53d0a9d154629e85509f5b01247d64fab8bfe3eaa7d2c5451f493ca60248f289eeb150c7ba4f818bfa354a79bc04f1e6d0b3612382cc815703bc0554eef8a823bba75cc2451d713dce0428ea0845b013411643eb809e0faa1f7c04f07dd0fa602783e887cf013c1f343ed809e0fb2108c03d042102be01c80ae815b00e405641fd8a8e07f21d6c5450759045e01d81168197012406540cf8092033a2bbc5430aed04be025812e819b012406640c78092031a064c049019102c601c80b08ab315042ac455d8a8215722bac5430ae915ce2a185728787)) (q (ReplayFast.packedGroup 6 0x1bd48d8c763067d46be01a81390086101483851ad826a03f40c68f5f02353d760898f5d09ad46ae0a981169d2f01cc74b51a9845a00940634205846207c410240058f063c6c00283d2a34f0b2c11680250195321e01b83fd1e351d963b28c8702ea3242156c2ad056603bc0564c7d8a5231f28d2c117062a054c35751a381163b9a8d0c13301ee046a5ecc5410a862d048c18b3e97ab150c5ec8bd5076a2e548cfc57b171d2f662c3857d171a0ed45ec519d81ce020c063519b8bba199c1588d01064946660a984f0a32f045c19250d780ee435a8cac325066a464e0a390cca32303c40a781eea31f182433383790d9915c61cf85709e8b07c47a2518d82a242ba04fc713013d46260118116987703ac1678304984f4624613817d187546260bf9188a317020c0655189830230828c3c159081213c28c2c71f02392e865b283b51741458e8b18c82a077038481d51838afe2cf28c0c149037a07925f0c1b9036a0cd25edc57b169d2f562a0854317c22f542bd8bdaa2ff04e4256917d823a3d8c26b4571895615c28bdc57b169145d62bf85871339458e8ba91629803253c4a983b512b11bfe37f81d897fb45ec5fe8587180145ee2be857f17fd45d62a191750afe256a8bcc135023945de6418c7f0d2e31a28bac5410a8626964d2857d133d45ce05f846aa08f411c4e74fc18bde0ed47e0517198e6127463f516f85fa192a8b6c5410a8a0f128b5cc7f18f614b462e51698bb619ac27f4d01807634028b3c5430a8e0cd419b839304594596033806903dd458e2a08543134326844d5857b134d45862a0854300ca018c2d9515f8a82151482ac40d078940ee37b89068eab1d541774ff3845a0cda7d9c6671fe53c6628b89e69a17059c6854ba78a3a2e9a467c5d50bb619ac0258049009e130c23788f10a2e233a68ac2f50c95342e0b18ee69a0b0bd43234d01820202147734ce98a82150c03b80750b65242e03881ee91df1a0c36948e78c261a2476c48e58d0e40ea406c40b1019088e021822319e515b62b684d68ae31004293845b07a6403c241431f8b9a174c16f4223808a34140238d1904460cbc68586810d0e227468e85710816101c690831f1a2915c63438681008a34140238d19075234544068d21063f1a5c2b888e71a02127418f8ce8913b053425b8811881213b2406c24b1e3115c634b854b12150ea61d083c48447011468280471a32088c0a684b7081213b4025832f0d5615bc7d94223808a34140238d19009630d41d48079044641547d943a9808a34141d4832f1a150ea60228d05008e346461a880d00e6012c82a866d1f660ea42b883e7101f10a4235480d91ca33fc0a48d1d008a34140238d19009630d44779055113a01ec40788110992203244ecd1d008e34642058d210d2e2272472c0471a3230d44729055897219b2472cd1d0a52074c29d88e4920f1cc40ee48ef865e1ab2472cd1d11de23942649055120d457613a8360a2b7157c1288e84a22b19cc88a515981de113a8abc0e91fd94556025804903a11fd62ef82750fea13da8a9c4230a0213ea8a8c169229f0d9c8a6c5df04ea09dc731514b81e23e9a88ec3b522391c9e312859b0c89193e38587268c9b193c2e6864c8fbf14fc3ef5149829204ba780c6331e01451e35d8fe90d3145162b286990796131425d5125a24a18f27f8c6150a7e15fc7f851438c661b8a8a0c7a30fe544fe3fd87b10c7944f624784baa277081c88d513987ca12ea89bc229066d077e37b81dea26b15e431e51339dfa05a42ef8366a263161c34c512f87163cc2896c4231cd944ae0b4909aa25310a42335113a226153a275c16909d5449e88986989fdf1a647f78564a24b1ebc3ec51238b2e1894322512183c614ea88fd01307820e8425d511d8a9a10dc3c6c78d0f8143ae20783c8a04316643574a5d8bce40842f390eb0d821aec1b7867914b943ae2f390eb06d21b0288dc329064644660a88116a1d7179c36086bb06e219bc3288a1b0bce184c135836106fa3b6440387b121d615e431f82e514e2445e1078605055943ae875820f14e143ae8758a708f6f1edc3eb51158b0e1532889c7b70fcd403680687eca22339a476c510f8bce4424535510d86920cd2885c15309d140ee302903aa21319e435d5105a20a053409784b52205441e1cb812ea20b041c881c6a30cd9440602a90eca1ff0afc10a50fd81aa063c0eb50fb87d60f9c75b9072a1f3041c33650f78106039c3c080ad2146031c87ac41f0c6e4132879c7590e1d43c607481b703c943be0a684b7025d11562e685d7089d113622a85d108991cd6071873509051c5e088833f0ec61c5a876c14f022d0b5616a904c842f158c10b50eb8c0a1562874c03101be1ba2873c15501d23c7a872c6870abd11b63ac872288d311a423650e39f860c12870c3970dc1437e03c807509d141b603a906ca1bb3f0c18050db82aa07ba86cc40b07d93e763198f9ca1af01cc0f743998c6a0e6437150d58b9a175c228504d8c164132869c4af1b2143460ab84eea19f15ec1dc50cd81fe045a865c0ed1f4d432608b84f1218f1a0402a50c5872e07a2770c5e71dc1430e1fc86f6a18318c41158574a17f182434286d2a17b08ec01a8043026e3c6a85dc79321731c7408f50b78c5e15d285ac0f7022542ce2aa85b8813f0444007809ea16312a427450af8202) (ReplayFast.packedGroup 6 0x4bae2cc8574a5d3082c01752e7870e39da972c05d0eee120a971c09d19854b8603992df80ee079296ec68d09921a7296dc24904593ff627688111ff94b1675c82db05c609349624c198af6306296cd193064d4b5e0a6812ea5ab16c4969c0f103c9024e049808508a14b4615891f320a14b3e0258049039d456e9058e850816456a84ad0950d314b360b483670bbe13ea965c2db1e520b8a8add15b0b6e3a12964c4ed029a056419c4eef9dde08b2739c5591ce6157a963c0750492045c19352c581d60c1a7f8c6751fe13f867f08572a58741ac247816d092a1fa4112802ea58317f4314841f1f3e119c8e183a9089d3c3631b8f0c871b09c41c68366a57f107c2fe8f9f2386114295ecccd1b5e465e04280aea133465c080832921320c928cbd11b042201d41279196a577095c20585b88583189432482c11ee94ae610392aea56f08ac86083330af20cf434d52b58af218fa959c0bf08d14ac607f812ea55f09bc11281fca55b0b9432652ab8bda19dc2a752a9884613ea953c4f909f6125c217802ea54b125421684f69dbb108c76e52a3840e07f2950c5fd08463d2c33585e0a53f18a42354eff9dfe1764947529d891e3a2294dc2670bfe17828edc1eb2182102c1f34f058bfe10a47824f13891e3d2a368c6d10ba23c4a85cc02504d20ab2803d0071db1241e09990b88337066c483479181be1e423fac3f323b50d0e09b834284ef09dc3fa519b8b9e466a002c04700091c5e09e8716a53301bc8575271880249c2813c679204d0b860d082e09ebf03f47af522d81b248b23cac4c90f2943f60a090fc83b700cc0ed527f87ee49fa8e7c0d9239d474606c91d0a3930ffc8e4504f8a82413a8d3c0eb234d429606990a4a1cf095c8734217846e085a853c40f214d3f963458fe4a5171034276524b81de4a2a212c4252495210e0a38842a167094485951dd881a4772841c231210544562f29114a52f0d2419947df8c361f7a891c5f9224502ee06980baa1030934840509181b2424267cc0e519f1412e2f3904a8fbb1a3c3ee47db82661f6a3e9c68f0fa51f4612387d0a50b039c94251c38106470a94ac14f215d088e02082228753101c1d4518b81ce462a949c397228540b6343902ca007101c8014eb9807a3ae2948c637018a0b8a947c38b06c1110e8268443055d3d7609f8f5ca0b70de482d528d86fa1b8a79ec2531e794a2e126829d060d4a1e0a89286a46f0f0491b83c4a513100407286e8a50f0c5c8f352858106428c31b80c6a503070494092838c6e3fb2940c1c11f9549fe255845b07a549f68208210840708dc2a581f1040549ee33f8558a4f318a4182527788be06bc05e52758c521924939c5d108d549c6293845f090549be0a286f6a4db17fc324526b806e1de437b800d076d4936077924ca4d303ac7f64e719ce2120a04fc5d90bbe11ba02cc2510aaa016413d8211005a42b202cc05900ae027a933c3a30781499604980910bc1498e218920aa4c318a420f85fd0bc1497e731816b005d4976163925b81d61faa92cc415086d495e76f8640a4ab19f47ff4f8f89823e3c25d51cd829e0792483c0d5120d0b868e680fd2119003e38287190172003c08d42d985c2176416c52538b324302477c60111dd491e923844aa4a30524097849709ed13f60748fca8207053c08b90af020613f2927c0ed249b02143c04ff18d2613247f8524b814e49261368094a48f182c3c0844ca48b18942b95243837213ea8f7c3fb073e116c8f750b5826642d23c8d1e508b61e42920cf1b0f5a136275bc4691cfa482c75b862f08d548fe1e0920b0746119a91ec5f90ab142de1f390b707d548ee084866ca47301f491c490b80ea242a91cc0d3014148de30185588027004c1015205873e481291ac45b240948ce0f88214a46300dc1fd8f1a8dff1bfc050522f881201ea8e7c081239d01563528054a45b069c8e7522b9e3648a639981d8a44f14c40ab84f0856b104491042ab8556174c15a5225805642b2911c171235948860ab91c0a43f06dc87b521da2f2486e7a881dca43305dc8f65217881e0f1290ac40b07d5484e0769211889202b2907c1590d4e1044276520d81da02b2905c3a1080e0f02904c40d09d1481e06f8435014147b603f80a08f231e4c3c887731e9e47b4902c3f507a53d7e09a818d1ebe0472901c0e903d90d0e08d834324031d8c39051ff81a610d422f90a4a3fb06d483251fb80fa034c05c51f98b4217e432351f7a1f204ba3afc1d70ebe0d0a8fac40907cd47ce04180e7015947c60e091c4a3df12bc1e9484381fe071c09748419086210403d51ed802202823f1c0850fc547ae08091aaa187011c86140198032008403d51e9802e007c03d50c7a18e045a8f3c055022d47961fa845b0905027e7a7809ea3c701bc03984f0a3c30e8c1e151df801e02828eec4490781476e023839f0efd476612b85b4a3af0c5c33651d5833245e28e9c0870112178285cc0f72171474622f819d017142b620790ac857f0afc05b51cf88ba02e28e6c1a1211d472e0dd90f6a3930e7c2b183d4a38f07147f6516f8bfe45ba8e2c14d20c9470e0738780a38300e4076807a8f2b1a3424486750d3a1f943ca84b0a37f19c435e50bf86f242fa8dec3a5078d46ee2fc8f78858f0b1c16885e0a37303e408851b7805a0f8411650b3881e42ca8dac0452367))) (q (q (ReplayFast.packedGroup 6 0x42fc9d38b23257e444628b8b048dcf188444488851db20df41c286e6a11749940b74fbd8612171c5984ed59e1a177c16f4c6f9d720ce2599c3b51d8a3ef481347c58c461054378475d86da1f147ed430986122ce23a1c0c5039d0c269db867506120df43a18387167629bc34486211db2200c3758fb915e6108c4ab906f20461aec35f8a331662179c1b4826b1daa239488b864316691d0e18493b70cea2cec344874306fa2aa44e4895707264ed48888a6e8e8719d49db830903162cec1be8aa912ae0e6c9da82b70fe639a428e851b1de62c8c5378b331e0e2c12184d2b10612221444486e7a2a22722184caa921161b9c95893bd0cea0c249da89568613132424486890d6619d43fd87f90f921e6c3d287af25ba1e6428b824314c6127c25083ff027a0cfc3ad875d0ed21c643ab91a109621b64023839f23920f543ee853f26460ee41a8830b061217cc37284190f651b9e6378b228837186429f83810f920d4418583090f66107420d84610dce4eec3e98743046e08529e0c7f90f3612822ddc5bb0d75422e637908aa56331bc9de851b1645422e34a84e71646132471a4c6f98de1a5495889c898df31bc7ab848f277a19d497e904f146622144ab8b310bea41bc3fd87c90a3a2c1473d8e6f0a1205b40b58ee70cda422c1c28a6f25ce3c1c1898b33277f0ccc10987dca1173bd48228b3298df2aa433a93bd0706123c4ab8c6f06de413c70f8e37166214741bd85090bda2c1487a908b14dd1f762be87dca01741748059138a77b4edc59d471784861c5a99ac53f26694eee30c856aa76f4edc9dcc38b0dc14ede33a86e106fa0e5c1ca8aa91672255c4e48a6f06de05741308f6b0d7d4ed61b786bea7670db47ed51a7848e469a825d04b0d754dee9bd8804a2334c3c7ee9049005644629d8c5d70db94ebe7138e2b0d2e384a9d6c09d198930a661492f50c954eae2fd86ca8f8b3cb43e252e9a62a4ba284cd3a70a8e177484c8364a753142473d53a7891e4c6a9d2c03d00760ca298dc6850cd94ac6247812d230f3b4c76591870979051e0a392b09f771e2c3df853d0bde4c6c7dd4f9391ce3e4c9974e8f87263a3a500c30b06121b9439b820093b327641da8a00a74703b486d52d184ce17fc17a92d0871b05a41c653a1818a3e7a78cc6211db12e9e1c992b693eb27d428d8f1893eb2e9c4fa539f8c26179c80351118c4244443f9539d8c563ab29cdcd0d033a372a9ccce271c4212746a8539780fa034c051529b8c564a6a9cac40d09e14e4e12382fea72305b40b58ee6a71f37746b3817d19c93ede3428fb68dbf0e5c36f538d9a1a06bc6c2538b883e113a371c3970dc50dde1bb901e9fa73f4c08e4eff86ea3bfa9c4c323250e0ca2652c18319491ed68f18fa68a5f1ed429741ed82ae07b23cac119067a1e529c3c40d07911bbe37792588f6b1ec43da538589a219d499785871f7e1efc32c87ed0d314c5601f803d0abd4ba69749314a707103c88f4fbf8cea0ed47df932ea7030e5c798531d89124c729bfd2cb044a3bb29bec42308a14dee3cd849ea6f3165c860535b89921e649ad849ea6ef081c1574f0387123c0c0b28f5702c23b9a84cc6670a824262820c5f920814dd62ed866ca6e70e248a85371880a49029b7c16922a54db62809328a64719e4359848926454dae2bc9366a6d3137484b53678d020d2435753658a960ee29b1c4030ded4d861da9258a6bf18dc235535d82d23c0a9adc579075e3a129acc13d09414d5e20a87b2a6ab23941bd46c38be6188c3615353841e0dea9a8c57921814d3e026804f0aed4d362ef82aea69707dc19b534983ee08b29a3c6110afe1a2c2b346ff80fe036c0b986fe94c700cc01b84a494bf15fc345869a94b7296c52f905d14c54a3e135928ea64714fc99147718ee201729a2c42909f54d0e2399258a68310a4786533f844a4a5a829c68120a54cf61c99068a613108c9948225255e13ec16c830f26114cee3458564a67314fc30d87b2a66f123c33653358c361bc2999c33d1da51e6633a8798a5bb19d496e503d891240f2998c61526494cbe1da9114a65b08ac19944a3a1ca0ebc251532b84560cda146c58705194aee86092bb03d542563c991e4900306e40f247c38c6e119a251c6750ab20c9c2bc810d09451e6634688008e9f19d419e830f0d3a43943f383af0f32127a146c5eb0a9e1f0c3cb874f0fb20a342e2863e894742542515329a2a64a9474953278bca161c31e532588e618f23dbc6150b0e17941da8473222a1edc31e53238d261f82990c213067a0cca98fc62d0ae94c7626484a0a637096c3d95319881a0f02951c2692545110e13383a30c16099c2a0902d041e110a1d1c5410c0a40b41d1930ea62f00f401c82aaa62b43949868558a627009c015816ea62340b4472904f074a4c32987d02d11ca4c3620783c0a617107c22850498d0e412297cc3b525f14c260e083389d5717f4755428f813a17dc1475307882a10f2665cd4f199605f46e453058bee1eca981c25305fd4c060c18dc899fb33f40d78d7a99db06640ce8ceca5ff09ac1b98364a5fb0dcc80f4f0f8c2a3c3a97dd14d06c93026604857d182141b683692d2a3a7474c05642ad855a021415952f98bca161c88a87b70c7d4bde20f8f0c87470e8c2f052f581de02c2979c5cd25e3175c22552ef87460f1a976c6071e41) (ReplayFast.packedGroup 6 0x3fc45928ae109761314a144ae18bce0f2ca12856494c34ed44ac4a279fd23fda504c0b51a410e363438a711f860e34a18498b8bfe34521c6c275071a0df45a18687070e25644c58aad276a1fcc7348a0893173bcc40186eb276a2aaa49fc5011d010e3613a8b4314c2076c343866f071a24fc4c58e7706d21afc3f98e691de62cf24c5c66f0cce2b8477a85e70be617d45718abb0c56289a49fcb430d0e282440186eb27664ed47fb8667176a25b449f8f13273a43d44c5899f1fe225f25dac68713392826344866f1de63b642e2861f176a10a47868a091ed6267280bc68712b10e3613a8687202e45741c6942b8a3a272a8aecb430d0e45744e583831555457655586890cde19a44ac93b50ff21ebc28b8b2520533b4c8148e88a02f1a1c583827514c2076c343866922ba0e0c21484ff1e96056c5558b430d0e1a1433792fd1cee3cec57a8a3512b20da435d809d0ffa067c80b515d84ea1a1c9a089ca84eb1a1c53841fd8c52203c73783df011604140e0816f005e457413a831b03f92986343942b14e1251e53093b5128d50be7698a90a85750aca1794318d0e2d12a17c6870a221454286888f111a2c1c4e583db1649289e7568a26a85b28d459f939d15e950ae3438fc314e150a634585e70afe451aa13c5e7268e50968a086baa8470f2c10993ba96871a143438b42951f185430b8a8ea8432c6c58b85871639507e2d0864c85070a0c21e541d8c4e5042a0dc63308cd3f1e0458fc6a833119ca0bc40907d55056045816ea82317e477cc5a10c893b5607883069d1f10a49f643db825a18dc06283931d1e073c76a9411044a087ca0990871df202441ed82df0f9e0cd2a09c15700f61024234541187263bea76ac0c50c6e03c476a540f891e3eba7a2c2311e8902de03e80b6a81b0a84926527989ea19b292dc0eb24b649e4066540b8cfa1b2aa04c6a5280f12d433654059c1a352c24e8e04a01b3f942be900ca80703bc1834e998c523c5a2acc09d0bf21a1c2cb8e850ab20ebc0ff8e98a8034aac9ffcf6920454ff617a82ae9ac715046b153b58cf24ed29fdc3ff26c94c060be9300a4e30364938527781b249da916c081245943f60ba90fc8aa319ec2a853bb8d1e4eea9c5c5fd27153c0e2ee8f029d8b19ec76250e78092439a9fccea700f6012423451b5806a46d29fbc5ef27d54ec628193f527623c42221c62b05ea110a9fac5cd0db93f3e3428fcea7e71a147ff48219042077a9f2d3e520454fc63009314a7d70ed49f552278ff61e2c9f54f099e12489a9f2c57d27c94fbe2149014a7db031474a46ef882a1bba9f5c47124b1294660388e514a14496308857f22494fa630a84770c794f9e308863ca7cb3fa47975125a24a3cba9f1cb450b0e2d4a83ac0f720e93c3e2f48f0ea64f185423b9326a57b027495e43c387420f0a682c5790bfe18ac68253e188fa17a432053df8c2618f284cc61f21314f762a186311d5916ee3f387e50dd639a42dd517d827245f29abc5f326ad4f6e29e85ef27ad4f660ad909aa7af1adc31082610f654f5634286cea173081c85c505fa0be0a429e9c6b704be17ac3d951318ce644c25b0c47708fa2d829e8c5ff085218a46a98f7908ce0bec75352f189da17f4208840d25e23c5a82dc60920b51b4628186d085b7099c31582f505b54f3e2bf87dea79b17ec6a94fc987ca130a3b6c4f909f619a47e442dd84ce0b7214fd0170ed90a4e149829f0bc14f2e0bd8cbca79318fc31e92890d314f1e262853a8ea71d4c17743bd8c0610841de802ea78b0f2c25853c386e24eda9dec321232612f23cec6870f390ef61de844a8f3b19d43ce53b784ba0b9c1474f6b86de4ed40ae8f6aa74f142427b537b8bf24ba634392e8a6b70434190531d8a864cda788cf110d953b4676890228e971d2c1aa53058cea0ed488c52b18cea4c72956c5e70d75446e19481012235499629e866520453d9e21185051e223d9a8c3c02902dd449e24784ff1d7e108c2845025a04a1f9a3e2c2610f8944662c391272229445e04e828f0312061c070810f03b9427e35b825f213310549824fdf8cea3f7a6ecc57f0ac90dde0968669230d0c261b4835883b737641bb81db06122c8c7db848909923efc5794fbd9cf2239a6ecc1db06ee161c2a4863906121a549d38d638a8616bc6414c299d720cda3cec48926b5128e042920c86ef0c241bb8b31217e0de4282911886ef2cc451989570612180434185410d2a4e9c59184e70912132434683771f6e128c57943778b8e0c220edc1db06ee358a373c3851db10dde3ce8309166a2aa43738377231e3c141c48b050a3a2722373c689061219d4342837521321b3c9738b230a0a29bc24484c915e61b9c1da937a8f3b0c2459a85fb20b60c242fd89570a9219d4519836b04be3edc57983b5013a30a49d38b230912132424f879d1b6f1efc3a68ec5051e15e49564c298a8a17541e38c289ac72cd478a8b3a83b73ef45988b350a820c243418f151676076c2828af30d1217ec4ab8695274e0de459184e71466122426484a3813a128a3a7ceef066d128e670874f232e41ec2518db91bb60c640b88d6499bf0e043108261213d076e18485410d063c5459d86890bf6255c34a90bf274e28cc59184e70912132428d911715e602743a78cdf0946465c83d83191b6e37640ed8d62a22f15041848f151676)) (q (ReplayFast.packedGroup 6 0xd42186c1f3149a0a0413a86810cd211d47fb87fb0f7e3b142bc857b061a2eac5f884290c5e15d42b984ff07c2264420b90c11525105e47e88ff0ffe27a456d430d85021a0428d89d105021a443378a4d04ea1ad424492651fee1fe43cd83b5094a03ec3fd87bf0aa207d481384cb0c261fcc7348ed91d8a15ec2c5874d082e0e0418687110e6e04449e18200882f07cc3408669082e13fc84d842d177a476c54644178d0209d45268ff70ff61efc76285790e7e0a04348866f0d6a122493287f90f360ed425280fb0fe639a476c851b0aa21ff439485ed0a7a056c0b4841706a2257a20bc681155a198c53243518e9a1ad41b783510f66106420b85948e7f2454860885a8b2b07d401a86e514021cb488b447583e6293414082750d0219a45bc8b670a3610a44f084ff12e605a48118abf0ff61ffc3e48a850cc64fb45c783cb0af61f4a0f9ca4d050209d434086690a22145c0f98be917ee3d2c4fb8b7883e70a0428e861f0a2209d452685ed0d6a14f4340866903e6408c3fd87bf0f161f2423a8c0314263d2c77e8b9515ce0ed420a93571d8a154492c93db04c608f420187cb08b61cdc39f86fd0f0e165434782150ad511d633482750d0227dc18e8f4b140a266c77e8adf0ffe2a5c1bbc39306ed0c763408afa83e70a0428b851d0a22115c52686810cd2108c21681f3170622ec45e89e112e63a249b98d150ffe3b2c26d8a850cc60fa20f9c4230d0e4bbc20985d10502187c13a8a4d0bda1ad429e8681076a3fdc4fb87fb123a247c3df878b26ae3b142a89259087a26ac11e840303e611d404e8a5304023eec39c831d0de6043c6ac4e3f86fa0dda6f3c6690f921f4c1e58467098611a4959928086ef1a041bb49f78bca0ed44fb8ff69a2b2b6c7898abe98371a044af49739e9625ca5aac6810d0a306c5a1d02304e92b8e31786870d0219a489c83e509b63fea570c53d06da4f4c3fd8f8c95771a04586428185021a045868e9f12d922d634089d0850322d434089d10a260a0454cc681149e2cda540c57b0fbd293e3348f4a949b1a043428b5485031a14340828116a928262bd8e3e85030a043408b1c93ef3b949a147898d0a19a4505428192da3a7c5108275116a1a1c340866f0cd21b7480885cd0bb2175c30786350b5e13fc7f189f7050227845c78a850af62822140c5ed0d6614f41da847326861bbc3c4878b0f2e1fec2a88ec50d7a07fc2bd836905020ab452749f78d0227da510c681169d282e2848e7493ef3a7c58649e982da08a492f496d8d022d5a4a3cec51ed21af245ac68121c22d5a447c2751c3e38bc18d8de68cc71a1c340839325764cb22e0c4c71c190e363fd902286bf18bc114846b08ce030c81742758d021a1c13a8b4086b73fa495b42c18ff21ebc3fd87c90d1619bc2b393210d3509d63438b1716860e341af868906b6076c13a85e722121fe43d78f2f0af24304343838d16860d7c344835b03b609d42f391090ff21ebc3f98e6909a214442868515111e184c76c837d0cde1a7419e82c1285d09d6160835f16860d6c0ed838d0d0e19bc33385c10c4a09d47fb903f0cc62a045108edd128d198e5a182750cde40fc7fb86870cce50b22e0c689153217043fc87af26a23cba2e0cff720964f745c342c186be0d6c0ed851516860d7c1ad81db0c421a243318ed910061bac88485e70bc61704337903f100e1d442dd8f2f0af20e3434388b5276a0b044cf48b58af21a1c1608a4d14162b8c0b492fe8cc70d7c1be838507020d7c5a1835b03b60e3434385110a1a22d43f386eb1fee198c7408aaa916b0d6c0ed835f0a1a144434484d1071a1a1c337869d111e0cf47408ed315ad223e4f488b313ed0d6e1ad82758fe639a41af86890d0e09d43108ed9111e22341be83850702272c8a88aaa84eb2b8413a48b38cde19a4805435b968619bc4598d1506b522ce3438eed16850d6e5a18ff7071a1a1c337896d25fa4bfc55d88b511661aec2f185e706b618945c34abb8d0e2d0c4b6838d0cde199c76e86250d76179c59f496d96860d7c7fb8ae10d0e19a47a58abb12da1ffc5404ae196861a1c5708ff70cde199c776827b0d76179ca164eed92b241bc51a4d1586d21afa59ec38725ce2bd6189932c95c32b841af8689071a19bc3fc87af070e4ada570c35f0d122d0c1c686870d0219bc555822b15c24adc99687e725761bac16d93b314692b8686085790d1219bc1be8393139616ec3cc851d164a4fbc58347178bce44221afc35f0d0e2aac3438b4328620e34798871706fa19bc4e58fc314e209847b5895893b7108c27f4717871a4e04a18466393ee27a482289da86bf50c4897838c86b70d7c79582ad040e3bb2185c4d10ff21fcc3cd87af1d220d6c331865b0616128479787170d392986834889d03d50e3680b838d15c229840ed8b430d0e1a1433786670ffe2aac59e8ff70d762bd42f38f3b167e09ac9308b0726de50aa59ec88d111e188434487f31cd23b641c2937313951ffe310826107020dbc3ff93b495c32b84a184a6195c21a1c5a2838d0d0e2d0c59e861d0d16345455583811db2200c3758a609a2b1a1c1c68b3d1a2a0df41c289cb1d03223c44691509a2b2d0c33784d128521a1c34286671dea2cfc79d8f050a222c1a5dac047008a4eea570c38d16861a1c3378669167a1a2c30e86dd0c4e18cc59f8b070afe) (ReplayFast.packedGroup 6 0x3b641be88b4855b12a434286691e960b04048868904ea1a0415684650b763fdc53c89ab253916ee3fd87f30f7e39a47628ed90af243043c444658bde1a2429e82b70c423b6440388030f7e1bac2a8932f1fee07fc5a88b0f10b6105423293d715650ab616080910d121a04342837d22664a7445a8a610fce1bac7fb8f5915650a0e16080910d121ad413a853d0d0a19bc33487370b760df436c81f30bda22cc9f789c30a22076c7a589c1076a3fdc4b984150ff61fe44e787b30f7e1ebc12d8551256e07fc14189b7136a0e0415689bc9167275c4e345bb93d21cdc04886890cde07cc2dd827503e60244344861f123d16ee2dd88b3138527a64e382c1012209d4342866913af14340ed8f4b138213244df89d28e6f0b0404882750d0a19a44f487370d1227e42be8ef3100e20143df87af1fbe1e6479789ef13ad27e650789f9099214344df81db1e9627724f7cf4b03b52456048891504e927a613a866f0e6e27a42f68ef5139927a639b809104ea1a1450789158afa245239bc68513a60df413a90230ff21cdc4e649158d1219bc334891493c313244df45958cd216524dfc3b51fee401481349bb870229b24d5c39314c1269e2be8fee9337244419f49819e1a2bb24b9d32f12db3da47fb491f9da23b621bbcac9159a161c77042c1858229ac1bb809105021a2413a89c50dcf3b44161437785020b04048827510ee21e45359373154a1a243108ed107023b62161c6210dcd0b063428b1f058209d42f6866f0586271428d851d16262c049f78ef516310b0e04882750bda1a2433785bb1dea0dda160c0910d1209d41be82c1154a0b0c4a9836f1f1a1fe43d7873706ef223c58c42c385820ddc55242c18db20df404882751cee0da47c682c30afa0b0248ec5872649245e1be8736922b3ba477983cb100a12ec3d79008922718a423349118b1e08ec95548bda3621c8245dc4231d2639b245ac66f0cd240a2447c66f174d21a62628e8890b71ad457e8a79147a216c5874867813a339242dc25d21311f7626881da8f9720143d788070f7e3b143cc87868f1b1bac81147898c3e188453493ef14d91e1e57e8f1316591cfe33484ba8e6f1ebc3e3809104ea1f749908fe48ddf10a494f46d7882a4f6a1edc36f12a50dde1c189c4858739dc57a8b1885031a1458f41f38d0a274a048c68105860f6c28a89d10cde293413a85ed07b60b0c60d809106de3e4429281f30d021a1433483770dae0a0453b46d787b6145c55d43778dde19bc52682750bda0f6c1618c1b01220dbc292868106ee1b5a048c3db058614940f986870d021a1433486670a2a14442868737137e21a44338acb15b618a415c8a0b2136130c75592c10122058c1ef8f328e6f0b0c1ed850d0a22149434086850cd21cdc0b4912721362eaa39bc2c307b6145445a46ef8d022caa140c0c505011b5e7c88a7687b70f6c4b646638a12391a306c5ed221117263c693ea871b131c83e42c38d020f6c5ab8a990d022c7413a8a4d071a1a0457d8a4d03e609d434085c905861efc2a881ff076a1e2c2f686b30a7a2c3451d861f082a17fc9ab843d0c1a096c04b93fd14ed0b0e3df82751d8a15e452687510bda1acc0f986810cce18a451d85ff24da0b9417a8a770c1a104c161460d8c4214f43068fba85871884759846b156202cc1c082c28b93172413a8a4d0bda0ed43df85510a7a1acc1418aba8c1b0dcc9eb8ab08b931a043df82751d8a15e42a883b50f1629342f681f30cde3de42ff8a3b0b9218344af42838f16105414190988b931724141464181de42aa306c3711b6d16561f28fc9202a41dc0958ef688ff027466b44758bbe4d72232c26b055910662ef846505c5105e1da86ee855b17fc97f837305590f6e78a81f2861b16d432642b98852426c0e0929e85033e7c50541f38d022c7452682810d0219a40f9830d08463d2c27f82b91762260428a850d13de2eac0b48acb0ffe0ddc54642b98cd20c347a5868105722cda1a8d205201e479215cc2811442184c13a8a4d061a108c81187fb0f9217b4340866f0a2a14341a889fd27de28342bd868f1dea3bac77087d305720f2c3e189ba86a30a042868a4d0cd20c3421184ff0d0205a41a88adb13221ffc9a08a9286a319a4186842309fe05a41408a2104ea293481187fb1e961a049f78351155a269c3ff837715350d462bd8de6861b07cc14086810d0a0c34292850d06a22fdc9d48bc086a30c3434086850a4a07cc3c48b6708fa142472c430d83e61a043428669061a282c5d8430d83e61a041868b0c863b11fc21f80dd0c810c36140830d1442184c2548275149a17b4340866f27de408c3fd87f90fe61efc3c5879b1cd20c7476c8ef50cb22e3c48a8911134e0ed4762849f094a162c2c4813f248211fc04c843e863b09d452690230ff61efc18693ef08522884140868106fa1b5c1a88637082e0f6c2bd8ec506390f6e48b8913155a0e0c1ed8a0c882f1a1c342866704e24bf4306435186fa09d430986810cde0d444d38a9b070a28343ff913315590d4681187fb0f921efc2bd8eeb1dc23b1415c8a84861b07cc13a8a4d0bda0a0435a853d0d0e1a043378669061a247c5fb8bc1172a2d54348851b091210a41da87fb0ff21ff4509926509fe1efc3cd872902d2056c4d58ec50aa21294573823d01f61ffc1b78a9d27da0e4c1d4888f0db2)))) (q (q (q (ReplayFast.packedGroup 6 0x2c5a6837707be0eb21f1c37f20010f7e18d833f050609d4048857900160b044f08b2f20ba2c421d6c00b16410dde19f86870c4a15e42b983a91eea09d434285091c8e152c6f68eb90bfe19121adce050a96378a19fc275012215f40058b4d0af20cfc2b9862506b50cfe19f835b8122002c34393e2867f1a1c1d484230af217f43128f751d761924227822b22b20a5c9c9431b8d0a002c5ac431781d60b2c9c942f1836e13f2160c41504ea0ed421885ed0122408c3db89e10ff61fe43df878b0f363b147ef843d26c215e417880df04ea154401a80911d8a163c2c683b50862002c343866f0cd20b0418d8e450d2e385418983171c4235640c18962863714942628531094e37540be813b10410bc600586870cd20ea497783c707923e9439f8bf9248a2fd2160ce4725de0f1c1e48fa50a650a0e0058aff02c7058c31686e31381058e13a82830bda058c3378f3106fa2a847e18a672002253a141c68515f907ee2c3861705ce3b820b1c00b225e2bfa04dc62f07ca3f240e0846e8017024413a866f0d1207ec141809b06fa408c1ad81630016024433482c10a2a076c7a5851b0e6e2bc204dc00b050602440fd82750bda19a416081630a2a076c7a5851b0d1219bc04d82f10852426c31b90231dea1fcc45b8b75117225bc73488e71db22e342e2929f1ed6022c2338abd07be497c957831b25cd0bc604d800b012219a416081630a2a076c7a5851d0a362d7448a8b628137002c04886690582058c28a81db1e96147404d89650136002c141809103f619a416081630a2a076c7a5851d0d1209d433790230fe639a476c85c51ed62cf455b409b80160a0c04881fb0cd20b040b1851503b63d2c28d868904ea19bc9f7896920461fcc7348ed90b8a3dac59e8ab8801702440fd82750bda0b040b185150a3a146c344866f076a3fdc4b987fb0ff21fcc3df878b0f361ebc7348ec50aa23f7c2c6858f006a0eb404d82f11db2170c21e843701be12147b7879300161cec1008f23103a4fbc40c42f18cd2024416081630136426c0ad827503f63fdc3fd87bf1d8a15e47ef87fd0e520a0c28d837d0706067c17892fd1cee0da419f90c11cce256a19fca3727de28c2178d0c11559026e33780910d120b040fd8275076a3fdc3fc879b0f5e0eb43fd87bf0aa200d4762858f0b1a15e47ef87fd0e521fcc734878b12e60a0c15b85ed0cd2058c28a81db1e9614740c586b50a7a1a1433383e30826170c27f8ed902b60df41c1819f03661194219843f01363c6c37982f10ec21ce419f869d12a2027410081f50fc2126c0c283691cee0ddc94d8a248137026404d894d25fa24f2219c4331ede03448558fcb1909119686088d487c700d421e843701be12143c9873b1ede002c100809d102d0eb626a869d027a129a141c09103f60b040b1851d0d120a0c21483ad1fee1fcc73482c314d10eb61418429012207ec13a86690582058c28a81db1e96147434486e714f90a0e04881fb04ea17b433482c102c614540ed8f4b0a3a146c344866f20461fe43f98e6905860a0c53f8a7d27de2a0c48b8ef485070244344816303f609d433490230fe639a416187f90f5e1e6c3fd878b0f7e0b0428a81db09fe17b47a5851d0a3619bc1da89731d8a15447ef85790b1a163c01a8283055a0eb41f1843f086e027404c85c31e363b643b0837d07060cfc52d869d25fa131451b8a1f227228721f1c18b1ede034404c80d921563fb464243ad90ae21549f78858855b135408784a68507250c4a293ef129107ee04882c102c614540ed851d0a361a145878b2d27de0f8c5a54163850607ec334909b02d210a422b82c1012209d41568f4b02c6408c3fd87bf075a1194331842912e63f7c5a3895b253e1ffc0628a7288cb2ab47ef8aa0875b09d4334816320461fe43d787fb0f7e0ab47a584290582024431793ef075a11942bc85750c5e4d3c334909b0d12223c0b4835f04523a4a331caa1129e26043ff8a6688cb3b143cc8af0875b18bc343866907c20eb4875857286bf217c42887ff1029058e33482ad1e96426c0b184290582024434482750d0a19bc45088a515fa0f8c5a593ef165a132424493051f822d442bc835f1ee90f8e16082750d0a19a47a58afd076a17bc04886890cde15f430c8fdf201a1f2c76c87b9067a0df43d193be855b19a416080910d0a076c505850d055a2cb49f78b4b1c7e2452156c0910582076c28687dd0d1209d433785ed22124f943fc87af0d3244c42bc8e99168e4fbc59441fb85060b04048868904ea1a1c342866f0cce0ab40ed87dd0a221434587887110e62c0c2f6910927ca1fe458487af0d3244c42bc8b0b1eea18942b983a907c611945768eab03f622ea232c431076a198a156c68504ea024416086691e960ab436c873708ca2c3c58490231ed23f7a39bc2750d0a2bf457b9023122a245c3fc44658582024413a86850cde17bc1da846516962454806837d2665119604882750c3e1a2423290228db316ec81187fb0f7e1cdc28b8b271fbe2bc2156c6691e960b0404882750d0a0ab42dd86d90e6f2c0c4f08aec8db3024434282ad0b7609d43348f4b0582408c3f98e690ff61efc344861f0a2e3b6443e888115e20df476291510af22a9c86089ba8b772c3c28b8b2c855b1a143348f4b01221a2413a82ad15fa2bb4811861f08cb1fe43f987af1cd2) (ReplayFast.packedGroup 6 0x9d414085ed00121a1c34086691e963c545778b1b284211cc30a863d0f1a1f5a20ec275050217b4004866f0cd20c4c580909b2286254c0ad837d1ee23f0c53543e59f8600221d8ce9f00110c4e1898aa4867f3cb47c642c18a7a021c3ea82c086371a341e8861b134d0c4e9dc80088583185448e4009801600245904219875e1192100c5ef0b923b12043c6b70f890026342800b001226cc048843d0fba076c043868504ea002c0048c1d0bca0cfc50c82c103aa143c5fd820117924fa423b852e84031a1c34093ef1cf616bc72f8f091bbd002613a9023010e0cfc160800b01221fe43d787990636129c0048a1517f2304c27e8c050a264fbc5e240098122002432d84a7063609d4160866f0ff21ebc3cc8087067e080430a8617149e076c3ee849b06d20c4c1f283b104310f9630a85c504ea17b4005866f151e2efc59e932d159e0df43a543b18d020b04005868727de16bc50889a91cbe07548188dde8433002c3428667175a2fd454a90f5167a0dea100c0910ff61ec416082750bda08049f481db06361fe43d787991e26002c59742018122002432c84a705821fe43d787990f361fec3d887bf010e002c13a866f04fa080448d890511c2086457187dc840317b431f863d01ca4aac11c854d076600d421986f70f26120c26882010d4109f626a93590d41086600586870d02011c48d890511c20f9482e862f0b4e3fea100c5ed0c7e18f407292ab047210742a64009894e0c6c13a85ed058219bc3fd87bf0a9a0ec41d992ab006a02443fc87af0f321ec43f984330d66002c29e86990d363cbc26a8499122249940fa856704323b8431e80e500120804241827d0f26241437b42018d3213543ee87990d6608047898904801317b431e8911001210769188761133509f624185690f26411448d86f6840318f4072803527921bd4372873d083a080413e86f08ad3120c4708f408acf02443fc87af0cde0b0434c87dd06361e6404384fc8433021c3fd87bf04ea17b4160866f0a9a129c04887f90f5e1a6c34c84d50d6612649328219067a12743ee831b0f3213f430b833f00163c4c5fa8a95265608ac0a38d4889fb002c27e421984ea0b0495581f50122244410c86fd0eb6266a253c31b04ea0b0404887f90f5e1e64043800b03fa076c253861109fb3c4c5fc44a78cde09d404887f90f5e0b043fd87bf0bda1a2c2a6869909aa13141d987990f621f24043800b0cd215941e584fd0c7a129a27ec0910d160b043fd87c90aca0f2c2b387f90f5e19bc34c84c504ea1efc7f289112556002c33491b501ca3b84253c4bb17f10c6e13a85ed058219bc3fd87bf0a9a0ecc95587f90f5e1ec43e48433010e002c0488b9705062e4c34586111dd63f9434c863f0c7a08c426a80e52369021e1608275063610cc13a831b010e1fcc81141fd8d164f92043c7a30122002c043828317261a2c46088bf04ea0c6c16086850cde19a433384fd16fa408c3fd87f90f7e1ebc955869903fe131439f84bd079615942b4861b0c3a084c5b58a8703fa10a41c384a725360dea27ec7990f1a1f9a237cec50f7e1fb42688f2f0cb23f02043c08706350dde0fc8278810f024423783af08ca09d41bb85df0bfa0b043378087093511be005868516b20b0413a866f08dd129e048866f0cd21a6434d84c5067a4ef2250c68b22890dde1bb82c10016024413a86850cde293c5ac849b8fba076c2f691090ff61fe43df879b0f5e4aac79786a103fe196419e935b094111be2f693ff0a9911962fe83ac86ef1a140058b5906d217f416082750cde17b47c687fb0f7e15341d78377075b108c280844a86ef09d416083691f1a1fe43d7866724c20cfc005809103b63cbc3458eab0c4a2efc2898a10867f0b0404882750cde199c19f843d0fba0c6c2f691090ff61fe43df879b0f5e4aac2a686990d4207fc1d78659067a1284086832106d20eb4237846506ee190c7554377867e10f404887dd063609d42f6910905821fec3df866f0ff21e6c3d786a125561a6432c84a103fe0cf4086832106d20eb42fe86450d0210f4160868501221f7418d8e5f09ce119419f866f04ea17b488487f90f5e1a643fd87bf255607fc350833d0f361964250810d06420da41d685fd0a9a0ebc2eb844f05420ddc1bd4465867e024421e87dd0cde0c6c16082750bda44243fc87af0d321fec3df92ab03fe1a8419e879b0cb21284086832106d20eb42fe868b0016119432386251699119621e80910fba0c6c13a85ed22120b0433787f90f5e1e64350833d00161192237c5df0bfa021e043844e88cb2cbc34386810cd204b419b880d0985021e2ec85fd010e02ac325443d863619a47a5800b15fe0b0413a843392da3b121d6c2750bda0b0400580910cde19a44a38283172646fc34587f90f5e1e6434c886916f90cfe19f800b165e04b4334809110d20b04005866f075a1fe43d786a1067a0cd4219839314f510ce1d687f9025a002c19a8389156a0984160812d066a0df4048831b0cd221a4005866f0f5e1a6432d83ad0fe63a441aa83df86de258a1d6cb4306350dde337866910d204b41c490590d410cfe13a86850122002c16087990fce1bac19f85e522122d6219fd02318390b0604882750b0e002c1bb831b067e2e5c2be8c1317c617b42bc8ff713c21fec5fc878b20ba2f149f582c103b50dde13a80910afa)) (q (ReplayFast.packedGroup 6 0x52419981bd25a5210e03981e49043112c3e8c5d50b9e192a3cbc03d1e92112c2a085470cce208419287970fc2093407f82111dce0bd43e683330fa204b4785839a8f2f20840ff8f49102e112c2ee85410a8e210c162919b06ca15045a28b59156a4aac3cb87f907be3e32421c5d50b9e191a410c319102e15043338b450fe22d6240ec5410a8e00f41268f3f04211f462a185470fa21f847a485410cce1d6c840832501fe051c42184391f6120660a481e4902f112c2bc880d8baa173c32247e18a86151c3b0c3350fa20cda0e3c5dd0b9e0abc3f082f505f60cdc1cd8761024e071c7d847e18bba173c15782f505f61f323c6cc19181d1dc63088615177d1cde63a8c71086a30aa225c44b16a60d243b8444b8a82150c333878d0b5e33a4356873708220cdc22587e08fcf3184633828718591f8659d84e90baa176c25b812d08ce1f564ea85131621112e2a185410b5e173c22587cb8a06502a225c5430a8a15042d786670d5a137490b84c50af2112c28087ca889713142ed85410b9e112c3e5cb4516b22c845978aff0cee2cca3e2c66b0cce06f40dc810a8f4715042a1807300e216ca3c6cb530cce1aac3b8478994f60b9c51f47878c76319a3b8c5410a862d145a6857b1ac51d862a18547045a0ccc21c839a8eb715042a3829b049a084216fc5d50bba0e4c8b381bb05bd1d4607481e48e9714c40f4473f8d5a104479a473d820a468a39dc4b708cd1cde2a085430cce16bc12586ad0de310442d946e78afe2842372c9a9136215fc4d646e381b604ec0be81d68db3002433646a181e24c0a34dc3130b0e424c3fc468783b62cda342cddd0a563962340cddd1cba14b472c466f8b9a49ca331c5f30ce215fc89f8fb88b5b16ac2d6807a8cc3288c04e894a8cbf346c2318e4c8cb319c4a144657891e170a329c06500c213a2328ccdd1b6a05dc6b0460d8812119a2e5d2a51d264a9a2e4c59b0ae5171633e866c88eb11d477e4551955e154424785c3001219b420e85450a8e05ac0b68897005d170e025804f098516fe39981dc8b7b002499b458f828e3f5a2a8c58f0aa22d4c594851b139d169e2d3851b0a2e27b22d3c9fb0a3a2ea22cac5010899163e557858f02d2455444b91508b1f0e24557458d80120dec192456b898a4a722b4c3b508fd159e1e383a92616470c2344551a7722aba2a7c5f316e1153677380090cda125489d802e8a5f043c37b451f8a4e373a27ed1410ad5134e43b887900f5129e027922e89371824369429f86d6027414f836b205512661b6825f070210fe3108394887b17d41b886bc88730ccc0e1833685071a4c141441da6ea13fa1f2c009091e4dd473643e38cbe194c32b86610b790f6e21f85bf08710ece2a185410b690e5e7fb8f690aa10e5666783950caa42721caced90ca2333a18dd3ed28464a42189c5e70d790c2e29e85ef082a172a162c25104210a0e30d8ece850339a476d427d86e64bfc824918d1fb909d6042802e83f7002401e803b064d058e00493888123091496340878a5638c2005cf15139d002614080091d3e09f40fd8091010e002c264868d001209d43428163260a26fc78a8bc284fb00248088091010e00243348f4b03b61a1413e8e9f001609d428783e483f70244043800b09921a3400482750d0a19bc78a8283260a26fc0fd428380123c54048808700161324342866f16c62da4a148b648503002c28c82750122021c00584c9050219bc28581db137e0c6c13e86691e960c4a140c0091e2a19bc13a8091010e002c264831b0d0a19a414181db16a21edc7a582808507142c00542818d0a0a0c5c8427da1c200220fdcc1106362f0a0f9c5870afa2d1a005c2810016002424c83950122021c0f981db04ea19a41858009072e0e2c0fd80091e2a09d42f6866f139e2abc1f1895c83f700241cb8091010e076c13a866912e607ec7a589c083f7024404381db06fa00241c583950c4602d40fd41fd83e242a484141fb812209d42c385ed010e19bc81181fb1dc21fec3fc82eb0f7e1e6c3d783b3222a153c01b81fd07b6135413e8659226107f63e4875104ea02440438973001219a49a382c503fa3d2c0b143db808a3d12185c30b1e2a25cc53a42818016002424c8395072e0e2c048808703e6076c14082750122021c4b98669061609d42f6866f0cd23d2c55089c107c6253a185cf4b14cd0a060048f151d3e2c2a005c0090122021c0f981db04ea1a1400588a511422cb45a58f150b2a2d4458787b70f0d002e13a80910d16002424c8395010e07cc0ed800b0d0a228c44f8a791e2a18745a887870f6e4c1497c84d309aa0ba417587710a3d07f6556826114e507ce00486e100120df41c58397072a0a040f983db137a26dc13a8091010e07f42f6860d0ff61e2c9f583130cde0c2c0ad912d138d0c2e1308f7106150ece1d9858d0a990a0628982750122021c14081fd00123a7c36e862d16110a0628980090d0a0a021f2c9f103fa27aa1edc00907633a7c4e1431385062772140ce9f161d021e337828107b610f41d88b010fe60f6c189828104ea17b429e83e514d6021c57743db883a2c6c24c837d06260a0400482750cd2199c3138eab04b6108c27f815b20461fcc74883db06b112663708008887b3ee4577441d8502024413a8587087a17b420e84990ff61ec49f48b1489332d0c140443d883a) (ReplayFast.packedGroup 6 0x187c01e803f08e63fdc33187fb105623f201dc01d07ce476c218803b1f861ad446f891907a21cec490859508e6356c24e8e4b1efa13b239dc01d26f51ad628b88708d3f031400e803d007e0fac7868f870ba24c542ad867f0b6d0f967e1883300f606141f2869f0d6a00741f58e8f0e76231c47988f7082a0ed42f78797197e212c3f693350f723f7c7be88fc8fdb096c12f935d10c91e5e47b88f3118e00fc2d988fb08e6282239dcfc3106601ec0c283e50d3e145c46883b511a600741f5803f0e7612ac7be84ed11b216d42be8e428e770ed401f8e3c8d3f00741f58039007e240c48c890d076a3a3c46f83d119aa16543cb809d103d165646f803f124211cc71d43e58726007431881eb0456476c20c8f0c830b20cc03d8fc323d200640c2884107ca18dc214882f143a1cec418850d0d2220d42ca8829107220dc41d90c10af23b147be81fb0f7e20f419e87ed09921a7a41dc01d107520e64188637144a20fc50988392182494c2bc883d144f289c3cc4a13803a158441dc3eb08cd20ae33f87b1226a157239dc82f143a123c7378f07107220ac41f873b0b2a20a40b785f325ce0da435e87fb0f7e3df4827883d1fbe20da415ce6f02de0dd4973473b9e0e20e473d86b9105e287401c803f0a124e2c41d8a130fba50a21f2c82b105e0f9441f85171062123c28888350a06287c27b43e5943a144441a851710623c4c414848f0be60f9497383690d7a1fec3df80091efa413c98e883d106e3f7c41c43e58a2e20c40b783e4830b20cc03d8fc323d200642698a4d030a032451b8f130e7622bc28e88be946f28dc28e8519120528de46f851b118d1cee247873b02de13fc50fc5db0b791cee51b851d0e76236c2f98679091e4b9c1b486bd0ff61efc0048f7d209e4c7446c88d11fbe234a39dca370a3a293401f8503144a3afc468816f076a0e1c68981b31c5906160c2883300f61cec50f4595807200fc2ca473b8a3621f20c2c83300f6134c526848f1f5e2284419807b09a600648f48a4d1cde05bc40a92e706d219e47898e6f02b621b42f986bd0ffa1ca41c3803b0e7606140c481d3033e32d421a8d548e773c4c436838725ce0da433c85f30d7a1ff43948e6f02b610a431b8039149e02740c381d30332067c65a8c9f093a1cec6684a4fa5fa211a526ca4d0a2a3df43434a4d9f8624242878903146f3f0c0e385bc944b1a0c9f84a2180124e9250fcfc31151287633a8a139efa20f2419cfc3106622b2465c04d0092177c2eb82e29067284c32b88730a2e2202416c8cb1066145c41648cb8a3614744654a13809e01242148e948a970e7c02e875921620f4a009c54b00264fea1e1c4070785284653d8a0f87062962506c00923cd282e7a881d6940b39ec096929d018a3b224c2c687130928062f7911c93b7276c28449fb8a6207ba40bc96f075e205a0f3c14f03cd27c6029805713e204724fcc39f07a527c638f878307a50bd61178241048608f417a8c6493df0fe478d42f58bba15042e7854705ea317a48dc0eb123527ae0b98f5e93d305cc8f6498784ae3c7a4bcc983130e0f444bc49dd989a05d46354945809625124ebc40109063d0c26b49bb831e473a4d6c0fd22f925be639915f0baa176c3358541075212ec2338c7918f631fc22d896e928f251c59b49ab8baa15042e785430b5e215432549a9826641d24d3c84f11f1266e1fb926e93030db435e44a5891212924b9c0ed02ae07923c3cc830f0e31ea4b7c4ab160525b64b684ab095a310a4b6cc77095e31124b4c14923f909d6025810504e9253607681e6929306d40f3464f8c9e057a25fc66b0096013c25f4341846a0d024a3c5410a862ff24a2c0ff1dcd250e8c48780927b01d4857491f8376480a3e6c4d70fba136216fc2df17c240ca16fc7cd05be07a213ac5470a8a00e413a491d848e0b2c3e6491b859e471a48bc0ed10030554400491581d23aa2488c15525a52416333875b0649235615391c2918315f45ed48b3916606340c78c2e917318fc76f83128157176c2e79159089e47a4055473f8a82150c333873f0d5522de03a81e4916b03a48e648b39882068461948a58e5a075a3c4c78916a5223e4478c5691470554761488f98a6158c62d484f9906318c2b18c7882cb320c639854b18c105860b081651dcd0f7e55a83df16b1203633d884e8897095c2a085430cce3f9c7b287d0838f112c2ea85cf0c96112c4068541038e463c2a386671f320844333834910b60c9a434c41110a911be33d846e90b7464c3f0485990b6215e0be8173186d215612a83b29043436c0f7814903d201d48b3480d90422154406844a90ab15040e385430b9e199c12a85b500ee1044365850316763b0c8b541c7838e0d245ac8541168a19dc2f68543169a071c19e8b57204a3f92427c5ed128d205e8b88c3c8f2f32fc42742f584220c3c15841c78f2e22a442c88570896175442a8337038e2754781916706f6092c93641c790aa0cdc19a89630f2e199c19388a905ea215c7a488170896062c434837b156a0e6c0e3815d05a6340443ccc3f186206546254877849608b2434c5430a8e0cd419b835d070e08b41258c5b188e0634627485b9f1230e242cc7e110ab1e5c33392d885eb112c2a1854710421f84078814910aa091c11682f510b20dec83581b503c921663cb88578cce0c8a42ac8210fc2))) (q (q (ReplayFast.packedGroup 6 0x21962fa898090bf151c33642318cea40f20fec23103f9106631b841890a319c4a13484d87e627e22adc3870ab5212e28392ec9093184c54740b781a602da191c00906450ca60048328864b00241924847836e455a32ec6670cd2475a20dc65d083521063459124907f1acc932428d8ce60a323f8c0090fe120f635993569077002488d48398ce644623fac0370fe920de5ea896e906b17a49a14833802e104412a8f4c906347442958f530c4d006611f903a800f10d493587010142001c0088018905f0e9490b43a7886a0e9a415c1af026603dc257869b230900f6293803c905320a44e94825904a374c0d98cfe905326f41b689b4904b067c0ce8d108fab1f5428a881f8a22270a40acb3703b62c523f6c01702da175c214937e8fcb005c9c88f268f7719f436947979b26068468f47959e96454c2118f1320063cdc2048eb5089a14d4305924e8eff3f14234928521a91d26163925a8e77054c864432780120c9a35ac18d02391a6e3858783017200441e9463f87f600dc07181410de5189e0ce81d88be300c406986e88923054c20684f109d21a9435391d7062a124491b45c988620e741e044d3820a070c3dd43fda2a647ca1d3c0db13d10d560a98a0c867f0d240048fd7064e0dcc75c42c39aa205f4666428b87fa0eda0fdc03520e101b678990aa80d704e408e4067802e01ec79e82550d5500fe2fc85a124f500f609f84ad035e1f347b187da803b0e9c90a401b8472117c15d80bb0e121d149194019806e10d41fd877e802f07ec00b88a91efa226c00d865b0d160064449837d1e61006e19e8f7d14420da444d8067003619dc035869b112d006651083690586217c00c885104c2019c00d833f06a9006e161885f007e006c816888c803700f401f801b21ca223200dc847003a3df4033836d0d6a019c004888d113617e433888970d7a185c173801b0ff50076033803d007e178c872801c80d7005c76340679142019c51040699c0233141458de280cf019c0348a2500d601b47be8f150b71019e7be806900320de47bb806709a6289444d8851111a07cc44b884705ce38422aec17d02e2329a269cf31263e0cac0fd42c18bca0b02161c06907161b840344279835e35aa034c0171151019e2fd86270c8d00ee3149128802f3df444d86890076201c3d880170f2e289435a8621112e22342f285870c7e0b9c39d884680771e5c35a82c31e3220941be838110be11d443e850d110a140c966403982ee36a200dc7b1007a00fc98a855d0bc64ad200bc03b114217243ca8a25111a17c42fd806705ca1ad412e827b0c42006401c8017003600f43f38a2106ea09e442f83810db642843f284131efa178444d81fb0c4a0cf47f2889280cf172435a879504ba1884034806700d601b40048797144a28841ba888d102a217c1c086db0e921f947be828f113607ec43686890ce60cf47ff869d0fba134a3cac79514411fa62fd87b98cfa1b323cac03b0f2a22823cbc03b11411e561bc88468e770064033806b06f20c1498b46b5803221421cac381072917261b48a20887f18942e4439584c210fa1afc36d072900ee01d86b500320d7a35acf7d144207ec1b98369067a19e400c889b10a2211c34486210bea3f6c80387f9070a1ebc41292dd08ea21f234fc57927bd19ee2fd940a8b2f17dc7914595a18207ac11586a7066e0ccc1c990ee803301ac034806700da00622afc0431fa9156e138906b1e0e08ac94887e888c334fc65c81771b39114e2f386c0839f06946754185992234ec0b98d2e813f031404f9290807701a4033806b00da134a00ec5ed0bea213200cc0192682061200cc83300f600740c280191d960fa42a185bc803300ec00c883300f6230c28b88e280770064419807b1f8623a200cc185106601ec00c81cf072600ec77d43e58cf63f0201dc01d045600ea0e7c18500320e4c5028019030a20cc03d80c5072604b48b281ce80770fa47654019830a20cc03d8039007e3f0c00c803b07ca114c230938b0ab6237c28584651211156e01c803f2716143428b84651199118645f8517268222ba229c83300f6061400c803b07ca00747e18453117e145c4578e8f0ab60faa229c83300f6061400c803b07ca00747e1846123b60f9c2d9855f08a6165428b88d30af6235a2cac9210af62462229c45311be246428583d11212140472844538cf600e401f850d0a2e233446988d70846140430c84530c0e182c46d884928023b841438ce28abf243c28b88d088c34bdc0c243e59f8622c41f284610ab743047be85b888c30f9447d88f3120600741f588f70c3216cc2bd92f707ca23ec4818039007e231c288842311da14049b7845310ca181c305890110962b842308e5087cb240c01c803f2716231c288846511d900ee00c883300f600f401f803b1162180c872403b906601ec00c81850726007401d850d0a2e0f94860822b23b6165c94880c50b290f9601e803f07ca156c33f855f0ba2180c78688ae8ab700f401f85b70d3e156c30188ae87cb00fc2fc8e6b262a1a1c334869f1e9622ba01dc039007a00fc7e188bf0c064c542ad86690cfe249401d85b72716237c2858f4b121100ee1c981eb265a41a41e5879480330614419807b23d200641f293410075165616c8267060d00ee218801d1f86476c01d8903118e23dc2ca937b11f5165651289010be6) (ReplayFast.packedGroup 6 0x506a55fc0e1157d2dd655f80e501ba32da5b8c9b705ce26d25b4c193033235c25b1c1a51aed2a4e31d8a92969711a42048b4a96bb11dc23e8aec96ab161c8bd4b3d81c6010c09a92312451032e07380830196428a549ca93167927c625780fd13e12d2e3198b4388d6109e234842707d52cf60cc8d6e9533038454c4a8d951a2a62599c1931ad92aee09d8aba951b03945464b1f804e0faa57ec5f10e0a02ea57ac04d048e01ea573cdc51a1206546c0418d9b8a06346c04ae3827a04ec0998d7495c3319c3364adf81c6382a14fc049053d0e9e6d48cc5074e3812567cacf1cb60fe47264acf88060fd472a4acd9a12473c7044abf957e036c0718cc0957f32cc06f8dc2957b346c0ca8d8e9577050409a8d24953b08441934a9b8092039c03d4a99a12233e4683424d849a094c1934a9793a2161c4e548b98bce19c445c4a958c624d3a549c18d1b1d2a3e2398b04951b035c67d4a87809e101c03d4a8581fa06948bf448188f612045794a838276075a1ccc04119dd047e07b811e81970e640654a7f9b2a065469048a581721c1445249ef808e27ba53cca3305ce29ba480c0fd120118163028a658cfe3a12531c71909d212a43ed4a61881212dc0a684ee94b71c648d04a538b9e176c2274a4f88ba473c879884c8143037c37486f70e0a1c048fd8471014129365268a4f048208cc6fb4a4f949a37c411b8dfc949b08d4121823f1be528de6fc82331bfd28960de9148944305342534a1d84864d8a509c133117a46823b2c18503021d92507c17902f632220c2ccab030920ae0b98171193109e6231882a839f09e40d481ce84f309e467a4a0d9d2e3e9a504c1bf20f128161fa845b10550a1e9d8828693f3396467284351c8d27d69fa86ca93d3342422e8e0893cb117c22d8d18850f43143704285847608fc6f1400787f6001a034c069050a0a1a01cc03919890cce1999076894315fc250433387ba08a403d857504ae0cca3b9c0091d45155613385410c0a17821afc25f06bd12662fa849887ab0e7c3b98779219e0f52210c0fd080226b43ee8138859b090c019813d21850a4e0fb82cd009a103c2aa8eb9052610848f0499b81ee47524c0d0f9229125ee0ab84e892d736d42958da291ef4acc47b429f81d601ea0aec15d03aa0a7a125c04d049601ea00cc1410031252623e847112fd25164cc896b08e625ea49fcda91b6a249631d8dbc90db01cc43684fe863f031418f49218a5614a472b49038a26143c5d648cb93ea1454288850d13c9227e94b8eb91129226e00483490d552266130838106b122561a4832691231224171c4c907c909c63188271070e08ac835855b2596022c171486b84a2095c19348398bd211f49f345df9e1a0e4c2ef889b044a4a422b5c22b10d50f161d283c488df07747a8811a827304e426c8f6300d5026e535856b14f611bc04d87b714ce3c4c3ebc51714d915ae9d8809a88df29a42378e9f14f511be53486890136503c5358a6d099220e498283af1096299a04dc58714de026c5358fb708de299a04dca6f14f21f5c5348e9f14f6145428689b714da10a4737848f013629cc2b586588faf4c9c3eb86eb221d1fb6138906b070e232c3f6488b8a8219fc336487b82a6482243ac197024121be22f80bc90d718bc2bb83e1018a0e4c171827304de00bc093933c90bb1664422c67f0d55204e42583a90efd202e80889cc8f972cdc0ed89f28f43082c777472b848a4d22376ce8323f50f6e12a82471ee9027604e878b0e9a417c1ed4635806200d401b80331a8e322c2248d448b4337bc6f485631bc11536042816e83131bb40c4881306d20dbc1b8880b10ba211497f8f0b02d615320c4c8990dda00c40198875102619e42d0886b0be61f2c35e886f0ff21ff43cd872914c6062424393d88b4321d44098679112200c401b80330a023c4c43d84a50f421e6c39587f903123e3435e815b1116179c9a2893f0cfe225443784970c6a00fc2d083d1234a35723e5c5f312063b9435e46ed913e226437688450c121f2a376c87524aa19f401a886b0a063fd4367888b06d21bb440949198bfe3eac2d68f78921f464c193490d83c2078c03d49098b4246ea46cc60b0846140484288d8920700c401b93069203068c09b811b24023aba00bc01712891cf600b873c82c3005c0b047c5802e1f12225c017089516b600b85ac8a9b005c2a644a7802e129a47ec017229d172e00b85ca9177005c45d48fb802e504a47bc01727f10ef600b83bc91e7005c97d48ed802e4f42474c0171d25238e00b936c91bf005c9b948db802e4b0a46cc0172651235e00b930891a7005c92f48d1802e3cf2466c01722a109de00b8276918f005c8a648c3802e342a45fc017210d124e00b84928217005c08548b1802e3ec21a6c017069922be00b8f609153005c7a647cf802e1f3a450c0171cc9226e00b8ef68843005c2104897802e398a449c0171d61223600b8ea6805f005c017407b802e01ea442d295110a06e47eb835d03d23c541cd90610c5614c48b7867b06f522160dc81e903ca13948304287999a0a1c6f2487d83c23e8231ac495091e0fba116c6350c5a08b208dc137023521c633c8f6a847b00248ca403d880200f2009c23d002520fe023899a855b19d415645ef8bde4d8233bc677107d024600480908923457c2484385870a283a436c1491291)) (q (ReplayFast.packedGroup 6 0xe168c7933686ff28441c2837f1569287e0e6832d03910b561bc91c284b3020c0738a9b2316470c75082d504b11b06360867927811c360748fa6817b0af405e42ef943e3c9205ec0d7017a1c3417746ed99ca359c68f8d930dda1f6a62dc5db0baa11aa0b0c1610cd9000e0019178816f02dc3ed471b8fb61c643968a82816f1c6c38f8f4f0e164e5c17380b69883258c4a8851112ad2f0e7248c651c091d7e070823f0ebd2e565ca8734978342ac9c74b89a68a3eb427d4b5d9c162d2e22d8e08934339646b38d1f1ca6383c6c980d71409094e4d08252957b15142a185db0baa5062547cd971b4218ec6cd49e593ca2a3c6a081751a652a3e4f2817f178527966a78dc902e236b24a2cb5d151d1d969268aba885710ac92446358c6a368c0d28d7e8c6b064c63a43999bba33940b98dba84a7467c5c440cb8dba032c2ea83548197032c37086dd0baa00243b241df9806064c49f40cb991a18e40ef80cb13ca3f0c80890e1233a2d2c1f6843101de316c92583050c6a08bc12a8253128a437c2928399157a2b3c5e04af588223b024f2c0cb13ca18e462049e5819618e40ef89e50dba17340ef8c73019630c43dc850894ff06740cc8cf293cb13947e180ef060a094c57a40cb98b643840ef80cb191a279474f90a293cb404431c8ba914fd032e74f81df01961b742ea8c5b18e627946478a7f1919323e27a9102991b077c87090111d3e0fb40658c8b8cbe270a4f2ce9f03be032c62d81cf21c2249c74f81df0196316c80883ed21c2073c4f289c2991330146e249e593ca3082639c1df18e61b742eb90e109ee125c9dc854c98b7077c0768157188743840f2465f93ca197a57ac4e315ea0cda5fac37b054e0c9a5e0c9e525ca038c06c8cfe970703640728d0896d342ac0e44b559afe06bc67f420d9a1206cc70141df8c72083462081de949b2da45e041df9d3e43840ef820d175a310a0efcc5b157e0834808863916960fb45fa814d25161b841968b5506622e0c2738ba909da14946018c3f15ce29341f8813b03bd2fd6808820d0c722ea48088b4b18b643841068ae714fe2fd262dd0e1041a055c5f4cbad03c92f6e06e80df1c150b0e1618dca95cf2b9c60143a59b3220ac62d8d34841b3f5c36e85d5041a11541a488950db20e944224b75994605f46934765829a2f6a106cfc30c7208345ba8894841b1b742ec85cd202218e49dc876509c608349d8837a97b743e4883420d80120abc187820d041e16cc3554bbd89ea1b623b2d0df00121b742ea9011177a142482d90e10eca0d245ed8be9064d211682a90ad108931fe0e28fe298f306040bf8c9898ef11cc4a84c75833235ca42cc85902e605c46474c738dba175c27d4bd59b76359c0bb8ce4971f2e3c6988bd51b352e3e5c78bd502e632525c7cb8f1a792ef674b8e9f1f4e2ef251ec36b06de28f2638cced1b952b9e622817d187d29fe6018a7f15ce18ec55e4c6b82fa331255ecabd1bad319e6eb8cdd02fa35825decddd19ca39645de8d6698cb18ec7204c238c763482608c17102fe36ba2aec55d1a6d158e2b18e109167300c49f8c1102e2308a43cc8b310f1317e0bb81791999316e0be8cb098af36546c0863b1b1d158e6fa85631c11314e31d8e389533182c13482ae951b2a645464a8f951e2bca627c06300cd313633e86ce8f2f1e5c6dd4c4b859e3a72623c0ef00cd06460c88da31afe068c6e94c45998a339c31d8cdc832306446d881971ae506460c88ff898873f0c06644ef80ca0184277447788ee252472d4c3f987e352a620cbad1666438a61fcd690c76358261bc00906221aaa619ce591c1e18ec7304c3185424bd20e7c1cf032633dc0ca8d728f7b3f0c3de472586b638420afc72502bd30be31c85430a821bc43c34c2b81d6019a5edc34917b5306e31c904f0db2150c60d4c239a9618ec6b4418d831a36a2610cdd71ac205c46da4a0f941e377260dc787183321ac2d94c11927e300c0b88d60980b352c0b88da898073a946e24bfd841e22525fbd1c30c6611ac7ce842b015d2fd6498892f125a24ac7f8893497e3070c8e24be984162ec25edcc29112903ce12582d301e52e4686d83348abb2e442ae817319192f560b8817d19592f261ae837a978b24ec1738940978705e46cf4bc19afa06946d04bbd82fa11da5bec6330c1a2df21ccc04307312ec67e18ff2966701e45994bad80e601bc2764ba9882216dc599c07509d92a4e5b48a9316652e9e20683a5246d2e561fa84031c0d08b60fb822c9667066459942a385463732507ccaf1a6605cc64b4765829a47da0c2c765030a283c6528d28972315746954859995205f46964857937a0dbc4e942b390b2309442b8c2102e2308a14fc255053d02a64e6857b1395029e05380a9248d0a962e785dd05650a5e14b82a50bc12dfe5b08baf16c211cc5bf4b858b9e17741584ae38ba240da55dcae315763502571cccb030205fc64b4abba60232ea4d0c5870afe2e124a4c6391341251655d8ae288ef18e44a2894908ee25924d0d17513410fb620483ec971f05dc65b4a718c161142339c53d0a7e301a2f2c5e50ce6444c898409b813629c23b8c6130ee12e362e8934c8ebf05043af4b83808e01140208d0296eb0a6c1804b55806600dc0188c92957f2afc5ba4399808e0e62571cae31a4604dc69c4b4196aa460c5a04b7d87d6) (ReplayFast.packedGroup 6 0x27ca100c5cf0baa019c2a085470cce138426f85790d4e0b143c883270a8242bc8c98e6f10f208044e2402192de150438d802080cf176c4618e6c80432f4c5ff83b51701007e00f888900ce0bba00fc5bd0bb6151c2a286e30cae3c9c2e2801f004205bc1ae8f568b8b137c270870d0cae16f43f282fd1e2a071c2a285470bb61b8c2e246578cae019e28485bd0e1a137c8b684e10bb6173c33387d122b2019a3c8c3850c951c3602e8b350b7a15142a385db0dc6017438d46e38e1a1b8a38dc1e9208e3172386c65711751be6024804f08d108064e089c30402272a376c2f705f201ea17ec37b05f70bec17e807a8dc7123c9d345c58a2a17149d4881e8b8b3e043ea45a18be60e52297cb5f076a2eba269c5990c0911de1a7855088ab2abc1c08a74888b41bc7c68a34815700948c3405d8c7201742de85430eb602ac57a896f075e18e46b1816517b102ae02e85bd09be1384055875b088902ae4b783af0bb6173c3339159189e02aa222cc7b12de0ebc2a085430cce18e426f84e1070a3cd462d816516fd0f5e5ba8d7e870b012461541ad9a3e394c72c845d0dd9069e6298cfc8347179c92b845280bb01743c3805d0c7233a48b087a3082201ec0d1916900b9068e8f5886a834304b40f440d79aae334c0bb8db0807300e46a540b7816e035c0d181a719e5035e67b81ad1ae502de6888d89034236c202ec05d016e10448cc80d686a32cdc0ed8b6e81c344b407042cd810220c212ccc6b1a95035e2478c1a816f0174351933680bb017405b82ef23c6035c0c580e1188a0b3402584b5029a464c530939509e230fc03c85091fa209640da81bb10da23ec49f85d702ee15cc23b4259987e31140188c03157e2b9c09d825913090b360c591e31f4e311462b84a918062afc50591eb187e266c38c872d0dc5035e177805d01ae1424363940684b314ac70582591cb5035e05b805d23c6035c070d0ab06a10176070812d01c2464c61f82cd18ea300c09d8033016e05349ca8a61086212a427883f1102a300c29590f71c16396c7208e4d151a090402e42cd870a062c07080b714c2464c25491e31f4e10c4166438581c202dc530814d272a11542b986dd232610c48f181ed0c7212a46018ae7059a261428a852b0dca396a166cb951805077e0bb893e81c3315c0ef8385016e03848658c0281c304d48f1818b05de112402184a9178644b401b91eb1ee630fc3ed871f0e32324c0708c95059a08e46f7438585de112421880b7095231d460181990f96300c0cc8135008614ac87b8e0b1cb63904546824107fe00dc02e8f1b1c9a1c7c20487db233230fa166cc8d0dd1077e05b80d7031610c48f18fa7188a315c2548c03157e282c09a91eb187e2b9c64886e281af311462b84a923c607b46018abf0332282c8f58c3f15ce1c6a05bc2ef016e142424785c4816f077c86580b7096e077c386865f159e11a42188c37187e311406b8e1105da342425b8e0917b6197c8fd8709059a50246ff40d797b6088c1c280d705db062c0f440d7806647ec85287090e0e05dc7a7893f272e06d4176852f13c502de0ef8c5705de1c3461b8c3f09c2137c25480b700be3e9a05bc133008600cc05b8e0b1c22342422f8b83080606bc3ed871f0e163c6c8fd822f2382311205bc133008610c4019838501ae06bc05b87db188a1c7c64a8c971cb50e166118d1a816f06bc05b41df83be300a02ec0470de601743ab875907090f5666c817d1ab10e161cf90cf07ad09266af817d19b5077e1c284b705de30dc254824903be502479c85090862062c1ea90f709a620921eacacf187e311455f8ae7194e0f5470587911c110f560198695048218ec7268e17008e1be2124c385096e0bbc61b84e109be12a4124850928123ce21a8c0ad011239b212ccacf194909265678c3f027600cc2188b95089211145e182491c162d747088e0901c614ac1ea9094849310c407082491cb63954295845b06a109262188acf048218ec72680470a960e7c37486f308ae197c3b4875704b22a6c1eb93fb049e09242d04b95959e30fc09d8033188a2afc5738ca7194a382c5ae852b1729329e72d8e550f2314ac3c84ca5848218ec72680471e390e166018c57033230dc61f803318ae04d402184a90fb61c7c38c83851927382c70880e308061ba40fd82431bc60c3c6ff4c8f8a56382a1c2cc5709520bbc61b8c3f0fb61c64396871f006604d464780e11926315c0218c951cb6325c8cb85090cfa0e1264bc4491c9248c411f82391c3a0c3c6f74c95848218ec4f78f1b1c9a0ffc5e184492415324e09a8c4515ce3af2647cc03186e323a648c72d0e5e1c647a791df0239323e4598c3f191e038456f4c8f98ae12a40ef871a991b48c41ff8e5a9417300c25481df127e05cc62b813501fa282c08e46b581fa1ad25aad12d0a1129fe53f8b5498eb03b40f64c73a16a1c445b1c719023d2a3e547863b16c5189e06a8626800f037c003483181c620c23e2c1bf0f89240e28a890293d7036c4f548758c5245ca437c0d910dd1e5609a88748e7b14043ca46b5826a1ad22f8c0410be1047e099811e8cb7137489e422d848a08b22fbc0490e79106e32d841a8ab317dc2ac48d78a02235a632c62b13150c762f4831c91b70e1c46d46638c22198a476cfab11d9063e68f8ddd031e36ea629c199033a33c2508cc531c65))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8d41e780e5099e46ca332c6b30cf21994124473d96222d3459093b50d3f1fec3e487df0bdf15e444d423d847a231a2c8d06106aa3f5a269d26709fd08f611e810f0eaa1fbc28b836f0d222c242978b0c847b1d54087823d0fdd10ee8a98b5a847b145c348843b07262c0412487fb161221cc3e48f9700120d2494b848123ce08f4109832706f63bac1078b0688770dbc2f3839514d1043e00c810f165e2cb45948aa70bce0dbc1ca8b1304921fec3d88a6d087607ac39e8af0887729b458190c108e61a7a113c3af044d043e00c843b021e2d62114c5010e7a08a48a942278af21812087c10f1569068e9aa8324821f0f7c11388ab114e2d4c5888b570c2a19c418987f90f361ebc59092dd0f324ac412185790b22043c86091b3034629ea114ce53095e118c6c981c11a3d089e5a985e716222c8433c82490ff61e2c1138aff1dc611cc41a8a3f0bde0ebc2698b44844f22b447191530e7a056c1138a7b1ee20df41149296887710ec463c517161d089e31882270aed10ee21d87558a2e2a8a21dc43b0702145c53487550ee510ee21d87ef8a2e2c2a21dc69108751d5624a91da88770dbc2f386131db6401c40186550ece1bac3f742eb86de179c76d839510061bac52e40998bce10542398f0f1dc610ec04c8754834711e417581a291870e045054883a2222c8a42cc0d91ce2423a415c37509d51fa61c487648fa70df43b2c16922aa23323a1ce27095a3612362d1f30749006640a801920c1194e348828185021fca297c67106261fec3fc87c90f5e14ba321c3811f7a2262297c57f0fa612ac34c44f38b321aa21f1c9db09f10f5633f90208033006427343078ce214fc36142ef87c61b0a168c2ef0c950a8e4158f84852f35446e581711b5d0a567d48dc484930dbc2f386c4841329e459a40a7928a2cd200cc01901963c5459a401992ae437c74b86530492006450680a7052a082433e87e90902278c314842905463c3417f42959e4e0d5442c42098a12276c2fe84230cd60d5410486290c56190c4c188d1081a113c8c58a1e8413108c75588c704120dec80e818484130a5414b8184814f092446180a7142219ea053d1eb11863a5c32982490032283416892a50b960c1c55d87652156232c1049055014d0c1e2e58169058e0c3c44a42d191862ef2163c37b040e0c9a124c957003228341688e9721be0c141838e87029a464c51084e910b23a3c208840d0c0a0b1c33e855d20c60a845c78d9904920f5422d852f173d0b1e74389db0a1219ac4c184f30c160cb416381cc85a3006450688c31d2e437c18382d10cfa182493c940a85a33a5c86f8307060a47ac4f993dd1d5a43d41f682d10cbe2c1200cca0d140e00643a1855d0bf6131452d474392ae008427481531d2e1d0c42ccf2714651d0e52985088033194c3a1867d090200644ab455d8a0a4aa2240c66b13b100663a18a071f6e2cd41aa8887110628340c588b308221a9c274814d039247cc2ae8b8f0902366400c88589467283c46584fa8e87255c506865316462cec59c8b35162a1a442f386790d761fcc7348edb0e860df44664a0792ae230c5038a330cf613d4881864c94b72c8c5798b1513c6122431491f90c8e2cc42bc83e49467281c50686531d2e47ac5198a539f02278a519c1690a1242ac2e58abb06f617fc1349376940f281c4ab4a118cfa49e2503ca0723d63a5c5068fb721564e3c46184f5166a440c5734a0b9e3239e444c4a0792ae28340b48743a1be3a5c5918b3b16722cd458a8aa90d22145c30985e70cf21ffc1b78b05200e29bc1be8e8f14421d0a4f9c5091781278e59191111675233e12c8dc48e9f1d3c71448c3838e233c461493f927e300c0b98c4493b3230c20e49ab80822bf24c2c5d10bae19124c1c6690d5524861218a129203284470141df987e077c62248fb9c6e364c70d8e0f120236ea465c5d10bae108c8e944d1973a13445d548bb846a08fc6fa4471928a2c2c2388af890f325bc1d78a5283e72d0459f81f3169d13365d184cd173916962d2892110f116964908dda8b4716942d1807a914b3d5c1a6486d912642da213c42710da49d2213c62908d649d42cd84269143166c43b488988ce4a0c23448798a4e375a088c13f02211c6e38d8b2f0a162c42436c40b08d120c64658beb140e14645d94761805a1d8240fc4d1099a260a3a7cddd02fe359a2a9c55304161d3a3f2c6370aa91eee11583388f23003c396468781aa22922c7ca5b0e5908963408791044a1f9440f88ef162a163c34342258d021e44477881f102a1eec3f4860716462aa459d8b3516622c54579869110623b6c1be8381252e163c53782250b9520c640387bf26d63b1240fc49b0cfa20523f2c16911411f4651a83b51455163e2c787cb869230a482947918d021e443408aa91672255c1b78e288f2322840b487908413082401f479196762c8c28d89c886db0db451e8a2306e22aca1b6c94b12760db44b0471b8a221434581470d84d200ba371c2411e35195e10381628b8b2ce4519837112ad13860ff803e89bf17442eb864a861b251c6b14089a38602bc044846a85df1894010830c840317542e789ab0c890086208864c803f16f433585c30b7a176c79285bd003e019c0f4918f12de17542a085cf0a8e199c27084df00ba141401086450d4e0b141008791064e42bc8c9887913b2) (ReplayFast.packedGroup 6 0x58e0b18a6d0ffe2c4a0b1c163039b1be431485012542238c13492be82c70dbc0b18691031600ec1e581cd05b6419c3fc879b0f4a1ebc53b8a6b0992289c95892dd09120bae49084b085b7299c0e6c36f072a1ffc2f98aee82c71be4314887d12320dec0448c6d199a431c1618d5103c605dc2d68daf1ef206dc337409f8ce21a6204cc2e5063d00fe00a8019007e027c0d1809915d22b745758ad50bce1a3426486bb0ff21e6c3d792b104624b74898810d075e0cf4572902d0b19026601f8aaf007e006400a809f02c62ab45538ab101322a920b1c62f269e150c13281a3039a0da41b68aa715622a9446c84c902c62a84982820f15550996344869115b50736317934f0c26179c803837d0ee6125c24a81cd03c60784199802f0186203a0e6c1cd09ea14e20d1c6790ce22b4a04fc28310c20b6a01fc01505d6099401f809f18262fe45f18b4f276a1fe43cd87af25624b743cc810d067a2304193832526a6302a04fcb570d261fe43d7879b03462cba01fc09f169e1a2401f92f716521a241b7818b16362d1c57c848909924ed42f98a271d1e1b043fc858507961e943d784b114264b7204fc36f0316179c1ca82ef0ce21a24189939f0ff61fe41be87c90f361e943d7830b25ee027c57b8b271632289c24484c925ba4ac42c983071d1d0c2e3448a6d0a5e29ca177c36f0bce0e5453b8b2b06de4bdc22987f31cd21fec3e487f907261a4476d8429163a2d2457d831b2646099c1a9837b257a28ea04fc6110afe4d1c2b282130796027a132c019002a0bac1328b2f16a61a4c5ab87f90f361ebc0d1cb210f324b74958857927c60cf408681a284cb0994317934f0a860c2c53a87ff09320bbc46c8a4686170dbc0c585e7072a29b41b785e7072a29743fc87af0f4a1e6c3488a6b14ee1224264879925ba4ac42bc85930ae60c1e50993c485df0dbc1ca87ff0a9d07360e581252136125431792cf2136073424b80c3017e0ccc01742eb802a006414182eb038e0f3a175d34105d629d43ff8b1a85d70dbc2f3839510a60b6e0048481079d0a0e317934f0a860a0c36c80bf0cd216741a686ab0d5a167c457403f94ea115401f42838c5e203a132ca950ad500fe3ff82eb1635005600a86df002a006401f85bb16b108f61da830b0f3e08c2114d01309a5089e315836925a20db201fc03f154e1d5455a403f807e089c597823d04520dbc57885f3162619e435e87fb0f7e2c4c5818b2b0c3e0994593853f1fbe427c59284431461099686093790af22034592422986de3e0c57885f3162619e435e87fb0c562c0c593861f282214fc592909f101a3414518403f844e08f401f822906de2c8433c8aff0be61af43fc879b0f5e2d5c118879913c20ebc2bc9041168908a6315836f1f060e4c11485f304ca19e435e87fb05de098ca0887c90ce6301c30d8283213e084c16d8a3485df50441318bba84cb18ac5d28bdf282214fc30d8bd71f1a1fec3e4909f0fbe3414524422986de2dac5c9941117161a7c7c6403f844e08f401f8228847b18ac2fe8f4b08461404950866b25361144137901d00be238a114c51715da0dbc83387f90f5e1e6c5808b0d13c208a4583403f807e08f428b836f160218aca088b0704c717bc406423d8a2e2bb2113c22704c629b4597836f070208f48a9815b11321dbc40482650ffe2f3a132c6891e31098e1138a6d007e089c597823d86de16843ff8b6c844f089c11e42298bf21e72113c265044e08a4183826315fe140480d853303c24bc2131c26305dd0c1e1148625060e11947a58f17224620ba183caff16ae19c4361853d22462d12177cbe5060e2f7a132c249044e099401fc5fd08ca3d2c211850122a6406c24a84510a66493c82a803f053a507a132c22915fe2c84131c6790d8614fc5a642498b36226a11eca690a2e29ea114c62304c20dbc348838119be1b6c32a87f30d7d089e588826106de1a4431083810ffe0e5478c86db0be6200c3f9876706ae056c21d418986de0bba087c67f0d51005687080148133132432c40158452005459740538a7e1acc2f386710afe1a2c18988b90ff61fe43e487b10f5e4d1c2b2863d14be1a6411983cd08f211640a286f50f661d1c1308263042900561148b2d0452043c00c8227002a2b645628aad15b61dc42f386710afe092495640159652062c3b88b27047a1a3c29f836f0bce0e5422987fb0fe61e2c3e487b11cd22ed477982490afe160c2c08189179e106c3328487091612347a58b791dc63c3c41e809904ca098c02980150ea509263fd87b10f921a3c2b2845b27bd08f62f3836f175623244628b9d0afe092445c85210cb221443fd874109aa08cc3d8928927bd089e5538b2716520dbc34785e70c3214fc34a818916062c4c33c93b5200e1fec43f878b0f62106c33284871e962bc423989f7213e20d49ef8b25044e28c2114c23d04522d621e7c3490db2226c830849506aa0c9444a886b06f6211481686f084530064087823d16a62ad439e84cf06de0f3c34987fb0f161f249e78a810fbe30342bc88e514ae3b8c1148b988d270dbc9da83130ce22f92267c36f079e179c60b86710d7a1fec3fc878b0f361ebc5ef868d09921e6411891310af20ebc6038a5120863b8c5c943cf8bce1dc45df88e111ba2f1c34986710afe22e435e87fb0ff21f243d887af268e159431e8a5f0d32)) (q (ReplayFast.packedGroup 6 0xc0a044c019002a022401f401d9ef2095437c801c8113026c2818e750cd24eac5a985031cea19a49d58089169e4d140ad81cd0d12230c9a08a748113140c73a8669275610a492a940b02061734304808926824e3c22a92431c6d00767bc8f950e4e21f42d688f7003a21d204dc09b017d082e8f58da88137140c85f82130136140c73a8ff5237a4d0431c830105d6383c0b3c2e714d9026e2819345217e084c8cb816702b639d410593410c72140c85f8301092e4a9404d8789147e4b8c57f409ba17e1a4404d83811e32230c403836906d61efc4778a3b0fa2445451a42138a0642fc952860710964c2c7b38567077e0b5475b409b8136214c10e409b813629da105c503217e4d1492a8c4d232e0da49a086390602082c3c48e0e820719ac08183550a6d082e348934502b6230c5338867143507e65d69120817f2c4c9f9905b0a064d140ad9197268218e418080bf03f21e245b993ad149107e634888c314d502fe1b58a2e807f438401f8015003202fc10581f915d1082e05f803f002a006410581f915b1082e28b8ac903f3140c15c40bf807e2ad400a8fb70032005401f80bf03f2145c55341f995862b144318ab7159612242648503254a3efc2e58221158d02fe05f8ad524aa2b0428192a50eda3fd4a0583c702ce2b9430480af076a11fc51440bf817e495428b8ad11572140c9528ff5078e3f6456b40bfa4aa2adc5618503254a3fd41e38fd9158d00fe87080150032002401f8503217e084c9d580bf05c6248c1c985cb1fea1b2c13792af0b9a4b1205fc0090a064eac113821305de00fc28190bf047a184c31c800905822cac44082651462172c1c981ff03f2082c962836b0bd62c942e680bf051a1b4c17288d6858300fc2818517047b0b6c5818b0d05822c1c34884c903fe161c2f242138a0642fc952803f24aa3fd4a05867b0eda0f1c2f19197047a084c52a8c0b17c615a45cb4213a54a0f1c18583130c2a1adc51f825f04250c4e5b58a450ad22eea185c8eb061508f695283c70cf642fc11e831317da2ddc5e6856914950c4e95283c70cf642fc28b8bb714862d945d0847e847b502c2f190bf0c2608f458980bf16050bae51a8fd9148102fe35b8af114622c94239825f017d08f695283c705d6145c11e430b8b960e4c99f423d847a2bb42b48b0685df2c4c175c51716010b8e597850316224a945908b571fe2476c5a642659102099216dc8730582082c2e542c190e6099695785ca847b416c516403f9f6e140c01f823d04ca2a7c15cc5fb00121b2a132c23d0a064a947fa83c704ca29ac5338e470a2e0ed4548426594fa2a247ec8a8a847b00fc13282610a061adc15c8ff516422c443118b5715fe2cbc11e8b448573140c33d8b5284cb09941b486d084cb09941c085030eda056c15c868914150ae63b6815b11321dac7fa8b4f0bf63c4420982b90a2e2de436b8bee85732d9c9ed8bb884cb140c33d82279616145c594403f9f6e00fc4248a7b0a06098495286b715fe22b42f485cb042608860128029043b1804974421395fe2c445908b4508e602fe29e8416807f212401f8f6724aa454c1b4821d02b60e043218a0b0d222caa01fc503044202fc01f821c817f140c00480be807f42fc109815b09f6104c01f85eb0bd228aa110c503189a1db485f836902b6084c10ec7d714d1084e44c876b0e9a084c28b8a31276e2bc2109caed276e28b20e6c36906d6126c51c40bf86d20dac477849b145628b451d8a1b058228d201fc2610702428200ac03f1566005494980be82e7372c66681731b5d035e6728e290306359a05fc015268202fc00c8015007e073410e81e11eb6035c37788ed037e0dec51e8e1e81af088429985011eb6089c84d86690cd61254880821301ae09941fe8283a42a11a2109c5330a020884113909b090e19a473f880f0cde11a4307915b0796084c5fd8c1f173630745f3878d05c6303a109cf9b1db220143d781f30425099628080d71c720ff4337846922b607ca113c1b9036a06dc25184691cfa38cc6698e351b1238bc256843516f508860f081e308521be4317880f08ce06fc0dd83e107ba0cd4486825710d9087600c8015007e02fc0e6853a84273ba45f98c150f322f720e6c1cd043a1be40e682212036084a110cb33085218a4377803b0c1a030ca0b802d236e225c0e292c88427073455e8213213612541aa94170d8a11a2109cb33175a0c145d490ab23d6084a0e6c4290df218bc7fe880f08ce04940ac80c307c244dc0d140bf802a00640e680be843b14c49a292a5036e505c23441cd8df241840f184290a62138c4579243114a073205fc01500320a0c05f853b157a0f3a109cae716a107369a285cb043a10e20d1c8e9112d058e110859f0ae900fe00a929302c62ad400a803f02c64d045978019017e0dbc22b818b007607341e58b570d1a19c457f8b210be6122426486bd0ff21e6c3d292b10962148c84491a082c7005400c803f0df2058c16d80c527423c3415c8f8704ca068c1e583930ad6089c20c8aad0d7e084c30c84fc85b702fc0d18265031600ec0e683cb15423ee43fc879b0f4a1ebc5528aa709122ac496e84c9144e0bac958416382c600fa15cc0c50cde1be443e84271f2a1bb20b1c01500324d040b140bf8dde02fc01d86f910fa16b448c864d26060bfc9c9898300f20f6c85b82b90ec1) (ReplayFast.packedGroup 6 0x3ba085c10b0651058606e816d0b9e175432481650a82150c3c38161169e320c6368c0906de15420b6c12901ba005c0b6832481bb04a400b81ed049a05944b780370baa19ac2e786670dba05843238385038e2b8461e8c83185a31a41ff82f5128e03740bb813d0a2a14442868c5105be318c02286f71e361c2438f91fb0fb630d42fb8c4883db005c33393a301da0b1424081ec849b05942ea85410b9e150c32585ae8253080400b824d04a617542e786450251094e0b2896f075e17542ed866b0a8621a442a916b10f2102c59b81db17a20d4425d84670e6e2f2c1e88b9e849b08042a085472102093419441f38baa173c32281f28027004c379424d840219ac333940d0839080600b85d50b9e192c0f9c165061a31ec2958c5c82fb03c4410416d82ca15042a190db00e647620b0c1650baa173c323916281df435c48583b2802f05944b785d50a82173c2a1801701de21e40b088690c8a320c63d8c2d106e10d412940ef802e111407781610a82151c840832881df005c2ea81650a82173c2a1816d01de192c0f9416d82ca17542e78161054221a4322841a82c317542e7864b02530594189410b84ea0c9200bc5cf0cce005c8c785070a7641ec366817d02160c4442d410b8cce463c83d817d02524b4c292896f075e19ac2a18545021606d40b081b7102e12f400a8c5b12ce0fbc4bc87368253059403b82010b61042e8c7852502160acc0a4907b0bba05f496987c503760d9c45881290029042e333918f20f619ac085918f20f605f448e824d20fe0cea00bc66b0a86151429d844b054a05240b680170bee25a40da8c5b0976210c1f44017802e05242ed85dd012a0dae07481bb03c90a9629d816d252a112c0b6836b0bba0d9421d82a506d710e41b5416d889614ec2ed866b0cce13fc240816d08b2118421d417d8baa05942a085cf0a86192c16285af02f911865c280f11d520c9222cc37b08b203c43ad8ea9064d11662ee85cf08aa0b12225c53b22d2140425142a5970a0a9418a87e084a7094c5c3444390ae249a21dc36d18d910e618887e086d70c44162c1650baa15042e785430c9616bc3c39177169d05961a48f49058a199c1a486ab20c2104439f8165064a0c8c0a9881c858b05948308349064617542a085cf0a86199c32584390d5505f613a836a82cb41842228164803f137400f41658cce0594355857902fa15042a3843b058a25648c787f112c110ee0b283268857007c86f4385861e0dae2ee85cf055e25bc1d78541085505968b490610d4e0c3c0be896f075e17542ed85410b9e150c2a385450c8a059400f836b282e0e144ce899f109e1e1c96d891d281a3a542278b6118f50e164b78f7b18c1059683086a70baa173c322830f02b205f44b783af0a82150c2a2866709ba138c36e9417157a071c21d8787070a197c0b2897c8877263c28b897e86d71a9c187817d12de0ebc2a08165132d0ace4b78541180109d64b783af0b9e151c127927c82fb173c830817d04ea452c2ea86670c960d2435587a31f4d06560ca81dc81df054c07782a1128509d644d906102fa1a9c20882b302a613a4830817d0cd6173c1b5801f0876276c13a42b3a0c21a9c2ea85410b9e150c159443984a21bc2159c86b064e1bc4482864a803b408c00e427593ba31620c1c48103d105f6335866702fa110c21c417d9902140c13a84390a62175436e81c709ba2af42e782b303061494044882d02da112c32285a702fa1e1a225c4e309ca1a9c22582fd0e7d112e2ea85410b9e150c3258c1882db176c2a3854502da234a21cc53b0cce1ab43548439097e196c7d9844a8873199c35686a90a4a02240aa85d50b9e10e47544455861e0aba222c6670cd6110e8f5841c80271ce43ab801284eb19ac7a5827509ba45a42ea86dd038e2af429290ab0c82465c038916f185e02242d342758cd645a413a84bd0a4a199c29d80ed0d5a0224754443b8cce47ac8c686ac88734b4c32587a2885705943f38a3488370934a01441980ca018c1d9417d98ba30f40b8817d18a25034616421d99c208746b244178052045a1bbc377064d084e10984d086a722ec51b43138a82150c0f9c5af03e6320a0c1cc27184a31540c18c38852f0a5c1a983131a850f86325864d0c4a16d21edc543085241ca1abc05d0195079e07881e682e70d5c0b943cfa3e62da21e6c23713dd0f2e061842a872b149c70b436b8cfa1ee400f86ac86af0d5c9e58da286af05d40c08cb086a730440bc8da286670b0c63c8cbd0306350a18fcdcb063714ac712431382ea34d2185c1370abd0c0e7058e091a1238145278da885df174c7bf42eb8c5219bc32542e789ea12f2172c2e5030205d464d42e5993a05ec6b542e38ade21da170c45f05c1019e736806711950b6e295852708c10b562ed88ca8583130402788be8573117c847400380861cb4398871900061bda146c69726e1099620084831e86088211ec23d1b8d09562cc8a64847b35340be8cc8814f11c40534227880215b2110c40109b108760bb8db88427131c26641f99e0200520e6d0ab175a14ea081c02d07d5026e809888a81131fa400a401d888a2c5a00ac03f2682006400a803f0112416c9f981030bf64f347bc801d0135040e2819345232e0c045118a59155e2a841738661198502fe06f92e4803b00749e64089807e4a4c044409b83f2))) (q (q (ReplayFast.packedGroup 6 0x55444680e905b107360dc92fe831309b438640cd81b2117434d409f8ce2451a047c09f003a14ec78a80cb169e19c4370837d0dba175c8088fc31d3e14042a88bad011e033453f893313be06244dc40cd829a441c8e2849709fd027e066853b003a2ccc5d68501098a0924182824d13aa0a0c129834f0aa209c48f581cd124e274416488cf18ce1fe431d87af013d09c647e837d0501094e14189cf1eda0a02126cbad01de026a124c0cd0a7600745d685010d720934129834f20d609c41c38551039a0c3412483ed1f96322a124cb33039e0e1420485b725920b2c124425389a206541c2889d0565093635c801d019a0934280853b098a146c13a834f20d609c41c3855123d647140e683d7132219644c6424d8a0214ec126827520d609c41c391eb238a07341eb825284eb2eb42688275238a29fc7e5838505672044a0b8159265509d631a80efa5ae125c1d940cd8a7600745d682b30a020d5407782d105be033447981cd1fda0ccc37782c4819b0d545d686b905ea033413a85ff1386197c1f691f50c4a10b41f4427596662eb405882ff0c9a15e49078275066a0d741d242f596662eb431486ef007611bc06383ef102200942fc834715390b7e00e82b305a203bc5d6809a85a301841d942b38c72007435c85250a020d5407784d126320acc16884431c4a372c6a88d851c42038c8d083fb0e3e1e143c1848523de115c8fa8e2285a300740778bad0136007428080ef09a20acc1aa86b90c56319417a8b33175a0c941948159241e204426a864d007608440128f2885672ccc5d686b906f617fc632930f07360b4419a847f02b21bbc408809b1915093650a824d26a20b7a0c6c80f08d218bca0b40ef829a419409784ed0052008c2088985112d023e06680c7004e023c5be409b89a618d200ec09b11be007429d84dd01360d04870850112ba03bc4b1894112aa0f6c0be865281df4d0426c409b8136007429d84e509ba14041aa80ef067e1a9c352834b032e12f427a88fd08ee0acc0c6433f86aa002444d833f112a12f442e855281df14ec04d834909ca0d5426e86b901dd06260c489ec81df002444d80ef099e12f4435839b058e112e8088bb0813714ec27284e309ba0d5404d838700c241ac0cb90650d4a0cd204dc3490d72002444d80ef099e12f45fa809a8833106457342fd9ba606646c44249927e47ac573401d8492007446f853b09c6112c27286b905fa133a225c53b09ba00741a08f1509ca193426f85ad10ea1362077c009097a443204dc0ef066d007629d84e509c6137428084ef003a112c04d8e6a8897112c19fc00906920cfc25e8336803b139427182fb1e2a13742689319282e39ac01d86b906da0072277c44b1e2a1934a0f86a30d4e12f4277833507360cfc19b44ef8c9a1a9ca0f8f1509de13ee1c3833489df319426f86b909a20db4a0b8913003b05b400e44d992aa08061008962803b249c00e89c089ab17e42d1864489a73fb453f44d1a62600b2259c16d032b06544ea416d82da12ca1edc3db12a50a0614082c889672cbc28c8b1087af0f5c0d88ed6802f005c25944cf802e1642266c0170cad130e00b931a897f005c84544bd802e47da25dc01713010a4e00b82928963005c3a4449b802e487a246c0170e75122e00b85bc86ab005c1aa4487802e4972240c017266d11fe00b925a88f3005c93c4473802e3bc2238c017253511be00b8f0488cb005c8e54461802e48ea22cc01723ad015600b80548897005c8634445802e43da21dc017220110e600b90fa883b005c826441b802e441220cc01722050fbe00b87ea87d3005c75942c1802e1782095c12b05810f6e1ed9108861b0c3449a43db8bce17cc4b843cba61e0f1a1d9c0170db100b6013802d085a225a1c2c4290f850e0e80c906686cf145c4e3435f936a0dc44e9401d938a270c00e89cb136a10541a8c7fb0f16165a189c65909561a2c18943418a4a0222189c6111bb10c3613a857f1261094e372825285eb0dec1b68c7085bf09343738a16839f10a49af418d924e29340e78c3b031a2a4c54742c9a55a19e44e242c5925624bc28b8938856722cc14b8c310749059e0b38a30854b005c94342a19dbe4cc2141c6890d2227f20b2c429213611ac33784950bb2059213ac935125e24a44968a27126d094e4d889b3132a25dc5138988849b2bfc50b89c51432289c4ff42018a2e25420f9c4290796225a0f6c9270706252a0f3c6910cf24e7a0e3c66f02c9065e00b866c832b271c0c1c517138505f61c0894a82db146c28e8b0282cb0f6c1414163826a0652032c13500c9058609b8340825319a45d3410b8c62058a079c0370a95028602080a081df0b2407940dd8a0e204a032c19708dd018624b88da809b17d41af40179902005c030806500be27ec026801680cb005c03280ee809b12fc0b28419009e0134025854301b903be0b28419009e0134025866b0a82150c2e184ef12da23fc47888f511f215f463e888e81bb25b44d34065802e19ac2e1806100ca0594276853a802f03bc06e80172322042c00b81f28217042c07780dd002e05942ea85db0cce21542058467025245ac24081e6825319ac25d85d50dba220c0e3410b81ba005c0b2866b09ce46642049193098503be10080170cce060a06ec12901ba005c0be40dd81ba0584077918f021503be00b812902ca) (ReplayFast.packedGroup 6 0x18c03c8011026a050c6c08e0d069a29820bcc2211c2101a66ff817700d233146e2825903020c4470040699bfe05dc6e28cc501b6093c6f1803500e201e403a88931bea011412b8e11045e062c0eb8e0d00d20ffc1fc8e051c120e840088257049e01d403c84f10d4a48da034c18b045e37fc038807900ea224c6fa8045049e378c01a81771b8a331406d80691e3a371409a832d1b0101a60bb8dc5198a093c6f1803500e201e403a88931bea07c412b8e11045e062c70181791a1201a46c081c1052a0884106813b009508862018e0a841b036c6fa8045191e48aa0ebc143080a14a491540698316095c1278de302ee371466280db1c2204d40348e0d235e1c7c256812080d304d466280db04ae3844038807900ea224c6fa824f045e00440348d4b04b20bd40eb40699bc600d40228011092238141ff86f30e72080c188806882f3036c6fa807d057e1c243a290fe82ef004448540c98d5a0a247c740398022052408981ef019a352c0da8da901f203b401c80c91c1505c60a4891e822700440f440cd81fe43b2064c18b037634245c1808108be02e632780b88097464c6a540119c1e00446c085250192383429891931b8a382c6a5819d01c604ec0258171191205dc6848113096e38241fa80cd0b7d05de0e082d082e3012c0648e0d0a6237140088d812326352c09d8e0b01c6067429281d90e5a1ccc3b4878502e2136c25b8e0908b6481491a91e50b923812025c0c91c1a14c46e280111b02464c6a5813b1c16038c0ce85250952044c68491f11912012a0b8c0111b02032470685311c16464c6a581131a1247c464485251b8a038c0ce813b009707643978f4f1c1614c46e280111b02012c01683fd0a024c641d341139b8a04ec0088d81029a14940898da920ca438404480111b022fc4701814d20ca37140ce85250c4e1cb4382896310de05a40be4113827605c416640c980223604262853b041a12a42558e09232600446c089691b52382c2008149098a14946a58033027e03e40648cc501da11941118d091706117c0d4908f10b21c2421887150dee02c41178179150e501408940c9806600446c089691b52382c0a48bdb02ee03240c581e30376088c684845f211e47fc3848e050dee08bc54340c9802236044b48da92292008c08380c91a12117c0d4909b12550326074909b019108360088d81098a14ec7058149050a4a544b481b5079633145ed87511a9604fc0198401098a00446c085250446342422f822123f60834196833106a6490411392e51f6a50142189382850b0a140088d81098a14ec15c91931b52331470580111b0205246a5813f067e0dac684433f88be06a48fd870905b31c548dc42b99b520a140088d81098a14ec70584651a122e0c22f8081035202e4384871505b2352c09f91b8850b00446c084c50a76382c2008525067e03b423282231a122e0c22f83cb1b5202040d48859017210c4384920d0162008c87681799a960ae4019813f1bfe05e470082a7050a1bda1e5c4a31e2625a219fc0111b02131429d82d90072122c4b442219a9604fc22f8401098a1c2438787ab0dee1ddc11084d724e21214a0284310b26447c2078e1085b30b64008ce0b067e004429d433f86aa0cfa1dbc4a71c110cfe0088dc501c604d40ce85251a960cfc12c834b8b1e076219fcd4b002237140718525067e383491180111c1e03dc6e280e3033a14946d4834b095212bc70483b7088a47cc07381c50892380c70280651bfe0564253822f06822cf21dbc0111b5237140718135033a1494684845f076e1e440ec43b78022383c1a584af1c1212a46e2852502fe38041a7850106e6465a1a7c015262606348fa434b802237140718135033a149490d87da861b281418691e4867f4f1c008c5251c1600446d480fd1c1e14c470681a5095a10048be806b0e3e1c2c1948d4b280a0cfc66292130892020c9058acc867f05dc4d44329801210ea186cd09086247ca182d20b1c090b1694a8d4a8023383c94a8d4b0022381470585250a6238342568401058a34245c181af04f21f6c704871f24161e142189270858b4a546a58e0b01d206dc24d884705e2331431b845717b60b1421892df247d0b1620084ad01ee04cc85d848280230ebc94a8011280a14c47074011a52a352c0998e0b060a14941868011093633145ed8e0f0a620b1470640119c160c3418283fb0a4a34245c184830f261e3c3bc8705076e00440d780b8861b115c178845f1a110c1621884350946331217fd1f31a110bd6531872c85bf47ac6a542d9a32636020cec19d033236020cec18b033a064c0cf8d091b52380c8c98105065a022c0b7835d06490b468c9844504b10b260a18141026a04ec7068dff1b02352c0a3865d096a065a15cc15501da352c1648da901f2383c9d185250a6207947058e0d031604fc20082d1022a2a143888d810e0a06ec6848b8305710b46a0292110892009c1e580b08593383c24d8d0901da382c22f8b83010a484c25184311a964e8c75485250a6206d470694051b0204fc162c4ad13ad0ace12b888c8507139c2d242818702258a050c5250a621304044400782ee1274003404180fa010406d8031014248aa13ac4dd019509c67d184bc84a710c41d7920b086e104c233424d86aa0c92124c89b1fae41842d5910a845718c411585750aee1eec12b840b0f9e)) (q (ReplayFast.packedGroup 6 0x185402940d58cbe21ca01fc391007d02fe00c89c88167180c9be40b18be6489c88440ad86021e240014067883e019a034c60b04d20b02033c60b0581019682e80cb0d5d018e1f690d90d51017e21486ef0c52121c6a9404b886a02fa01ac67d0901004e20090e88023478c00f8e96801f26144894003801e37140018112801f019c0098da9001e383400182c9033a00448f58d4b04b205fc2228e011c16342422f852b13ce0bac2348a0300ba47141a78d8106ba380c0cd871d2341004e0078e0d00060b240e9801102b62b7c0338175052a30142228e012356088c18c8311091a008c6f18dff00e60fc42068411015a1e0401a823b1c0a3844218827b002500f625a83b2801f067400180110a522722001ce0b000638340078dc500be012c6c040038006003c6478dc48007382c0078dc500be360409a803d1a12000c0c580e300d2352c07b80b1038a380c0328dff02b2018c3ed871f0e321e1439681d904b2039c18683b680c7004403140b180be3604034800f1b8a038c6d48c89235901a61058153001e371402f8d81026a062c0088069198a27ac37f84a9086a21ec702406980be360401e8d09001e371400180e71536129c2068e091c0a12bc8f7846d0d69019e0088c8f12ad018e254801880bf003c6e280111c1614ac0968018807b0024707803d08f236a2025c011008304d40c5852d0802006425481211ec61f3201ec0b3001e056c0e49193001e37146a5815b191203540c58a83001e056c644818b0102352c07c815e8073102c171856f0205003e01c8d810006062c0078e0d02ae00f46d480fd0082342402480e9094e01ec7058e09081a12bc70291ef0eb21c8c0914041801e383401c8d810022010425484af1c1210244bd4041816600f40078e0d0316010420684090605010601c8d81007a36a407e800f1c1a055c001818b0022010403d80d11c16117c84787090e3a04743ed81371a9637fc87680552331010601e80391b0236a407e818b0022013c02f8e0900821c7c03390db1bfd010638591cf1c1500f616281b71a12382c22f8b83001e383401c8d810006062c09980f7140a382402784092442331484691fa801f00f46d49295001d00f601c8d81031600447058027895a149c210400f836e342401c8d81002200f46a54003802201c403a81ef000636a40078dc50096009c6a580331c1a0514117818b002214a444380410382342406a81dd0e621bdc2008e0a8083003c7068dc50a520104025833d002236042568ed3164501060138d4b001e38340018da90022070c0e28d811a1200f601e8e0a804f000c49e8da8801f01d403c801109e2000c6d4804b23d6352c0078d8101ee08bc0c58695004d003e0078011096e437a001c00300d1009e1a18d808007323c001815b002244b400c4003801e012c0c58063044634240bb8dc501aa05040ad822f00ea01c403c8e0b01b6009c05680030046115c84787090dee00cc08b8d4a804f371466282950081000e7058dc50282020400880b1015a009c1f384a90006360425b8e0d0b4a47447aa87cc800703540a080fd22f2000c38f90fd217a38041538de281b70fec182406380ea01c4008806303de3712031c00f1c16012c117807500e2018c0c5852b23e6056c7d48141002233145ed80311c161bfc0ec881b086a1cc49158a1d1c0a11ec70883c30b462662007c00f00d305dc6e24067807236040c5811a801f003c7048047009608bc0c5814100ce33147d4803101b6382c1fa8f1c80cf003c03880630022019c70580190a5a03ca007c17900d2382403a8071002242ac66281d71b8a003c1fb83f307f238347028e11272a16a49c341d7998a036c0188d81009608bc0c584af03ae0714684846323f61c2438e883f13360b7c70641d78096360409b822f1c0622f43ca417980d238240258071031600e40e08dc51a12050423190ab198a01f4343919304b101a60348e0e81e7437c70640699c12011c025822f031601a4662803101e6371401c8d81026e382c5ed83f51e36003c38f8da901fa046a007c04b0072360409b822f031606dc68480d30be2118c00740f380d23314218804b045e050470580db0062382402383f5169614ac972406988623824023804b045e11247058e0507f600dc0bc8dc50282038c03480f30dd2378c22b89e90dfa0944122918b1bea158c15b821a82f338241cf804b031600e46c08137169603cc5c181b713e236a2034ce09073e00dc1fd8047009608bc03a807100f20504071863f0dd21d5c37e93fb1c22092c6fa81f101e6115c4f4918b056e01a2079c04707f600dc11786e90ed21fd403a80790022481497280f30b8101a61178214809701d403880791bfe224c12782571bea378c70881f102ee371403481791c16075c704804b0862383c2248e050e4a0e7c1dc877d0eea1d1c3b4821723920adc22b918b13d1012e705825702f2093c6f1807100f201d44498df5045e01c48558da9040604d409d804b1b01080e0718035008a1ba438289bb05fd075e6ff81771b8a382c071825700d205e41278de3006a01c403c8075112637d4022822f03ae1bcc39c8205241638446f18e05040609ec05842059bfe093c12b80691c1e3844102844906b508166ff825702f2093c6f1803500e201e403a88931bea01140bb8dc51c16038c11781d70de61ce410241d780e2) (ReplayFast.packedGroup 6 0x2e458a40cd80da00c4686939b23f503260188dcb007a389c29480b9095201b406484311c4a050c07189d703b60992064c0052416388a002ce25095201b401e8e2707ee00c46e58143017214a43e687a70ed20f641e9839d109a38843d6878501c6001424284830b0610c49868e2a817300c403fc03d0a7501b603f806d0062389429d845b096e388a03fc06d08ae00c403f853b25ae00ac71291f508b6388a03fc07f0382343422f8e2480ff00c403684571c4a14ec22d8e23005a47d2036c06d00fe0064018831e80ff01b422b80311b960c6c01889c910621ef49cd406d88ae00c46e5812d00da389c29489c92736067c0c9851d1c3e36bc63f8fc3167501b625b8e2308b63892018c0cd01723544018806d036a36bc62f80ed01c101b6712807f1a1a117c036407f8062354423280f518be36ba036c07f1c4e354409f8e25080205240f292d301d203b40018d0d199a01b470f82bd135608fc119807d849e384a036c003065a0cc46fd8353057626aa018c06d1b5e00c466684651a1a06a40698926806301fc05c84a91c4e389420085271aa201b46d780f91eba4e6409f803301be03fc8f684312416388c023845b01a6249c03e81ab0f26387c242832d0c72384c0648031008a0a346f290b31c5503fe380807d80fe389c6a8813f00da0b646d7406d80fe389c6a8813f006638942008527017212a40a481b5124e01b466680df01ea088c686807d03661c0470f87ab0dee0cb426b8045273103d60da884725ce3f1a03ece2501be01fc713813f0066100429380b90952088c686807d036648e49038e1f08623884196804524824e0c9d740d3825a02e605c9149020e0eca05cc96900fe389c0dd81bd019a02e47128527003102e62928daf1aa203e47138d0d0316389406c845f211e1c2438a8363002a044203fc07f010314c4714407f834201fc4b48149025e06ec04090ed1aa102068658daf01f23434040818b199a317c05c407f8292086c4b48daf03f6333403f80ff1aa2317c07a818b0376343405cc0d312ae255428580b883f7049c63a406d81da01b44a640459c2608ec0228de4838714ec4ab40a3a3260a5a028c0e31c4901167098235047e090c6fd8e011c564894149403183fe0c82006c40912f612dc6c284a902ae04842538ccd01d23894686938d08be47ec384871d0fb60d546a840019c4a333406f815501e2000471582b3038605fc7118e211c4e10d42b840018ef6389466680df01aa05540008de5048e01147138d51235e43346c24001999a389406a800d062a0002006c7030e16389466680df01aa05547118031081a388421a83151aa2486400640319c4600c418a8d508063389c3858e25199a037c0188155027e27bc1e68dfb0656387c028800d9b5e003405140518e061c2c6668c5f00a248b413d83171a19028e969818b036e47ec686400d88ae11741788d0c80031dec38180df1aa20fc420484071c4e38849cc813f086a00041dd828b01461524006827b190e3ae411b8dfa808b1dec06f80d507e2091c713813f235e07ec6c28045049f0cbc6fd424787e210242068e231c420e7c21a936481b7091c06d4225859649a20becb230a362cea031cbc512b9017602e896112a231dc112806304b21a2430a88e70a3a249c128895302fa02d433189410af2093a12cc8030dd63fdc4a9406392be018c4b1895312a209a44fb851712aa123c4458958844b258c031d01112b6018c4a8805d12a608944d7857f0cea18542f493311fe21f644c987c70f5e123c250422598ee018c331895e816b17a41508ff680c701744b0843100ba09dc28482591f861b8450489410dba173413a8c7712a2254c80884150cf2256c11289590cfe155c35486ad0b520cb41029097124e018c4aa80b507a2345a13bcc771cb109a64b0805d92a231dc02e82772762255c2f489531082144c493938112b50176134895f00ba2544144850311de0a12144c05d0b8e255c4a882890a22268a144d3850a22262202ec05d12a209dc341828592b21edc4a9405d80ba09de134895e80bb09a463b828504ee017472b87dd12a50a16281817484ef255c40f84e71cad05d64a889f512c6145c28e8955124e05d4247885e84d319f413486cb04ee140c4ab427784d2149462085250cfa0a1c36683570b4909a61348c410a0609a44b1867d12a21b3c299801f04db145c4aa42698c1218e486e8fc3178a000a12cc2750a7509463e98ed8849f43044ad400581c6116c002424b892e00ba122c63308e508ae58893b11609012e1fd804a844f11842a642258af62802110c37f1eda275210fc21f05b9086e00484bc842f4b5c8e28215892e426a106c4e70d01082e30384bf0ab90126024822a831301240c4401d80920072047c049011d00b6024802c83e701240f941a38092068a102c0491219080e024822483e3012437641ef80920bea0ebc049188d070e0248986833b01242ef419b809248820bfc049106505e602485ac82ef012447e41758092172a0afc0490779051602488f2826f012497440618092018209ac04911a5048e02488d0824301248e0411b80920ad2089c04904ed040e024849281e7012445740db809222a206ac0490f9d021e0248896805f0124017407b809201ea034c529010d013e024842900ce01a412d826d06b2056c44b4049809e012423480d480a7)))) (q (q (q (ReplayFast.packedGroup 6 0x2d3a034c0690a3e3742040c0eb25ce3fb2038c9cb13a6271440689c080db14ec245807100da03c4074842680db18a40aa817903ca2614786806c80e314ec0aa848b00e2079403e808104da05540f2807d12a1020629d8f1502aa01c40f2896300fb122c1a040718a7603c40f180e900e2122c326859b21b2322a038cf15091605b2020c36110020d92007c4e309ca07bc24585390082003a036c64d0c8a17fc35040638a06018a007c64d130a003c0f8929f01d60c5c0638f8b163d018e0318531003a2582031c48b068214c400e8f1509162cb45ac851b13a5015e0118029025500c61cd863726560cdc5a182d3235100963408814802b0094018852500121b2c2e893d506ea3f3c9fa8f25002a015c5788aff0a36270202bd3d506ea00c4292802500121b2c2e88f25002a3f3c7fa92a5078e4fd42fd90bf00ae018c5908b4516ae2cbc9f1889080c7018c7ec89cb0a362c92031cb130a36271202bc06d00ad00967e7894f00e24f540048175217e1b2c2fd806306ea3fd44ac895300fa258c040895f004a015a040c6131f264be41be809903d901f685f80090d9617ec7e1806280db0e6c1a4889b20c20d547f5841b10d64cac2d940318062002436585cd004a1b74036402580121b2c2fd8fcf217e4f547fa8349113641841aa801f10d61bc444a82111d7200940148337015e1654512938f00c70c04031800280db00c400486cb0bf642fc03e839300d901f618080ad00060824286848b00a101b60f48685102900c67e7806d00fa00c44a7407d80da3fd485f8fcf0d0a41ec86b83c913f101c600486cb0bf62572036cff5217e015c40a40318d0a002436585fb1f9e149472c80310cde029a018c03100b706dc0f44057a0c20d5444f405182ce2ca2003c13f000d011e0dc8750808b39bc0b2403f83f200fa020c17f0a6500de004843b064900c601892a923e500c66dd839900622f54074814f037e0792009c719002500c65ea839919ca05ec01883112326364c0a780e9023223ec76181e50a4a3b4c044401f803e1ab2006c0e903762062002c071116d0006000800500a2372a002c001000a343406c8e24800b000402b80d1001a389c0028d85006200dc24d8083088a36bc0c587431c52484471293990a4e26b201bc001199a037c7124001801a389c00085271c49000600680050e86003471380051b0a00c46a880f70266011c00084d70f521c4c08a400180da08bc0228037008e01f43c9800d1c4e00146c280311aa203dc9cc8e29008201ac09c871f0fba14ec0aa8e2500b634340748001150e028202dc00d1c4e00c46a880051b0a09e493892631c45000687384451c5600041208002808300140c5805b008231c202dc00500b63612036c045008e003471380051b0a00c46a880f7026600cc021856d24821ba43ee871900d614ec02dd38d034a06c40748daf1002387a022c047000a36140188d5101ee00cc709830b001a389c0028d850062354409980452732135c5b187a6808f003471384011c4900de0068047006e00142608954808f003471380311aa200dc0238e29273200146c2920b086211247128ccd0802016c0368daf00fa1c043c992390906343422b82f080fb00146c28031120e3542036c0f7034a48647a3806a80b700340e14047800a36140188c731aa100de00680050e8500360028d8500623544099800d0a4a011c6e58051006e0d2c036805b006e00340238dcb00a214940028d850062354409982c30e9e0a5c71281dd0e5a1ccc38287850a0247cc3208d0d0006117c93b82e9090901b600680471b96014429280051b0a00c46a881330066010c0368d0d1c4a01f437b873102c501b60368e2500fb00dc00680471b96014429280051b0a00c46a8813307ea0fec7118e2107420d2c0238031058647743a7406d806e00340238dcb00a214940028d85006235440998033008648ac37482c3052e010438c91c3038a1f6c97e84a9002900de01b804781020032020c031088a0b0a006c0051b0a003402081991b950106176800d800a36140188d51001a10342048e232342388471280051b0a1c7c3c191ee801b38940028d850062354407b81330066010c020815712f613c42548695023a1c8438f8763008e384c0b08dfb01b6000c072823f1e360fd4711890b0019011e0028d850062354409980330086035435380031c56039420186e2808338946e580e3000a36140188d5101ee04cc18d80bf0952487201bcdcb000a06646c24027834a009a018c3291b960c6c1aa853b1b9638940028d85033227240208e26800b00c46e5831b000a02e4713814d006e20542748411113500de05c8e270192028c0a6800500da00c46e580370812227434a8047241e429c3518e131c4238940a0875f07f61cd4700843503ae3332023c0b91c4e00dc44d889c806f02e47138e251c460fd402380311b96014406480a3029a001406684ed251610447108e2b006e01f491581410276384c1528d5080fb090c11b807c819b00c46e580510192028c0a680050d2a138c44d920f0d46384c0a0875f03b23804396829f03ae1c140668ccc819300140188dcb0316064c8e28dae8147001401880a30112471205cc031098a14ec2629061102900160188dcb017200f47138529000a388c25c80c901a6076c9cc8b370012116435640d38062372c01e8e270a52) (ReplayFast.packedGroup 6 0x31bc193408f819614ea038c5a5102901b641d836480d7054c1014065868a0d1c03d405386da0dec000404f89160062026c04f001d002e007805313a6002c4e089c5139e1c5c3fd878b009a131c4e3806500d6272c9fb93ef138501ae032806b009a131433f84f280cb01ac4e2800f009a131402989d3139e1c5c3fd87b1001627044e688390af2043c054404d80a6003c292800b00ca27543ea850d009901964e2805313a6003c4e78717001614944e087fb0f1601ac0368065138602c49fb850b075e272c4e38255091e17449d34065938a014c4e989cf001627040368f3100ca272c4df93ef138d0196316806b0cfe1664975832b00c901b603589c500a6274c00789cf0e2e1fec3d8878b0016270423e85f3139a20e4308857901524f8403689c30c66094c3028fc316e101b6007800b1382271402989d30e2e1fec3d889cd0c224f8441c80a90af21e2c03585f30d6602c420a8e8d26720ebc13f8605136901ae007806b1386142c24589c680d73a7c005800f00a6274c29289c50cf227540478511138601369d489c6801f014c4e989c50cf2003c004804d011e12044e3404d809a272c00789d100d615f4405406b80a6274c02689cb138a002c21989c0801f002c4e089c5009a272c1da89c900a6274c33c809d0916271c244800f0af20f940388ec5098a1f04036879f094a0434035400f80a6274c4e4809d013e270c064864d0146003a04fc48b138e027c28b89d4813f3c5404ec00b1382271402689cb00a6274c4e7809d13ee270a04ec09d136e273c30b800b1382271402689cb076a014c4e98679104e208c74f89d51fee10cc1cb87fb0ff21fcc2bc85890b1602a43c587b10f3639a482e831d138e122434889bf094a19dc76d84cb03ea03ec1c086fa813b002c4e089c5009a272c02989d30cf202744e18415013e31944da892706a210f204fc00b1382271402689cb00a6274c4fb89ce813b01344e589c500a6274c00589c1013a027c4e784330ab602a204fc9c918ca26d404f82f705f203cc830409f809a002c02989d30c9a15e406f8070813b18dc026809d1316272c02989d3001627044e289cf086615e486080a8813b01344e589c500a6274c00589c11052098a026c05313a6002404e89bd013e02bc06989cf016a270c74f842913aa1f9430989b5009a0df406dc48b069209c419a40b5813e034c4e7805313a6002c4e089c501b623942bc80b481b7002c4e08415137a014c4e985f3138a19e435989b504be21943fd933924a62732069c5f90c563be2057c09f01a602bca0e848b12120652069c00b262102be4e789b7013a26f44e2805313a619e400589c1136a20a443287fb0e9a4edc493409f938a014c4e986790016122c4e3808f1f863c5498880ae813b00244e2805313a619e400589c1104609f449389b506be10f43fd87f90f161d343e4879b01a6274404f89b704ba4edc148828f139e07fc11c85f90ab2439491e809d139a0ebc2bc853f0c3a0ab499d883d0fed027e004809e81a7249c00589c500a6274c33c89b5087a1fec3a6835f1382034c04f89b681a709749db829109c2273a04fc061032d014e06d804f8916271c28689d50a160ec2005c48b01a6122c02989c90016013c04f89c2809f091478a89cf071e013a057c9cf009f0c04057400b809e002c24580d380a627244e3850d13a9013e02989c9009e2754245850d138d013e02989c50916013c4e389c908461414285855d09ee270c08486330415013e4e489c7098e032c4e986790e2e142c3fc89c30f360e34086804f1052249c0f4837b17ee08f2027c9d30e2e142c4e186330fe63a444de8443251a013a029c0dd01a6275407089c3202227349dc8f15139e014c13a906080a7274c4de882710462744221805281c3034c74f89d481bf0dc449340dd81a64ec44ea40d39e26037c1b389c301ba3c4c06940df9e26271c06f851701a6270a06fc0df1e26271c0c185011e261dfc9a292a507520eb4337844d09364674073853501e6042ca0b40df938a274c36a86791e26023c4e340db939203462818014813f142c4e3408f93aa023c28689c8811f2744264848913aa274c34884a9013e145c4e180d313823ee451387fb0ff215e43e4879b0f4a1ebc068823125621a744e783af021a0cf41218313139a036c73a909b011e249c0ad81d30e9601ac1c18e5681b719a41838fe081a710a4280860322a63d2c790877f08a24a940428109077e10e40af8eb704de467204fc9d10992272c2f689e12046027c4e087f9152e1e6c4e7821904610346244849f075e4102064c06d0d6101ae1b48324804f0524651815719c2337406880fd095a01ac38f878301b6009c2928ce50006078403a814f026210045428c99093a032466c844701a611042588c84804f052465180df004e337206dccdd01be1004072814f01a205240aa813101b5037e0ab8ce081b7328c64c8cc7008603f4019823f095a3f4a069c0d905c103460a481a51945033683f8c3b059e17fc23f40c980ee326424e8cd924160f0466d839d24fd02f611f81b30179031e0d481a519e502fe0d981b119e102e60d78d0e815f2dc4001409984d60d9413580a10946407c0dc81e901da245c8c083370fc607dc16a80991e95029e1ca8e18814714c400e40a185562b8c97f820707660266785813509ea4a92041c949134a)) (q (ReplayFast.packedGroup 6 0x5607a818b088a125c00a80410322051c96b810d0cd20142020c0f50316111424b8669002a01040a392d7021a014613888148083062c04f80f5088a108c01684970cd2014402080650582034c1cd90111d3e02c462580af066d01960c480d280a3027c30580d280830b5c028403f888a0da401f88b502e500fe045810102de47ac45a803f06d21114032804100d2020405081b102110206045810106d202040b74041811604040b78369008239dc9344041811604041b491eb0a7601040b74065916a111448d8369011604040b780a123d614ec2d280fa807f464c222803f252a328c0bd8d72807f0da48c9844505ca022c080816f007e32748f5853b194214a44e4819f193e246c020c0a101f500fe8c9844505ca06046bd8d7723d614ec6bc85271392022c080816f05ce4a647f6838f01cd005e093853102ae005c01f804101060364032800502422b8c792835501ae024a032c127008203640f1806481b3149426d80d925c1020e02081270a4a03c4091891109b60362020c03f002e026413580f1008100fe1a48017024e149401f80f10246136c1b980930112244201fc10f002e049c29881570c9a00fc1a288e5010603b40f2848b175903b6292820509b60222041c0831cc100fe1a2810f024e193400b85310a4a055c1878373218200fc31780af0ee6462c0768973033604a425384db25e60224088403fa18200fc09385310aea15cc1958409040a088471b410f802e049c298841102fe1a9c12b811b021e0c3c5c680af22de29c498885b8807f055c01f80f1188500fe01f86e109160e2c049403f824e1b8424580170a4a055c01f8e9b015e1b7200bc12b00a6049c26d80d50a6211d41948915001200f400b89a082570d2409581330712014a099cbad1d5104ae093834902ae1494095808917d104ae1a4812b25c21d94049412b82ae13b2093c3490f69049607880e905d5040e2159038817302e46c340dd81ba0bf2036c26b076601b4103810281b30224049c09312a9031606c81770716039a049c127129603444b180c51282024c24c893a8127252c09380c512820a0413089630d220344286851712ae25444a98f1910061d9c3758ff7129e14048a992a502b60c2430593450126133408540c581a203144ae812b0c6e10a44a98053083a15544a78959137e10cc262857921824d9c5a040c5824e258c09586ef018a0492095c201024f43844938e9f0a32254200fc009004241841a4801f0499049628d8926823b073497e41198a4e087208bc797009904566b981af19ed044632f8066821f10440ac807a821b0b6c5c7410b84960eca00ac01516a9042600a835e81ff005416340fd802a0f8a07dc0150b8903e600a8bf481ef00545e440f5802a276a075c01507bd036600a912681a700541bd40d1802a2582064c01512e9030e00a8b2c815300545ac40a5802a2d42051c9e5044e2aea04fc0150a1101d672b80d91a3901c61968147064900861a48075040e028c192837300420ecc03880a51e2a027a052c0091f46443204fc39b013e11c2038c075004204947cb839300e100860109060813f0eac24b809e804301d41a480a3064a0a6c01084e8814701d418c824880d7053c0354075814a4182038c349066e00249a5872b1142189421f86af00e20c9414d926c80e31024885406792ca01744bf4055810a0d740504053802a014a01bc015154e0dbc59640358c66019a018c1cb009900560688015009e00c200ac01521c200c200ac01509161c6a018c015006e015401a86d501a2013400a80310456146459140319e2a3edc026803120b601c44ae8af914723bfc0ae8aae80e3015401a82870196169202ac0d1102a013400a850f0a26122c581405181c20b0425f827304de021a01bc48b0faa0344418403181a200c41be86e10442013400a81771fc607a441240319f860134018801501a2122c481881480630df433e86e1009a065c00a848f02d9005600a803109ea130a018c0150062014401b8e6f0d8e09c406881e90c6a00dc026405181a2015473784e700a1015600a80310d8e11e2028c071102900c6068803703d2014402a8815006247ac2d24031828a03447378051232600dc0f48e9f042a045c0a8803103220132018c06f00ea01dc01840558692415c02880d1235647ac0a980550646416c2e38e6f21be034a028c05101a23f5c0514071806e0322028c0d1006e07a47eb8070806f014400a80090a0a034424583b30692125c24a819d006e02a436490611fd60d54274818d112a3e8c0618337026e3ae2054c3490012414c054824d0f960cdc30083d50f4102961aa8894806f005402883b309ea12541a48505085218241bc90b903e602a401b81a3014a0f3a046c81509160a0a028c82b01a2205474f842920b60234075890b0f6a3b5478680030f12143494e805081d7034440a85a501a2028a046c01520b618a421488750bf60b0405a80d1102a10a4736909b09ce125c78680eb011a11aa075c0eb0b4903ce073804c81d7034487690db06ed039e0be850f0a2a2cba072c48125ad038e02e894e80c301843f684f681c300a40118461010d037e97080050b6d03760d8819f1afd034e1088417064903260f485a4816b13d41d940b18bb208b48d382ae815f17642e68455056102a67eb8127024a045a051c48b09cd027e217802e813b) (ReplayFast.packedGroup 6 0x182c00d896900b6007481a844f21b6029c293827b1c6a364403a8d651a3a39148d0845f07f61c7c05e90bd00060a746f5401d9d6e400c005865f1605006e0f4876500a6435c485801b01d205c45c8401b81fa108c0e8842502920104761812100d1005e0f4842321da008c01580290345004e009929d03d1004e00980111f4d004e00b824c801f0014245895512ae143424580932772258a005c1011b1a12b47274005801602d4002400b800e122c0134005800a00f475f8026800b002c007800705e24b840268005091625a4299815709da02c405c40058026007400d800500ca014a00ec0090026001424580cb003a1ab200dc0130916002c02693b902d9004e245800b01860d049dc936f00ba019c578851712ed0016245800f0016009c003896900260024002801b003b001c007819709ea00ba00dc0070156112c25940138916009c00793b9000e25a400582f100260e1c01a401380e203b4003804d017213d43b980df00d9003e245800f011e0292007c027001e004c00580071f9614ec29c80631759003e0078013000e022c00d80ab2626042a00dc00b0026003c85180071f9601cc00e801b01c500767a5850101660f14226401b801e001c00580130a763f2c7e690a3003613d48f584191759006e003800b002601447f1400f801e002c03e803d012601748a981cb028a2bc40648aef12ee0df41b481e68027006c009804c8037003c01e81c8802729fc007c0270059002e74f80130916006c00e800b001e00cc01ac0f5000601341cd8071015a146c0b34033803a002c009801b0916003c07a803312d2211c026800525c202fc03640138c6e122c00d804d001600cc214801300e601dc03c860d1112223483281cf0a764b4c023806c8027006c00e800b0066073c1c280c1006a0e1c989805300260faa01ac04d006a25a4754800500920ce404d822500d900d629d91f101b9006e01e8032801700cc01e80350a76002c0f28033007a006c01a853b252a055401d848b12d2017c043832506ba027201dc0d3064900d600e848b007600d440881570a7100f603e8169021100d605a80339cde001c013c07d0fd2024a00ec0270066001c9a2807d003a0342019c027016a14e2013c0270916024c03e8033000d009e01381690eca44ac9a281bf0cd214c40224027800e02d4003802702d610a49528e751cf6494408986690d5200bc01a402789ba14c49528026806b071c27d8846806725a4003929500124da474f8429076644347eb80e1092a0d7407b9415004e4d9c1cd8267038d00be00b8532804f055c878818c8037024402f4013a572004c045810a8027099c31893dd23b607ac86083dd006a0e8c041400d892a042a003c04d005e004c0d281ab008600346c48013009a06940178005002a006c0218445001a22d407481e5004e245429892e1019a000c6c88d271b1e360c11f80070066362a00dc04d0026005400d804b018e00f4299404b803600bc02684f90cd212ec3cb40438012013400981a5035200bc679848b097500ce8a98228803702540174013805e4b84002801302920484969800d23260054292804d19ee088c6da8d35000601bc65881b308be00cc6d8832d066236ac6d38353027a0aec00d804b017626ac6d28db30e0e100402c8db90a622f52009c04d022a00bc00a80990a6201fc002844501d222d448a80cd03ca04c46dc80031ae632c46d58db51a6a12b4021811f047e004a04cc02f022e02560748b8880ff00bc02680b7122a0cd2037cdb5021a000a017c02f002a01fc04c402f809a18d400a802d81de14ea00ac04d018a027c03784ff092e123c097814b232607a40168093064a0c9c00a80d301fe03e414c8095005d027e0f480998c6a0132037c1e9009a18d405091930846027c245812f0126452403782d50131027e2178429084641ac06781e9009a027c0c740a1820e03f204cc09f141d003e026853b042e003a038c37300ab015408e807112224b4c0a7832480e30dcc04c805480c30244078405580aa0dcc13592ff06c2246c766804d14fe0cb48c9832480ab09ac1b9836125fe015405092e71d9a01848ce804d00e229fa007cbad001d030e1a080928153030c28680a880630644018406d98ae06c403640bf81b6203c317809a80db240403640b9817e02e2051c66909ea028a012c1050cd213d40728024821b24940364045808a1aa200ac04d088a283c00a81848213122c04941018956434a032c63900c9002e092800a803f007c00540218042002a033c63900cd03d631c906c81bf18e406f40f187c2002a031c063001503b631c92d4815b18e4056405f80be002a06dc2eb00150366177800a807700ec00540d78c7239ca058c8850015029678a800a813718e42db40918bfe002a043c5f90015020e31c85b8810318e42d7406d8c9a002a034c207153101861b9806c80a31fa4030404189ea021a01ac2f3043d003e0c5809a80172c6c005848b16520144020400b801611dc55780691652029400785250a2a144c5a98b0b1cf639bc8a1815b06fa1d7451c895d013e21c412d803480d3143c00740518a1a003e0288b53001e146c2458b2880cb002406d889b07660d24830839b08360cdc24b841106aa4cac0488bfd0b6501464ae8fc314ea4ee455782610dc20df40078871014901068708b52801f2574007807d1669))) (q (q (ReplayFast.packedGroup 4 0xcd419d80d5015e41446198039001606b2006c48b00222054009801921c2005c06983690152114c3fe8729002a025c15382a901f2006c006852b1841003600b80d30022205400a801301f200749518085001200340cb401d80120cac19781cb08f2083200dc3450022006400b80d304f60da4004818702b6006c6e0832b065e00c200dcdbf03fa158406b80811682377a00ac013001200541d240118026005c004834901f2004400ac479271d004e00a80131029006600c80170fd2034c00e81b9003e034c48590d70046053c76181210035008e40a80d31216435c0118027a74603e2011c01b0ca2452c08c401d803a242c86b910d0046006c45183348037024400d4023a7460cd200ec0911216435c096814900423b0c090801b81b23a2c03040198fd2005c069801f0119005e00c8fd7000a005a00cc0190a4a02241aa805721da14ea00cc015002f13ac40a800109164384075850d006d00561aa906080270d542d2401181f20e92001c003011a41841aa8003001e004405a82968023004c001808d001e122c00c810300220d5400483b309ea25ac1a486ab064e104403d814d039223541514013816a0052001c01703d2000c0dc81bf01fa1fa42118053084a010426692a3065603fa001c01703d2004c86b897b0032062c211876500a6) (ReplayFast.packedGroup 3 0x140f4804d000200fc53f4009800a0ecc0048055001607a4008800d0012028c24584f500d642ba008c00b001a0024026928f262602ac1d9810b09ea001404581e9034e464c051400d8016001a004c005001a01c400581e9000e00240268461076650540128a7e801b002c2458005001a4ee400580f2801b4184010835700c9002e00287e9001a435c245800b12f64182005c00d001210ec1d9848b009e003448590d70032005c069802700160044193829b041e020c5f081de8023435c868830f01aa436c5c680af01d211ac27a8f37043a197c109400b802e0034013848b21ae434400c80d303162f540dc81b5036e)) (q (ReplayFast.packedGroup 1 0x3ec199874f03aa465c0018dd68023002c0028009009a034c9dc848b01cd0036004800d0622002c18c890f000a07a4026800701ee0372006c00b2326) (ReplayFast.packedGroup 0 0x7800b000e0044006800b000a07a4004804d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27850 : (runProg 6 (evenMask 217) (s27850,get4 s27850 0) p27850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h90 h91 h96 h104 h106 h109 h111 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s27850 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z885 u26 26),Z5036,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1836 4),Z5843,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2784 117),(R (R Z7651 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4436 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1081,Z5252,Z1081,Z1081⟩,⟨Z2047,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2047,Z2047⟩,(R u121 (R u90 Z2976 90) 121)⟩,⟨⟨(R u65 Z418 65),Z4614,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1230 u96 96),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u109 Z2376 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3375⟩,⟨⟨Z666,(R Z4856 u78 78),Z666,Z666⟩,⟨Z1568,Z5689,Z1568,Z1568⟩,⟨Z2672,(R (R Z7237 u64 64) u128 128),Z2672,Z2672⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4047 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,Z5067,Z950,Z950⟩,⟨(R u117 Z1903 117),Z5958,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),(R (R Z7747 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z250,(R (R Z4462 u32 32) u96 96),Z250,Z250⟩,⟨Z1116,(R (R Z5509 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z2159 u46 46),Z6759,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z518 u27 27),Z4718,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u90 (R Z1335 u89 89) 90),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩,⟨(R u47 (R Z2423 u45 45) 47),(R (R Z7036 u64 64) u128 128),(R u47 (R Z2423 u45 45) 47),(R u47 (R Z2423 u45 45) 47)⟩,Z3428⟩,⟨⟨Z716,(R Z4891 u78 78),Z716,Z716⟩,⟨(R u65 Z1689 65),(R Z5713 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2703,Z7305,Z2703,Z2703⟩,Z3715⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4118,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),Z5129,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1955,Z6174,Z1955,Z1955⟩,⟨(R Z2883 u64 64),(R (R (R Z7807 u64 64) u104 104) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z317,Z4512,Z317,Z317⟩,⟨Z1151,Z5531,Z1151,Z1151⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6823 u104 104),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1418 u26 26) u27 27),(R (R Z5640 u32 32) u96 96),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7078 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3498⟩,⟨⟨Z742,(R (R Z4979 u32 32) u96 96),Z742,Z742⟩,⟨(R Z1760 u106 106),Z5747,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2725 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4372 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),Z5229,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u47 Z1988 47),(R (R Z6398 u64 64) u128 128),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u57 Z2927 57),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4551,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1180,Z5572,Z1180,Z1180⟩,⟨Z2278,(R (R Z6877 u64 64) u128 128),Z2278,Z2278⟩,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z637,(R (R (R Z4836 u32 32) u78 78) u96 96),Z637,Z637⟩,⟨(R (R Z1495 u89 89) u125 125),Z5657,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2613,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2613,Z2613⟩,Z3585⟩,⟨⟨Z791,Z4999,Z791,Z791⟩,⟨Z1803,(R Z5783 u106 106),Z1803,Z1803⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7500 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z897,Z5042,Z897,Z897⟩,⟨(R u68 Z1853 68),Z5858,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2788 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4444 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1090,(R Z5258 u106 106),Z1090,Z1090⟩,⟨(R u57 Z2086 57),Z6733,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z431 65),Z4670,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R (R Z5603 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6981 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3385⟩,⟨⟨(R Z677 u46 46),(R (R Z4867 u78 78) u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u91 Z1591 91),Z5695,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2678,(R (R Z7264 u64 64) u128 128),Z2678,Z2678⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4074,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z958 91),Z5114,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5998,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2835 117),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z270,(R (R Z4466 u32 32) u96 96),Z270,Z270⟩,⟨Z1122,(R (R Z5514 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2189,Z6768,Z2189,Z2189⟩,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z532,(R Z4739 u78 78),Z532,Z532⟩,⟨(R u90 (R Z1339 u89 89) 90),(R (R Z5621 u32 32) u96 96),(R u90 (R Z1339 u89 89) 90),(R u90 (R Z1339 u89 89) 90)⟩,⟨(R u47 Z2461 47),Z7053,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3456⟩,⟨⟨(R u47 Z720 47),(R Z4897 u78 78),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u65 Z1700 65),Z5721,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2707,(R (R Z7342 u64 64) u128 128),Z2707,Z2707⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4146,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5156 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1968,(R (R Z6230 u64 64) u128 128),Z1968,Z1968⟩,⟨(R Z2908 u104 104),(R (R Z7817 u64 64) u128 128),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z329,Z4519,Z329,Z329⟩,⟨Z1160,Z5538,Z1160,Z1160⟩,⟨Z2245,Z6843,Z2245,Z2245⟩,Z3204⟩,⟨⟨(R u68 Z577 68),(R Z4779 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 (R u90 Z1424 90) 91),(R (R Z5644 u32 32) u96 96),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2560,(R (R Z7106 u64 64) u128 128),Z2560,Z2560⟩,Z3527⟩,⟨⟨(R Z753 u111 111),(R (R Z4984 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1764 u106 106),Z5752,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2735 53),(R Z7449 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4412,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),(R (R Z5236 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z6530 u64 64) u128 128),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z365 68),(R Z4586 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1189,Z5583,Z1189,Z1189⟩,⟨(R Z2290 u106 106),(R (R Z6900 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3321⟩,⟨⟨(R u109 Z641 109),(R Z4840 u78 78),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1500,Z5661,Z1500,Z1500⟩,⟨Z2637,(R (R Z7172 u64 64) u128 128),Z2637,Z2637⟩,Z3593⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5006,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1814,Z5799,Z1814,Z1814⟩,⟨(R u53 Z2756 53),(R (R Z7551 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3963,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z913,Z5050,Z913,Z913⟩,⟨(R u68 Z1864 68),Z5864,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2807 53),(R (R Z7687 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4449 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1101,Z5279,Z1101,Z1101⟩,⟨(R u121 Z2123 121),Z6738,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z461 u26 26),Z4697,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u90 Z1326 90),(R (R Z5607 u32 32) u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u47 Z2409 47),(R (R Z7008 u64 64) u128 128),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3412⟩,⟨⟨Z708,(R Z4873 u78 78),Z708,Z708⟩,⟨Z1595,Z5700,Z1595,Z1595⟩,⟨Z2683,(R (R Z7286 u64 64) u128 128),Z2683,Z2683⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4086,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5118 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,Z6038,Z1924,Z1924⟩,⟨(R u117 Z2845 117),(R Z7782 u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4478,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1126,(R (R Z5518 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2213,(R (R Z6778 u64 64) u128 128),Z2213,Z2213⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z546,(R Z4746 u78 78),Z546,Z546⟩,⟨(R u91 Z1384 91),(R (R Z5632 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2493,(R Z7062 u104 104),Z2493,Z2493⟩,Z3471⟩,⟨⟨(R u47 Z724 47),(R Z4902 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1720,Z5735,Z1720,Z1720⟩,⟨Z2714,(R (R Z7369 u64 64) u128 128),Z2714,Z2714⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4202 u32 32) u96 96),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1012 68),Z5186,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1974 u104 104),(R (R Z6290 u64 64) u128 128),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2914 57),(R Z7828 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z334,Z4530,Z334,Z334⟩,⟨Z1165,(R Z5542 u106 106),Z1165,Z1165⟩,⟨Z2254,Z6851,Z2254,Z2254⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1458,(R (R Z5648 u32 32) u96 96),Z1458,Z1458⟩,⟨Z2585,(R (R Z7136 u64 64) u128 128),Z2585,Z2585⟩,Z3540⟩,⟨⟨(R Z757 u111 111),(R (R Z4988 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1782,(R Z5769 u106 106),Z1782,Z1782⟩,⟨(R u117 Z2740 117),Z7456,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4426 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),(R (R Z5241 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2032,Z6602,Z2032,Z2032⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z377 68),Z4596,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1207 u32 32),(R (R Z5589 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2294 u106 106),(R Z6913 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3341⟩,⟨⟨Z653,(R Z4845 u78 78),Z653,Z653⟩,⟨Z1520,(R Z5668 u106 106),Z1520,Z1520⟩,⟨Z2658,Z7186,Z2658,Z2658⟩,Z3613⟩,⟨⟨(R u1 Z814 1),Z5010,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z5808,Z1818,Z1818⟩,⟨(R u53 Z2760 53),Z7567,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4015 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u27 27),Z5056,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1881 53),Z5868,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2817 53),(R (R Z7726 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z243,(R (R Z4457 u32 32) u96 96),Z243,Z243⟩,⟨Z1107,Z5299,Z1107,Z1107⟩,⟨Z2138,(R (R Z6747 u64 64) u128 128),Z2138,Z2138⟩,(R Z3073 u64 64)⟩,⟨⟨Z493,Z4706,Z493,Z493⟩,⟨(R u90 Z1331 90),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u47 Z2419 47),(R (R Z7021 u64 64) u128 128),(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3422⟩,⟨⟨(R u47 Z712 47),(R Z4885 u78 78),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1599,Z5706,Z1599,Z1599⟩,⟨Z2694,Z7297,Z2694,Z2694⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4102,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5123 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1946 u46 46),Z6110,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2859,(R (R Z7796 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z303,Z4496,Z303,Z303⟩,⟨Z1134,Z5523,Z1134,Z1134⟩,⟨Z2230,Z6788,Z2230,Z2230⟩,Z3158⟩,⟨⟨(R u4 Z555 4),(R Z4750 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5636 u32 32) u96 96),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z7071,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3489⟩,⟨⟨Z734,Z4933,Z734,Z734⟩,⟨Z1735,Z5740,Z1735,Z1735⟩,⟨Z2718,(R (R Z7391 u64 64) u128 128),Z2718,Z2718⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4235,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1018,(R (R Z5222 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1978,(R Z6334 u46 46),Z1978,Z1978⟩,⟨(R u57 Z2921 57),(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4542,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1176,Z5555,Z1176,Z1176⟩,⟨Z2267,(R (R Z6862 u64 64) u128 128),Z2267,Z2267⟩,(R u47 Z3231 47)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1471,(R (R Z5652 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2608,(R (R Z7151 u64 64) u128 128),Z2608,Z2608⟩,Z3555⟩,⟨⟨Z780,Z4995,Z780,Z780⟩,⟨Z1790,(R Z5779 u106 106),Z1790,Z1790⟩,⟨(R u117 Z2745 117),(R Z7479 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1070,(R (R Z5245 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2040,(R (R Z6650 u64 64) u128 128),Z2040,Z2040⟩,(R u57 Z2952 57)⟩,⟨⟨(R u1 Z392 1),Z4604,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1218,(R (R Z5594 u32 32) u96 96),Z1218,Z1218⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6934,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3355⟩,⟨⟨Z658,(R (R Z4849 u78 78) u106 106),Z658,Z658⟩,⟨(R u90 Z1544 90),Z5677,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2666,Z7197,Z2666,Z2666⟩,Z3635⟩,⟨⟨(R u65 Z843 65),Z5024,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),Z5813,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2780 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,Z5038,Z887,Z887⟩,⟨(R u4 Z1837 4),Z5847,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2785 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4441 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1082,Z5253,Z1082,Z1082⟩,⟨Z2052,(R (R Z6710 u64 64) u128 128),Z2052,Z2052⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z422 65),Z4618,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u96 96),(R (R Z5599 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u109 Z2377 109),Z6964,(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3376⟩,⟨⟨Z669,(R (R Z4859 u78 78) u106 106),Z669,Z669⟩,⟨Z1569,Z5690,Z1569,Z1569⟩,⟨Z2673,(R (R Z7247 u64 64) u128 128),Z2673,Z2673⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4069 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z952 91),(R (R Z5102 u32 32) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5966,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2822 53),(R (R Z7753 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z251,(R (R Z4463 u32 32) u96 96),Z251,Z251⟩,⟨Z1117,(R (R Z5510 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2160,(R (R Z6763 u64 64) u128 128),Z2160,Z2160⟩,Z3092⟩,⟨⟨(R Z519 u27 27),Z4720,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u90 (R Z1336 u89 89) 90),(R (R Z5618 u32 32) u96 96),(R u90 (R Z1336 u89 89) 90),(R u90 (R Z1336 u89 89) 90)⟩,⟨(R u47 (R Z2425 u45 45) 47),Z7038,(R u47 (R Z2425 u45 45) 47),(R u47 (R Z2425 u45 45) 47)⟩,Z3430⟩,⟨⟨Z717,(R Z4893 u78 78),Z717,Z717⟩,⟨(R u65 Z1692 65),(R Z5714 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2704,(R (R Z7306 u64 64) u128 128),Z2704,Z2704⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4120,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),Z5144,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1957,Z6206,Z1957,Z1957⟩,⟨Z2892,Z7810,Z2892,Z2892⟩⟩,⟨⟨Z322,(R Z4514 u106 106),Z322,Z322⟩,⟨Z1153,(R Z5532 u106 106),Z1153,Z1153⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z6825 u46 46),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u4 Z564 4),(R Z4773 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5641 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7081 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3500⟩,⟨⟨Z743,(R (R Z4980 u32 32) u96 96),Z743,Z743⟩,⟨Z1761,Z5748,Z1761,Z1761⟩,⟨(R u53 Z2728 53),(R Z7428 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4380,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),Z5230,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u47 Z1995 47),(R (R Z6446 u64 64) u128 128),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z352 4),(R Z4554 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1181,Z5573,Z1181,Z1181⟩,⟨Z2285,(R Z6879 u46 46),Z2285,Z2285⟩,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u109 Z638 109),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1496 u89 89) u125 125),Z5658,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2623,(R Z7163 u46 46),Z2623,Z2623⟩,Z3586⟩,⟨⟨Z793,(R Z5002 u106 106),Z793,Z793⟩,⟨Z1805,(R Z5785 u106 106),Z1805,Z1805⟩,⟨Z2753,(R (R Z7511 u64 64) u128 128),Z2753,Z2753⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3922 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u90 Z899 90),Z5043,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1854 68),Z5859,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2789 117),(R (R (R Z7677 u64 64) u104 104) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4445 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1093,Z5262,Z1093,Z1093⟩,⟨(R u57 Z2091 57),Z6734,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z436 u89 89),Z4683,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u57 Z1254 57),(R (R Z5604 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u47 Z2406 47),(R (R Z6991 u64 64) u128 128),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3386⟩,⟨⟨Z705,(R Z4870 u78 78),Z705,Z705⟩,⟨(R u91 Z1592 91),Z5697,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2679,(R (R Z7271 u64 64) u128 128),Z2679,Z2679⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4078,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z961 91),(R (R Z5115 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1913 117),Z6002,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2836 117),(R (R Z7768 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4467 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1123,(R (R Z5515 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u47 Z2194 47),Z6769,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u91 Z535 91),(R Z4740 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1372 91),(R (R Z5622 u32 32) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u47 Z2463 47),Z7056,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3458⟩,⟨⟨(R u47 Z721 47),(R Z4898 u78 78),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u65 Z1703 65),Z5722,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2709,(R (R Z7352 u64 64) u128 128),Z2709,Z2709⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4154,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),Z5161,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1971 u104 104),Z6234,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7818 u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z330,Z4520,Z330,Z330⟩,⟨Z1161,Z5539,Z1161,Z1161⟩,⟨Z2246,(R Z6844 u46 46),Z2246,Z2246⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1429 91),(R (R Z5645 u32 32) u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2576,(R (R Z7117 u64 64) u128 128),Z2576,Z2576⟩,Z3530⟩,⟨⟨(R Z754 u111 111),(R (R Z4985 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1765,(R Z5754 u106 106),Z1765,Z1765⟩,⟨(R u53 Z2736 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4421 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6554 u46 46),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z366 68),(R Z4588 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1192,Z5585,Z1192,Z1192⟩,⟨(R Z2291 u106 106),Z6902,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3331⟩,⟨⟨(R u109 Z644 109),(R Z4842 u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1508,Z5662,Z1508,Z1508⟩,⟨Z2639,Z7173,Z2639,Z2639⟩,Z3594⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5007,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1815,Z5801,Z1815,Z1815⟩,⟨(R u53 Z2757 53),(R (R Z7560 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z5051,Z917,Z917⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨(R u53 Z2808 53),(R (R Z7696 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4450 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1103,Z5282,Z1103,Z1103⟩,⟨(R u121 Z2125 121),Z6740,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3013 57)⟩,⟨⟨Z462,Z4698,Z462,Z462⟩,⟨(R u90 Z1327 90),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u47 Z2410 47),(R Z7012 u46 46),(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3413⟩,⟨⟨(R u47 Z709 47),(R Z4874 u78 78),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u91 Z1596 91),Z5701,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2684,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2684,Z2684⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4088,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5120 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1928,Z6042,Z1928,Z1928⟩,⟨(R u117 Z2846 117),(R (R (R Z7786 u64 64) u104 104) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z281,Z4490,Z281,Z281⟩,⟨Z1127,(R (R Z5519 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2217,Z6781,Z2217,Z2217⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z548 4),(R Z4747 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R Z5633 u32 32) u96 96),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z7064 u46 46),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3472⟩,⟨⟨(R u47 Z725 47),(R Z4903 u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1726,Z5737,Z1726,Z1726⟩,⟨Z2715,(R (R Z7376 u64 64) u128 128),Z2715,Z2715⟩,Z3757⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4204 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),Z5187,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1975,Z6298,Z1975,Z1975⟩,⟨(R u57 Z2916 57),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4534,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1172,(R Z5548 u106 106),Z1172,Z1172⟩,⟨Z2256,(R (R Z6855 u64 64) u128 128),Z2256,Z2256⟩,(R Z3209 u125 125)⟩,⟨⟨(R u68 Z587 68),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1459,(R (R Z5649 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2599,Z7137,Z2599,Z2599⟩,Z3547⟩,⟨⟨Z758,(R (R Z4989 u32 32) u96 96),Z758,Z758⟩,⟨Z1787,(R Z5770 u106 106),Z1787,Z1787⟩,⟨(R u117 Z2741 117),(R (R Z7460 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4428 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1065 117),(R (R Z5242 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2033,(R (R Z6626 u64 64) u128 128),Z2033,Z2033⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z384 u104 104),Z4598,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1209,(R (R Z5591 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u109 Z2326 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3351⟩,⟨⟨Z654,(R Z4846 u78 78),Z654,Z654⟩,⟨(R u90 Z1531 90),(R Z5671 u106 106),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R Z2660 u123 123),(R (R Z7187 u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3620⟩,⟨⟨(R u1 Z817 1),(R Z5014 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1822 4),Z5809,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),Z7576,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4023 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u27 27),(R (R Z5060 u32 32) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 Z1883 53),Z5869,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2818 53),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z244,(R (R Z4458 u32 32) u96 96),Z244,Z244⟩,⟨Z1113,Z5304,Z1113,Z1113⟩,⟨Z2140,Z6748,Z2140,Z2140⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z514 u27 27),Z4707,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u90 Z1332 90),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u47 Z2420 47),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3424⟩,⟨⟨Z713,(R Z4886 u78 78),Z713,Z713⟩,⟨(R Z1603 u96 96),Z5707,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2697,(R Z7301 u104 104),Z2697,Z2697⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4106,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5124 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1948 u46 46),Z6130,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2878,(R Z7797 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z304,Z4502,Z304,Z304⟩,⟨Z1135,Z5526,Z1135,Z1135⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6789 u46 46),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z5637 u32 32) u96 96),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z7072,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3491⟩,⟨⟨Z736,Z4934,Z736,Z736⟩,⟨Z1738,Z5742,Z1738,Z1738⟩,⟨(R u53 Z2721 53),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4243,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1023,Z5224,Z1023,Z1023⟩,⟨(R u47 Z1982 47),Z6342,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2922 57),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4546,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1177,Z5556,Z1177,Z1177⟩,⟨Z2273,(R (R Z6868 u64 64) u128 128),Z2273,Z2273⟩,(R Z3233 u64 64)⟩,⟨⟨Z599,(R (R (R Z4833 u32 32) u78 78) u96 96),Z599,Z599⟩,⟨Z1473,(R Z5653 u106 106),Z1473,Z1473⟩,⟨Z2609,(R Z7152 u104 104),Z2609,Z2609⟩,Z3581⟩,⟨⟨(R Z781 u32 32),Z4996,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1796,(R Z5780 u106 106),Z1796,Z1796⟩,⟨(R u117 Z2747 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4433 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1076,(R (R Z5246 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2042,(R (R (R Z6670 u64 64) u104 104) u128 128),Z2042,Z2042⟩,(R u57 Z2954 57)⟩,⟨⟨(R u1 Z395 1),Z4606,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1221,(R (R Z5595 u32 32) u96 96),Z1221,Z1221⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z6940 u104 104),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3357⟩,⟨⟨Z660,(R Z4852 u78 78),Z660,Z660⟩,⟨(R (R Z1550 u78 78) u96 96),Z5678,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2667,(R Z7198 u46 46),Z2667,Z2667⟩,Z3637⟩,⟨⟨(R u65 Z849 65),Z5025,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),Z5816,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2781 117),(R (R Z7596 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z888 u26 26),Z5039,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1838 4),Z5849,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2786 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4442 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1087,Z5255,Z1087,Z1087⟩,⟨Z2055,(R (R Z6730 u64 64) u128 128),Z2055,Z2055⟩,(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨(R u65 Z424 65),Z4619,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1233 u96 96),(R (R Z5601 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u109 Z2382 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3382⟩,⟨⟨(R Z675 u46 46),(R (R Z4861 u78 78) u106 106),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1573,Z5693,Z1573,Z1573⟩,⟨Z2675,(R (R Z7256 u64 64) u128 128),Z2675,Z2675⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4070 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z954 91),Z5104,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1907 117),Z5970,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2833 117),(R (R (R Z7758 u64 64) u104 104) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z257,(R (R Z4464 u32 32) u96 96),Z257,Z257⟩,⟨Z1118,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1118,Z1118⟩,⟨(R Z2161 u46 46),Z6764,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3094⟩,⟨⟨(R u91 Z525 91),Z4726,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u90 (R Z1337 u89 89) 90),(R (R Z5619 u32 32) u96 96),(R u90 (R Z1337 u89 89) 90),(R u90 (R Z1337 u89 89) 90)⟩,⟨Z2454,Z7042,Z2454,Z2454⟩,Z3441⟩,⟨⟨(R u47 Z718 47),(R Z4894 u78 78),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u65 Z1694 65),(R Z5716 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2705,(R (R Z7319 u64 64) u128 128),Z2705,Z2705⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4137 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),Z5147,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1959,Z6214,Z1959,Z1959⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R Z7811 u64 64) u128 128),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z327,Z4517,Z327,Z327⟩,⟨Z1155,Z5533,Z1155,Z1155⟩,⟨Z2242,(R (R Z6828 u64 64) u128 128),Z2242,Z2242⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u4 Z566 4),(R Z4775 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R (R Z5642 u32 32) u96 96),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7087,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3501⟩,⟨⟨Z745,(R (R (R Z4981 u32 32) u96 96) u106 106),Z745,Z745⟩,⟨(R Z1762 u106 106),Z5749,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2729 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4386,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),Z5232,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2016,Z6450,Z2016,Z2016⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z353 4),(R Z4563 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1182,Z5576,Z1182,Z1182⟩,⟨Z2287,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2287,Z2287⟩,Z3317⟩,⟨⟨Z639,(R Z4838 u78 78),Z639,Z639⟩,⟨(R (R Z1498 u89 89) u125 125),Z5659,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2634,(R (R Z7166 u64 64) u128 128),Z2634,Z2634⟩,Z3589⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5003,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1808,(R Z5787 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2754 53),(R (R Z7530 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3935 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u90 Z901 90),Z5048,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u68 Z1859 68),Z5861,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2805,(R (R Z7681 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4446 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1098,Z5265,Z1098,Z1098⟩,⟨(R u57 Z2093 57),Z6736,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3002 57)⟩,⟨⟨Z440,Z4690,Z440,Z440⟩,⟨(R (R Z1256 u26 26) u27 27),(R (R Z5605 u32 32) u96 96),(R (R Z1256 u26 26) u27 27),(R (R Z1256 u26 26) u27 27)⟩,⟨(R u47 Z2407 47),(R (R Z7000 u64 64) u128 128),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3388⟩,⟨⟨Z706,(R Z4871 u78 78),Z706,Z706⟩,⟨Z1593,Z5698,Z1593,Z1593⟩,⟨Z2680,(R (R Z7277 u64 64) u128 128),Z2680,Z2680⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4080,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z966,(R (R Z5116 u32 32) u96 96),Z966,Z966⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z6026 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2843 117),(R Z7772 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4468 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1124,(R (R Z5516 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u47 Z2196 47),(R Z6773 u104 104),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u91 Z538 91),(R (R Z4741 u78 78) u106 106),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1373 91),(R (R Z5623 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2472,Z7057,Z2472,Z2472⟩,Z3469⟩,⟨⟨Z722,(R Z4900 u78 78),Z722,Z722⟩,⟨Z1706,Z5724,Z1706,Z1706⟩,⟨Z2710,(R Z7358 u46 46),Z2710,Z2710⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4166,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),Z5179,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1972 u104 104),(R Z6278 u46 46),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R (R Z7822 u64 64) u104 104) u128 128),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z332,Z4526,Z332,Z332⟩,⟨Z1162,Z5540,Z1162,Z1162⟩,⟨Z2248,(R (R Z6847 u64 64) u128 128),Z2248,Z2248⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u68 Z581 68),(R Z4815 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1430 91),(R (R Z5646 u32 32) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2581,Z7132,Z2581,Z2581⟩,Z3531⟩,⟨⟨(R Z755 u111 111),(R (R Z4986 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1771,(R Z5757 u106 106),Z1771,Z1771⟩,⟨(R u117 Z2737 117),Z7453,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4422 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z6566 u64 64) u128 128),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R (R (R u121 (R Z2945 u89 89) 121) u123 123) u125 125)⟩,⟨⟨(R u68 Z371 68),Z4594,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1195,(R (R Z5587 u32 32) u96 96),Z1195,Z1195⟩,⟨(R Z2292 u106 106),Z6907,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3333⟩,⟨⟨(R u109 Z645 109),(R Z4843 u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1509,(R Z5663 u106 106),Z1509,Z1509⟩,⟨Z2646,Z7176,Z2646,Z2646⟩,Z3595⟩,⟨⟨(R Z809 u96 96),Z5008,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1816,Z5803,Z1816,Z1816⟩,⟨(R u53 Z2758 53),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u27 27),Z5053,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1874 53),Z5866,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2809 53),(R (R Z7711 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z225,(R (R Z4453 u32 32) u96 96),Z225,Z225⟩,⟨Z1104,Z5284,Z1104,Z1104⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6742 u104 104),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3052⟩,⟨⟨(R Z464 u26 26),Z4699,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u90 Z1328 90),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u47 Z2411 47),(R (R Z7015 u64 64) u128 128),(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3415⟩,⟨⟨Z710,(R Z4875 u78 78),Z710,Z710⟩,⟨(R u91 Z1597 91),Z5702,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2691,(R (R Z7292 u64 64) u128 128),Z2691,Z2691⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4094,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5121 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,(R (R Z6098 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u117 Z2847 117),(R (R Z7790 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z301,Z4492,Z301,Z301⟩,⟨Z1128,(R (R Z5520 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2219,Z6783,Z2219,Z2219⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z551 4),(R Z4748 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R Z5634 u32 32) u96 96),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R (R Z2502 u104 104) u111 111),(R (R Z7067 u64 64) u128 128),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3475⟩,⟨⟨Z732,(R (R Z4908 u32 32) u96 96),Z732,Z732⟩,⟨Z1729,Z5738,Z1729,Z1729⟩,⟨Z2716,(R (R (R Z7387 u64 64) u104 104) u128 128),Z2716,Z2716⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4211,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),Z5189,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1976 u104 104),Z6310,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2918 57),(R (R Z7832 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4535,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1174,(R Z5550 u106 106),Z1174,Z1174⟩,⟨Z2258,Z6856,Z2258,Z2258⟩,Z3211⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1469,(R (R Z5650 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2602,(R Z7139 u104 104),Z2602,Z2602⟩,Z3550⟩,⟨⟨Z762,(R (R Z4990 u32 32) u96 96),Z762,Z762⟩,⟨Z1788,(R Z5776 u106 106),Z1788,Z1788⟩,⟨(R u117 Z2742 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),(R (R Z5243 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2034,(R Z6630 u104 104),Z2034,Z2034⟩,(R u57 Z2949 57)⟩,⟨⟨Z387,Z4600,Z387,Z387⟩,⟨Z1212,(R (R Z5592 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u109 Z2328 109),Z6917,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3352⟩,⟨⟨Z655,(R Z4847 u78 78),Z655,Z655⟩,⟨(R u90 Z1533 90),Z5675,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2661 u123 123),Z7191,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3632⟩,⟨⟨(R u1 Z819 1),Z5022,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1825 4),Z5810,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2762 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4031 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z945 91),Z5062,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u53 Z1887 53),Z5871,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2819 53),(R (R Z7732 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z248,(R (R Z4459 u32 32) u96 96),Z248,Z248⟩,⟨Z1114,Z5307,Z1114,Z1114⟩,⟨Z2151,Z6749,Z2151,Z2151⟩,(R Z3075 u64 64)⟩,⟨⟨Z515,Z4709,Z515,Z515⟩,⟨(R u90 Z1333 90),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u47 Z2421 47),(R (R Z7030 u64 64) u128 128),(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3425⟩,⟨⟨(R u47 Z714 47),(R Z4889 u78 78),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1659,(R Z5708 u106 106),Z1659,Z1659⟩,⟨Z2700,Z7302,Z2700,Z2700⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4110,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5125 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1949 u46 46),(R (R Z6166 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2880 u64 64),(R (R Z7802 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z306,Z4504,Z306,Z306⟩,⟨Z1137,Z5527,Z1137,Z1137⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z6792 u64 64) u128 128),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z560 4),(R Z4757 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,(R (R Z5638 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7076 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3495⟩,⟨⟨Z737,(R (R Z4966 u32 32) u96 96),Z737,Z737⟩,⟨Z1744,Z5744,Z1744,Z1744⟩,⟨(R u53 Z2722 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4369 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),(R Z5225 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,(R (R Z6346 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u57 Z2925 57),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4549,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1178,Z5558,Z1178,Z1178⟩,⟨Z2274,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2274,Z2274⟩,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z602,(R (R (R Z4834 u32 32) u78 78) u96 96),Z602,Z602⟩,⟨Z1476,Z5654,Z1476,Z1476⟩,⟨Z2610,(R Z7154 u46 46),Z2610,Z2610⟩,Z3582⟩,⟨⟨(R Z783 u32 32),Z4997,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1797,(R Z5781 u106 106),Z1797,Z1797⟩,⟨(R u117 Z2748 117),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4434 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1077,Z5247,Z1077,Z1077⟩,⟨Z2044,Z6682,Z2044,Z2044⟩,(R u121 Z2973 121)⟩,⟨⟨(R u1 Z398 1),Z4610,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R (R Z5596 u32 32) u96 96),Z1224,Z1224⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6942 u46 46),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3359⟩,⟨⟨Z663,(R Z4853 u78 78),Z663,Z663⟩,⟨Z1553,Z5679,Z1553,Z1553⟩,⟨Z2668,Z7200,Z2668,Z2668⟩,Z3639⟩,⟨⟨(R Z859 u89 89),Z5026,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u4 Z1833 4),Z5838,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2782 117),Z7641,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z895 90),Z5041,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u68 Z1848 68),Z5856,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2787 117),Z7671,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4443 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1088,Z5257,Z1088,Z1088⟩,⟨Z2083,Z6732,Z2083,Z2083⟩,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨(R u65 Z428 65),Z4663,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1234 u96 96),(R (R Z5602 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2388,(R Z6976 u104 104),Z2388,Z2388⟩,Z3384⟩,⟨⟨(R Z676 u46 46),(R (R Z4863 u78 78) u106 106),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u91 Z1590 91),Z5694,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2677,(R Z7261 u46 46),Z2677,Z2677⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4071 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,Z5109,Z956,Z956⟩,⟨(R u117 Z1909 117),Z5990,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2834 117),(R (R Z7762 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z264,(R (R Z4465 u32 32) u96 96),Z264,Z264⟩,⟨Z1119,(R (R Z5512 u32 32) u96 96),Z1119,Z1119⟩,⟨(R Z2162 u46 46),Z6767,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3098⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u90 (R Z1338 u89 89) 90),(R (R Z5620 u32 32) u96 96),(R u90 (R Z1338 u89 89) 90),(R u90 (R Z1338 u89 89) 90)⟩,⟨(R u47 Z2459 47),(R (R Z7052 u64 64) u128 128),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3446⟩,⟨⟨Z719,(R Z4895 u78 78),Z719,Z719⟩,⟨(R u65 Z1698 65),Z5718,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2706,(R (R Z7331 u64 64) u128 128),Z2706,Z2706⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4138 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5153 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1967,Z6226,Z1967,Z1967⟩,⟨(R Z2907 u128 128),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z328,Z4518,Z328,Z328⟩,⟨Z1158,Z5536,Z1158,Z1158⟩,⟨Z2243,(R (R Z6838 u64 64) u128 128),Z2243,Z2243⟩,Z3203⟩,⟨⟨(R u68 Z574 68),(R Z4778 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R (R Z5643 u32 32) u96 96),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7091 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3505⟩,⟨⟨Z748,(R (R Z4982 u32 32) u96 96),Z748,Z748⟩,⟨(R Z1763 u106 106),Z5751,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2732 53),Z7448,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4410,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1053 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z6490 u64 64) u128 128),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z361 68),(R Z4579 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1186,Z5581,Z1186,Z1186⟩,⟨(R Z2289 u106 106),(R (R Z6883 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3319⟩,⟨⟨(R u109 Z640 109),(R (R Z4839 u78 78) u106 106),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5660,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2635,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2635,Z2635⟩,Z3591⟩,⟨⟨(R Z806 u78 78),Z5005,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1813,(R Z5788 u106 106),Z1813,Z1813⟩,⟨(R u53 Z2755 53),(R (R Z7538 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3939,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z908 90),Z5049,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u68 Z1860 68),Z5862,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2806,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4448 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1100,Z5267,Z1100,Z1100⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6737,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u57 Z3010 57)⟩,⟨⟨Z453,Z4692,Z453,Z453⟩,⟨(R u90 Z1325 90),(R (R Z5606 u32 32) u96 96),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u47 Z2408 47),(R Z7005 u46 46),(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3390⟩,⟨⟨Z707,(R Z4872 u78 78),Z707,Z707⟩,⟨Z1594,Z5699,Z1594,Z1594⟩,⟨Z2681,(R (R (R Z7282 u64 64) u104 104) u128 128),Z2681,Z2681⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4082 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R (R (R Z5117 u32 32) u96 96) u106 106),Z970,Z970⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6034,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2844 117),(R (R Z7775 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4470,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1125,(R (R Z5517 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u47 Z2207 47),(R Z6775 u46 46),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R Z3102 u123 123)⟩,⟨⟨Z541,(R Z4742 u78 78),Z541,Z541⟩,⟨(R u91 Z1375 91),(R (R Z5624 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7058,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3470⟩,⟨⟨(R u47 Z723 47),(R Z4901 u78 78),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨Z2713,(R (R Z7361 u64 64) u128 128),Z2713,Z2713⟩,Z3750⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4186,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),Z5184,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1973 u104 104),Z6286,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2911 u104 104) u128 128),(R (R Z7826 u64 64) u128 128),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z333,Z4528,Z333,Z333⟩,⟨Z1163,Z5541,Z1163,Z1163⟩,⟨Z2252,Z6848,Z2252,Z2252⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,(R (R Z5647 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2582,(R Z7133 u46 46),Z2582,Z2582⟩,Z3534⟩,⟨⟨(R Z756 u111 111),(R (R Z4987 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1773,(R Z5758 u106 106),Z1773,Z1773⟩,⟨(R u117 Z2738 117),(R Z7455 u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4425 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),(R (R Z5240 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2029 u111 111),(R (R Z6598 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z2946⟩,⟨⟨(R u68 Z372 68),Z4595,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2293,Z6910,Z2293,Z2293⟩,Z3337⟩,⟨⟨(R Z646 u78 78),(R Z4844 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1510,(R Z5665 u106 106),Z1510,Z1510⟩,⟨Z2649,(R Z7182 u104 104),Z2649,Z2649⟩,Z3596⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5009,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1817,Z5804,Z1817,Z1817⟩,⟨(R u53 Z2759 53),(R (R Z7566 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4007 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z5055,Z940,Z940⟩,⟨(R u53 Z1877 53),Z5867,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2810 53),(R (R (R Z7722 u64 64) u104 104) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z228,(R (R Z4454 u32 32) u96 96),Z228,Z228⟩,⟨Z1105,Z5295,Z1105,Z1105⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6744 u46 46),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3072⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4700,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u90 Z1330 90),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u47 Z2418 47),(R Z7016 u104 104),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3418⟩,⟨⟨Z711,(R Z4883 u78 78),Z711,Z711⟩,⟨(R u91 Z1598 91),Z5704,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2693,Z7295,Z2693,Z2693⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4098,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5122 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u46 46),Z6106,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2848 117),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z302,Z4494,Z302,Z302⟩,⟨Z1129,Z5521,Z1129,Z1129⟩,⟨Z2224,(R Z6787 u104 104),Z2224,Z2224⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z554 4),(R Z4749 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R Z5635 u32 32) u96 96),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R (R Z2503 u111 111) u128 128),Z7070,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3488⟩,⟨⟨Z733,(R (R Z4924 u32 32) u96 96),Z733,Z733⟩,⟨Z1734,Z5739,Z1734,Z1734⟩,⟨Z2717,(R Z7388 u46 46),Z2717,Z2717⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4219,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),Z5191,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1977,Z6322,Z1977,Z1977⟩,⟨(R u57 Z2920 57),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4538,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1175,Z5553,Z1175,Z1175⟩,⟨Z2264,(R Z6859 u46 46),Z2264,Z2264⟩,(R u47 Z3230 47)⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1470,(R (R Z5651 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2607,(R (R Z7144 u64 64) u128 128),Z2607,Z2607⟩,Z3553⟩,⟨⟨(R Z779 u32 32),Z4993,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1789,(R Z5778 u106 106),Z1789,Z1789⟩,⟨(R u117 Z2744 117),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),(R (R Z5244 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2038,Z6634,Z2038,Z2038⟩,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z389 1),Z4602,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1215,(R (R Z5593 u32 32) u96 96),Z1215,Z1215⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z6931 u64 64) u128 128),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3353⟩,⟨⟨Z657,(R Z4848 u78 78),Z657,Z657⟩,⟨Z1535,Z5676,Z1535,Z1535⟩,⟨(R Z2665 u123 123),(R Z7196 u104 104),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3633⟩,⟨⟨(R u65 Z840 65),Z5023,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),Z5811,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2763 53),Z7586,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4046 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z948 91),Z5064,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1900 117),Z5872,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2820 53),(R (R Z7740 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z249,(R (R Z4461 u32 32) u96 96),Z249,Z249⟩,⟨Z1115,Z5309,Z1115,Z1115⟩,⟨(R Z2157 u46 46),Z6755,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3076⟩,⟨⟨(R Z517 u27 27),Z4711,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u90 Z1334 90),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u47 (R Z2422 u45 45) 47),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u47 (R Z2422 u45 45) 47),(R u47 (R Z2422 u45 45) 47)⟩,Z3427⟩,⟨⟨(R u47 Z715 47),(R Z4890 u78 78),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u1 Z1663 1),(R Z5710 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2701,(R Z7303 u46 46),Z2701,Z2701⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4114,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5126 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1950 u46 46),Z6170,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2881 u64 64),(R Z7806 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z316,Z4510,Z316,Z316⟩,⟨Z1146,Z5529,Z1146,Z1146⟩,⟨(R Z2239 u123 123),(R (R Z6805 u64 64) u128 128),(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u4 Z561 4),(R Z4762 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R Z5639 u32 32) u96 96),(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7077,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3496⟩,⟨⟨Z739,Z4976,Z739,Z739⟩,⟨Z1750,Z5746,Z1750,Z1750⟩,⟨(R u53 Z2724 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4370 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),Z5226,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u47 Z1986 47),Z6354,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2926 57),(R (R Z7848 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4550,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1179,Z5569,Z1179,Z1179⟩,⟨Z2276,(R Z6874 u46 46),Z2276,Z2276⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4835 u32 32) u78 78) u96 96),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1487,Z5656,Z1487,Z1487⟩,⟨Z2611,(R (R Z7157 u64 64) u128 128),Z2611,Z2611⟩,Z3583⟩,⟨⟨(R Z784 u32 32),Z4998,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1802,(R Z5782 u106 106),Z1802,Z1802⟩,⟨(R u117 Z2751 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4435 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1079,Z5249,Z1079,Z1079⟩,⟨Z2046,(R (R Z6686 u64 64) u128 128),Z2046,Z2046⟩,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z415 65),Z4612,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u96 96),(R (R Z5597 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z6945 u64 64) u128 128),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3373⟩,⟨⟨Z664,(R Z4855 u78 78),Z664,Z664⟩,⟨Z1567,Z5687,Z1567,Z1567⟩,⟨Z2671,(R (R Z7201 u64 64) u128 128),Z2671,Z2671⟩,Z3641⟩,⟨⟨Z864,Z5028,Z864,Z864⟩,⟨(R u4 Z1834 4),Z5839,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2783 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27850 ok27850)
