import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s20361 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 7600869300864496861228) (lf 155659) (lf 155659)) (node (lf 131953275011240) (lf 6493893502061884063756) (lf 131953275011240) (lf 131953275011240)) (lf 1728595) (lf 1153061709118619886)) (node (node (lf 5436219409) (lf 139654889193596) (lf 5436219409) (lf 5436219409)) (node (lf 3825655861) (lf 1153022670011826202) (lf 3825655861) (lf 3825655861)) (lf 1576329145188270158) (lf 3260711)) (node (node (lf 1270064574753816586) (lf 9372026965513663807564) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4094042145) (lf 140749837140024) (lf 4094042145) (lf 4094042145)) (lf 1941707) (lf 3359079)) (node (node (lf 100616656707747) (lf 124805307940896) (lf 100616656707747) (lf 100616656707747)) (lf 13893214411) (lf 2023669) (lf 102266661453876))) (node (node (node (lf 598057) (lf 9371864818334892130348) (lf 598057) (lf 598057)) (node (lf 12282388627) (lf 127552744816652) (lf 12282388627) (lf 12282388627)) (lf 1531274456747098180) (lf 3514795)) (node (node (lf 10134659219) (lf 8855355988668131672116) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 1044942876427452448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1892579) (lf 3391803)) (node (node (lf 12684894357) (lf 9372081028500401651824) (lf 12684894357) (lf 12684894357)) (node (lf 1613893) (lf 936853182406590526) (lf 1613893) (lf 1613893)) (lf 7315693613) (lf 3252619)) (node (node (lf 11879653543) (lf 1022435874480783408) (lf 11879653543) (lf 11879653543)) (lf 100344827939109294114947140) (lf 2023543) (lf 139650191573046))) (node (node (node (lf 10403045515) (lf 117659958689846) (lf 10403045515) (lf 10403045515)) (node (lf 101716973625493) (lf 7305766415188206534670) (lf 101716973625493) (lf 101716973625493)) (lf 1108004270019068054) (lf 3211535)) (node (node (lf 10256777044238889312274) (lf 8043699250522946633782) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 68723570860077) (lf 1153022671488221232) (lf 68723570860077) (lf 68723570860077)) (lf 13208400242012121219142) (lf 3227975)) (node (node (lf 3422904355) (lf 124804099964942) (lf 3422904355) (lf 3422904355)) (node (lf 12027736550504854511682) (lf 17181769820) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7584211023) (lf 3359103)) (node (node (lf 12550774955) (lf 891816086956720188) (lf 12550774955) (lf 12550774955)) (lf 52232238784527) (lf 25233899608) (lf 139651667968076))) (node (node (node (lf 1216014781417381898) (lf 138552156323916) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 105015777091763) (lf 1044949472692011028) (lf 105015777091763) (lf 105015777091763)) (lf 104576584816600607743361050) (lf 3162395)) (node (node (lf 5972893717) (lf 8855419042361449857082) (lf 5972893717) (lf 5972893717)) (node (lf 1564735) (lf 846777891189915704) (lf 1564735) (lf 1564735)) (lf 8855486620552901755048) (lf 3440987)) (node (node (lf 125905692565667) (lf 127558583762966) (lf 125905692565667) (lf 125905692565667)) (lf 5973352521) (lf 141303419363537) (lf 131952938975276)) (node (node (lf 130304007577741) (lf 1022431477910601798) (lf 130304007577741) (lf 130304007577741)) (lf 62127843418129) (lf 14020088513050138345532) (lf 139652607492186)))) (node (node (node (node (lf 1161964990027153418) (lf 9371756731943835041836) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 1466419) (lf 675616916227932172) (lf 1466419) (lf 1466419)) (lf 14698602707) (lf 1148555360443678910)) (node (node (lf 14026940559) (lf 8043600170231632674868) (lf 14026940559) (lf 14026940559)) (node (lf 466969) (lf 1153012774809681952) (lf 466969) (lf 466969)) (lf 17248690337) (lf 3375405)) (node (node (lf 14698111123) (lf 9298239990318203011150) (lf 14698111123) (lf 14698111123)) (node (lf 1441185969645944864) (lf 855787289467928636) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 1958059) (lf 3359083)) (node (node (lf 126455112851618) (lf 846766896543399972) (lf 126455112851618) (lf 126455112851618)) (lf 13893198019) (lf 2023651) (lf 119858847760436))) (node (node (node (lf 1646737) (lf 8486484153190006341676) (lf 1646737) (lf 1646737)) (node (lf 33538930286629) (lf 675618015739559950) (lf 33538930286629) (lf 33538930286629)) (lf 52232775721031) (lf 3211529)) (node (node (lf 14161207443) (lf 8855364995867386429492) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 1153024869706203172) (lf 105015911276699) (lf 105015911276699)) (lf 1603340847750594628) (lf 3350935)) (node (node (lf 87971266199692) (lf 1022418279878557708) (lf 87971266199692) (lf 87971266199692)) (node (lf 125907840311491) (lf 140750642462788) (lf 125907840311491) (lf 125907840311491)) (lf 16980517101) (lf 3449251)) (node (node (lf 12416524453) (lf 140754334122032) (lf 12416524453) (lf 12416524453)) (lf 130306155323589) (lf 974903) (lf 119859250413626))) (node (node (node (lf 7453250302387237781643) (lf 131953610063926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 1044943974731137038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 729175) (lf 3326223)) (node (node (lf 118209782145171) (lf 7600977394952135344186) (lf 118209782145171) (lf 118209782145171)) (node (lf 68723570810925) (lf 855780692398161968) (lf 68723570810925) (lf 68723570810925)) (lf 135805324288167) (lf 3457357)) (node (node (lf 12013854883) (lf 1022413882368851988) (lf 12013854883) (lf 12013854883)) (lf 127008023109831) (lf 16175194343) (lf 3473791)) (node (node (lf 1417261) (lf 124807186972732) (lf 1417261) (lf 1417261)) (lf 131405666967751) (lf 1024123) (lf 126457662455886))) (node (node (node (lf 13825605775) (lf 126457662455886) (lf 13825605775) (lf 13825605775)) (node (lf 135802505339063) (lf 1153012774138593302) (lf 135802505339063) (lf 135802505339063)) (lf 1126020317460381850) (lf 3178785)) (node (node (lf 10268893333) (lf 9298239979323086733370) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705591) (lf 855785090444673080) (lf 69823216705591) (lf 69823216705591)) (lf 909421) (lf 3162463)) (node (node (lf 125906229469349) (lf 846761398985261082) (lf 125906229469349) (lf 125906229469349)) (lf 15638012103) (lf 132506789224625) (lf 1490998)) (node (node (lf 8707709976289488486564) (lf 124808529166416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027448525) (lf 1153060609606975676) (lf 138554572243056)))) (node (node (node (node (lf 1335443) (lf 7527109346167288709164) (lf 1335443) (lf 1335443)) (node (lf 3959840803) (lf 1153022669072302092) (lf 3959840803) (lf 3959840803)) (lf 14698569875) (lf 17249050865)) (node (node (lf 11879587985) (lf 7600896326860307644468) (lf 11879587985) (lf 11879587985)) (node (lf 101717040857256) (lf 828750298540867616) (lf 101717040857256) (lf 101717040857256)) (lf 17181573280) (lf 3277107)) (node (node (lf 981886983751221386) (lf 9372081014206750490710) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 1153035866433257532) (lf 4765294659) (lf 4765294659)) (lf 9224444023323630321834) (lf 3408241)) (node (node (lf 1384489) (lf 846767996055027750) (lf 1384489) (lf 1384489)) (lf 14698504331) (lf 1859795) (lf 138550545711156))) (node (node (node (lf 109962438312080) (lf 100067638165556) (lf 109962438312080) (lf 109962438312080)) (node (lf 11363464596172608782372) (lf 1153012773601722382) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 103367511432038939215151174) (lf 3326217)) (node (node (lf 1243022086067363858) (lf 8855419039062914973748) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 9224218816401005428890) (lf 1153024869840420902) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 130307766132933) (lf 3547567)) (node (node (lf 103364831641740) (lf 124803965747212) (lf 103364831641740) (lf 103364831641740)) (node (lf 125358017388738) (lf 140750776664134) (lf 125358017388738) (lf 125358017388738)) (lf 15906676941) (lf 3219847)) (node (node (lf 15637881001) (lf 1022431476971077688) (lf 15637881001) (lf 15637881001)) (lf 1062963875027697804) (lf 7986798679) (lf 139650460008506))) (node (node (node (lf 9887797121270329483274) (lf 119859250413626) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 9002857885867424645268) (lf 1153035863346249742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14564384921) (lf 3277077)) (node (node (lf 117659959230615) (lf 9371864826031473524794) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685107373) (lf 7969876242132420296752) (lf 12685107373) (lf 12685107373)) (lf 9076843046387410583718) (lf 3244369)) (node (node (lf 55528894341157) (lf 1022424877485293588) (lf 55528894341157) (lf 55528894341157)) (lf 1035945575865450695) (lf 16040911055) (lf 98967589650476)) (node (node (lf 33538124849165) (lf 140754334220348) (lf 33538124849165) (lf 33538124849165)) (lf 936862535504150670) (lf 2072827) (lf 119861129461846))) (node (node (node (lf 2214731791) (lf 125358956118106) (lf 2214731791) (lf 2214731791)) (node (lf 100617327796375) (lf 828744801116946454) (lf 100617327796375) (lf 100617327796375)) (lf 8389369933) (lf 3326241)) (node (node (lf 10805780629) (lf 8486430127586663841868) (lf 10805780629) (lf 10805780629)) (node (lf 17047216310) (lf 7674737348549831868472) (lf 17047216310) (lf 17047216310)) (lf 892971) (lf 3342687)) (node (node (lf 1026919682362613922) (lf 1022413883174158368) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 14564335817) (lf 9445818464107209818288) (lf 1753174)) (node (node (lf 8707709976289488437388) (lf 127558584303704) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14027448465) (lf 69826438225983) (lf 117659287601196)))) (node (node (node (node (lf 204817) (lf 9371783753541599313964) (lf 204817) (lf 204817)) (node (lf 12148170915) (lf 1153035863212032012) (lf 12148170915) (lf 12148170915)) (lf 6241853509) (lf 3227907)) (node (node (lf 1543675923) (lf 7600977391653600460852) (lf 1543675923) (lf 1543675923)) (node (lf 101716906541208) (lf 1044938478380875808) (lf 101716906541208) (lf 101716906541208)) (lf 843875) (lf 3522869)) (node (node (lf 10403094669) (lf 9372026973210245202010) (lf 10403094669) (lf 10403094669)) (node (lf 14161584323) (lf 140750105591868) (lf 14161584323) (lf 14161584323)) (lf 7584194637) (lf 3359091)) (node (node (lf 3288670245) (lf 1022420481317765168) (lf 3288670245) (lf 3288670245)) (lf 51132727140421) (lf 16980549861) (lf 117659958689846))) (node (node (node (lf 1812062219) (lf 125356405981236) (lf 1812062219) (lf 1812062219)) (node (lf 101716973740181) (lf 7674674275065304383502) (lf 101716973740181) (lf 101716973740181)) (lf 135804250415255) (lf 3260685)) (node (node (lf 98966248267922) (lf 9372026952319524274228) (lf 98966248267922) (lf 98966248267922)) (node (lf 4094124077) (lf 7674674293757002055728) (lf 4094124077) (lf 4094124077)) (lf 9003074085041039229124) (lf 3227973)) (node (node (lf 1319057) (lf 846754801915494414) (lf 1319057) (lf 1319057)) (node (lf 56630687948871) (lf 140751447752784) (lf 56630687948871) (lf 56630687948871)) (lf 15906480301) (lf 3441021)) (node (node (lf 3959775267) (lf 140749837393976) (lf 3959775267) (lf 3959775267)) (lf 44535523139655) (lf 16577781975) (lf 125358016593996))) (node (node (node (lf 13758734477) (lf 113263388508236) (lf 13758734477) (lf 13758734477)) (node (lf 31339772698647) (lf 140753058775054) (lf 31339772698647) (lf 31339772698647)) (lf 52233044189211) (lf 3211543)) (node (node (lf 3825410071) (lf 8486466146488078221370) (lf 3825410071) (lf 3825410071)) (node (lf 139100905971885) (lf 1153040263674527792) (lf 139100905971885) (lf 139100905971885)) (lf 132506789388489) (lf 3490133)) (node (node (lf 95119098552483) (lf 1022418280549646358) (lf 95119098552483) (lf 95119098552483)) (lf 5436416071) (lf 1657386792662171728) (lf 113261241024556)) (node (node (lf 97318390292621) (lf 124807723843652) (lf 97318390292621) (lf 97318390292621)) (lf 1071970524325265550) (lf 2072701) (lf 139652339056726))) (node (node (node (lf 3288473613) (lf 139652607492186) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 891795195900248086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 69825364451407) (lf 3309861)) (node (node (lf 14563942553) (lf 9371927886321861476428) (lf 14563942553) (lf 14563942553)) (node (lf 4228325409) (lf 936849883871707192) (lf 4228325409) (lf 4228325409)) (lf 811051) (lf 3424613)) (node (node (lf 56628540153895) (lf 1022424878290599968) (lf 56628540153895) (lf 56628540153895)) (lf 5302231115) (lf 974931) (lf 1966192)) (node (node (lf 7583703057) (lf 15571116126) (lf 7583703057) (lf 7583703057)) (lf 14027432081) (lf 14093884496544365527102) (lf 138550008840236))))) (node (node (node (node (node (lf 286731) (lf 8043591158634331406380) (lf 286731) (lf 286731)) (node (lf 131953275011216) (lf 639588119208902668) (lf 131953275011216) (lf 131953275011216)) (lf 712787) (lf 9445881521099734106302)) (node (node (lf 9731956877) (lf 6863008549512073887796) (lf 9731956877) (lf 9731956877)) (node (lf 466999) (lf 1153024869035114522) (lf 466999) (lf 466999)) (lf 17248755921) (lf 3309863)) (node (node (lf 1270064576834265106) (lf 9372081008709192351820) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 3825606689) (lf 127555697623096) (lf 3825606689) (lf 3825606689)) (lf 1941675) (lf 3408231)) (node (node (lf 127005875314855) (lf 127558583844896) (lf 127005875314855) (lf 127005875314855)) (lf 13758980291) (lf 2007267) (lf 112162266251316))) (node (node (node (lf 1188989886728962064) (lf 8043708252224643252268) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 12550824099) (lf 140746884349964) (lf 12550824099) (lf 12550824099)) (lf 1531274456747098132) (lf 3547567)) (node (node (lf 10403094675) (lf 9371864822732938641460) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 1044953871543894048) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1859779) (lf 3440955)) (node (node (lf 12684894349) (lf 138001326563388) (lf 12684894349) (lf 12684894349)) (node (lf 6778593349) (lf 140753059168318) (lf 6778593349) (lf 6778593349)) (lf 8389501005) (lf 3375481)) (node (node (lf 12416524455) (lf 124806381666352) (lf 12416524455) (lf 12416524455)) (lf 100344827939109294114947084) (lf 1040503) (lf 112162668904506))) (node (node (node (lf 11476787339) (lf 119858981978166) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025317) (lf 7674701296663068655630) (lf 134702591025317) (lf 134702591025317)) (lf 1108004270018969750) (lf 3244303)) (node (node (lf 1252047979033067543) (lf 9371864823832450269238) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074925) (lf 846773493277622320) (lf 4094074925) (lf 4094074925)) (lf 13208400242012121219110) (lf 3260743)) (node (node (lf 11208532131) (lf 127558583697422) (lf 11208532131) (lf 11208532131)) (lf 118211393167559) (lf 8523735143) (lf 3383707)) (node (node (lf 11611234443) (lf 936852083230507068) (lf 11611234443) (lf 11611234443)) (lf 52232104501263) (lf 25233899576) (lf 117661569302606))) (node (node (node (lf 9664848010) (lf 139651667968076) (lf 9664848010) (lf 9664848010)) (node (lf 101717107957911) (lf 140747421220884) (lf 101717107957911) (lf 101717107957911)) (lf 137453652033738) (lf 3195163)) (node (node (lf 3825475609) (lf 9371927876426256826426) (lf 3825475609) (lf 3825475609)) (node (lf 4228341815) (lf 846777891324133432) (lf 4228341815) (lf 4228341815)) (lf 1049465172316979368) (lf 3473755)) (node (node (lf 125906229436579) (lf 1022405086678351898) (lf 125906229436579) (lf 125906229436579)) (lf 13490512069) (lf 141303419347153) (lf 138550008840236)) (node (node (lf 103915460010125) (lf 124807858077766) (lf 103915460010125) (lf 103915460010125)) (lf 12396576851988690042896) (lf 14020088513050138345532) (lf 139653278580836)))) (node (node (node (node (lf 1204363) (lf 7527091331768779194412) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 6493974566855176880140) (lf 3691421747) (lf 3691421747)) (lf 14430134467) (lf 141304359002353)) (node (node (lf 10805715085) (lf 9297978767246163886132) (lf 10805715085) (lf 10805715085)) (node (lf 101717107974313) (lf 792721501521838112) (lf 101717107974313) (lf 101717107974313)) (lf 17181638864) (lf 3440941)) (node (node (lf 12550627467) (lf 9372026966613175435342) (lf 12550627467) (lf 12550627467)) (node (lf 1441185969377509408) (lf 1153025970828460092) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 1859787) (lf 3457387)) (node (node (lf 1035927981128999074) (lf 1022420480512458788) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 14698537163) (lf 2023635) (lf 125356405981236))) (node (node (node (lf 1384601) (lf 8855419034664868462636) (lf 1384601) (lf 1384601)) (node (lf 33538930286613) (lf 1153003977508569102) (lf 33538930286613) (lf 33538930286613)) (lf 52232775720983) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 9298086853637220974644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 882795693092667428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1603340847750594596) (lf 3375425)) (node (node (lf 103364831690900) (lf 846753702403866636) (lf 103364831690900) (lf 103364831690900)) (node (lf 112163609419970) (lf 140753059217476) (lf 112163609419970) (lf 112163609419970)) (lf 16175177933) (lf 3473785)) (node (node (lf 15637749925) (lf 846777891659677752) (lf 15637749925) (lf 15637749925)) (lf 114912724033677) (lf 8523800679) (lf 125356808634426))) (node (node (node (lf 1155085) (lf 112162668904506) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1153030365788028942) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 729161) (lf 3178773)) (node (node (lf 100065759912082) (lf 8043699252721969889338) (lf 100065759912082) (lf 100065759912082)) (node (lf 103916399665325) (lf 1044939578966261808) (lf 103916399665325) (lf 103916399665325)) (lf 128108608413863) (lf 3490125)) (node (node (lf 8338730055520019054755) (lf 1022418280415428628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 963883583378350274) (lf 17114734831) (lf 3506559)) (node (node (lf 33538393350181) (lf 103360737558588) (lf 33538393350181) (lf 33538393350181)) (lf 114912858267791) (lf 1040507) (lf 131955220676686))) (node (node (node (lf 13825597578) (lf 131955220676686) (lf 13825597578) (lf 13825597578)) (node (lf 101717107859607) (lf 1153018271696814102) (lf 101717107859607) (lf 101717107859607)) (lf 6241869901) (lf 3211553)) (node (node (lf 10805780631) (lf 9372026955618059157562) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866551) (lf 1044939579503132728) (lf 140200551866551) (lf 140200551866551)) (lf 893027) (lf 3244383)) (node (node (lf 125906229502117) (lf 1022424877887946778) (lf 125906229502117) (lf 125906229502117)) (lf 14027399365) (lf 141303419117745) (lf 1523770)) (node (node (lf 8707655931444491223180) (lf 127558584238160) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 132505178595533) (lf 1153060609606910140) (lf 139654889193596)))) (node (node (node (node (lf 1597587) (lf 7896044227642150830124) (lf 1597587) (lf 1597587)) (node (lf 92484965266054652776169490) (lf 1153024868095590412) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6241853523) (lf 141304291885296)) (node (node (lf 14027071633) (lf 8412553066105004310580) (lf 14027071633) (lf 14027071633)) (node (lf 101717040857240) (lf 828750298675085344) (lf 101717040857240) (lf 101717040857240)) (lf 140751985574048) (lf 3375413)) (node (node (lf 10805797013) (lf 8486529214475047567450) (lf 10805797013) (lf 10805797013)) (node (lf 97322144410151951708749891) (lf 1153040264479834172) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1941613) (lf 3441009)) (node (node (lf 2751782949) (lf 1022424878693253158) (lf 2751782949) (lf 2751782949)) (lf 8043708269824413548682) (lf 1859763) (lf 139650057355316))) (node (node (node (lf 1138699) (lf 102266661453876) (lf 1138699) (lf 1138699)) (node (lf 11363464596172608782356) (lf 6789194530728616263694) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 119311441748167) (lf 3178765)) (node (node (lf 10268876947) (lf 9371927873127721943092) (lf 10268876947) (lf 10268876947)) (node (lf 9224227823600260169882) (lf 1153025969352065062) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 134705812644037) (lf 3490115)) (node (node (lf 1318945) (lf 127558583681036) (lf 1318945) (lf 1318945)) (node (lf 125358017413317) (lf 140750776680518) (lf 125358017413317) (lf 125358017413317)) (lf 15906676909) (lf 3375485)) (node (node (lf 1400875) (lf 124806918537272) (lf 1400875) (lf 1400875)) (lf 1062962225558880396) (lf 17114783975) (lf 113263388508236))) (node (node (node (lf 1207006484530069517) (lf 125356808634426) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1499191) (lf 140747018567694) (lf 1499191) (lf 1499191)) (lf 119311374549144) (lf 3293461)) (node (node (lf 1253401) (lf 8043708259921224646714) (lf 1253401) (lf 1253401)) (node (lf 139100906021037) (lf 1153029268558086192) (lf 139100906021037) (lf 139100906021037)) (lf 9076870067985174806694) (lf 3260753)) (node (node (lf 10773132750418941878306) (lf 124804502618132) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1035945575865442498) (lf 17114718415) (lf 100067101294636)) (node (node (lf 90673421238059478307651620) (lf 1022425980218163268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8781587041621250719886) (lf 2089211) (lf 126458199326806))) (node (node (node (lf 3288473615) (lf 126458467762266) (lf 3288473615) (lf 3288473615)) (node (lf 105015642742935) (lf 1153022669743390742) (lf 105015642742935) (lf 105015642742935)) (lf 1567320846287716428) (lf 3178789)) (node (node (lf 12416393365) (lf 8855365009061525962828) (lf 12416393365) (lf 12416393365)) (node (lf 4228358193) (lf 7969885253729721565240) (lf 4228358193) (lf 4228358193)) (lf 909411) (lf 3514795)) (node (node (lf 1026919682631049378) (lf 1022418281220735008) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 15638077641) (lf 9445818464106941382832) (lf 1785946)) (node (node (lf 1450033) (lf 15571116124) (lf 1450033) (lf 1450033)) (lf 132505178595473) (lf 14093884496544902529118) (lf 119858310889516)))) (node (node (node (node (lf 598033) (lf 7600977387255553949740) (lf 598033) (lf 598033)) (node (lf 12148170899) (lf 972854491634925580) (lf 12148170899) (lf 12148170899)) (lf 6241853461) (lf 3260675)) (node (node (lf 1812111379) (lf 8043699249423435006004) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 1153024869437767712) (lf 1531963) (lf 1531963)) (lf 811075) (lf 3408183)) (node (node (lf 12684845205) (lf 9372081016405773746266) (lf 12684845205) (lf 12684845205)) (node (lf 13624729795) (lf 140753059151932) (lf 13624729795) (lf 13624729795)) (lf 7584194605) (lf 3391859)) (node (node (lf 3825541157) (lf 1022424879364341808) (lf 3825541157) (lf 3825541157)) (lf 44535388872717) (lf 16980549813) (lf 119858981978166))) (node (node (node (lf 2885902347) (lf 102266795671606) (lf 2885902347) (lf 2885902347)) (node (lf 103915996995733) (lf 828740403070435342) (lf 103915996995733) (lf 103915996995733)) (lf 118211661586583) (lf 3293453)) (node (node (lf 1237015) (lf 9372080995515052818484) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 828759094633889840) (lf 8389107771) (lf 8389107771)) (lf 9003074085041039229092) (lf 3293509)) (node (node (lf 2617548835) (lf 1022424877082640398) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512367419458) (lf 140751447769168) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 1957999) (lf 3473789)) (node (node (lf 3959775243) (lf 855787289937690684) (lf 3959775243) (lf 3959775243)) (lf 52232238784583) (lf 16577781943) (lf 126457528238156))) (node (node (node (lf 918828891648401546) (lf 117661435084876) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34638307581975) (lf 1044923084412551188) (lf 34638307581975) (lf 34638307581975)) (lf 52232909840411) (lf 3227927)) (node (node (lf 5972893719) (lf 9371909862027747311674) (lf 5972893719) (lf 5972893719)) (node (lf 16980091061) (lf 140749300269104) (lf 16980091061) (lf 16980091061)) (lf 132506789388457) (lf 3424599)) (node (node (lf 99517145063587) (lf 846759199962005526) (lf 99517145063587) (lf 99517145063587)) (lf 5973286983) (lf 1657386792662171696) (lf 117659287601196)) (node (node (lf 103915728511141) (lf 124807723860036) (lf 103915728511141) (lf 103915728511141)) (lf 1712209) (lf 1711436586065690716) (lf 126458467762266))) (node (node (node (lf 5435957261) (lf 138553901154406) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 936831192174034966) (lf 1515577) (lf 1515577)) (lf 69825364418639) (lf 3162407)) (node (node (lf 14564139161) (lf 8855464088253328293964) (lf 14564139161) (lf 14564139161)) (node (lf 4228259873) (lf 1153035866164822072) (lf 4228259873) (lf 4228259873)) (lf 109412288176133264657432618) (lf 3457381)) (node (node (lf 1324087979945549858) (lf 1022425977802244128) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 6107537483) (lf 974899) (lf 2064508)) (node (node (lf 132503030833321) (lf 17180680286) (lf 132503030833321) (lf 132503030833321)) (lf 16174948553) (lf 141304358953151) (lf 139649520484396))))) (node (node (node (node (node (lf 548875) (lf 8855247897879028072492) (lf 548875) (lf 548875)) (node (lf 131953274978448) (lf 1044913188270882828) (lf 131953274978448) (lf 131953274978448)) (lf 745555) (lf 1153061709118619838)) (node (node (lf 10805715087) (lf 7527091336166825705524) (lf 10805715087) (lf 10805715087)) (node (lf 466997) (lf 140747823874074) (lf 466997) (lf 466997)) (lf 14564335777) (lf 3326247)) (node (node (lf 1270064576834265098) (lf 9298122896727891165262) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1441185969646010416) (lf 140749837156408) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 1958115) (lf 3424615)) (node (node (lf 127005875298467) (lf 140752723378208) (lf 127005875298467) (lf 127005875298467)) (lf 14698520779) (lf 2007251) (lf 113261777895476))) (node (node (node (lf 1253521) (lf 9371909854331165917228) (lf 1253521) (lf 1253521)) (node (lf 12550824083) (lf 140753058758668) (lf 12550824083) (lf 12550824083)) (lf 1531274456344330260) (lf 3383707)) (node (node (lf 10403111059) (lf 8412643138097551884340) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124557991190806554) (lf 1153018272636338212) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1859747) (lf 3473723)) (node (node (lf 12684796045) (lf 1022405085738827788) (lf 12684796045) (lf 12684796045)) (node (lf 6778626117) (lf 1153035866970128452) (lf 6778626117) (lf 6778626117)) (lf 8389500973) (lf 3408249)) (node (node (lf 15637749927) (lf 124806381682736) (lf 15637749927) (lf 15637749927)) (lf 100344827939107644646129676) (lf 974951) (lf 113262180548666))) (node (node (node (lf 13624270987) (lf 125356540198966) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 855762000834707470) (lf 134702591025301) (lf 134702591025301)) (lf 1108003719927611542) (lf 3260687)) (node (node (lf 1252047979033059346) (lf 8486484158687564480566) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 8389107765) (lf 1044938479454617648) (lf 8389107765) (lf 8389107765)) (lf 131407277777095) (lf 3293511)) (node (node (lf 12013838499) (lf 140752723230734) (lf 12013838499) (lf 12013838499)) (lf 118211393151171) (lf 7449927759) (lf 3408255)) (node (node (lf 12550758563) (lf 972880880249536572) (lf 12550758563) (lf 12550758563)) (lf 114912858300615) (lf 206716105588792) (lf 119860592590926))) (node (node (node (lf 113259362508938) (lf 117661569302606) (lf 113259362508938) (lf 113259362508938)) (node (lf 105015777091751) (lf 140753058824212) (lf 105015777091751) (lf 105015777091751)) (lf 137453652033690) (lf 3244315)) (node (node (lf 5972959257) (lf 8855464078357723643962) (lf 5972959257) (lf 5972959257)) (node (lf 8523341883) (lf 1044938479991488568) (lf 8523341883) (lf 8523341883)) (lf 1080992019110232232) (lf 3490139)) (node (node (lf 99517413531813) (lf 1022413882771505178) (lf 99517413531813) (lf 99517413531813)) (lf 14027399367) (lf 141303419314385) (lf 139649520484396)) (node (node (lf 130304812884109) (lf 127558584156230) (lf 130304812884109) (lf 130304812884109)) (lf 12396716465226540187664) (lf 1153060609606975724) (lf 131956831289446)))) (node (node (node (node (lf 1335435) (lf 8043600165833586163756) (lf 1335435) (lf 1335435)) (node (lf 3959857203) (lf 1153011673955860492) (lf 3959857203) (lf 3959857203)) (lf 14430134419) (lf 17249067261)) (node (node (lf 11879456909) (lf 9371765743541136310324) (lf 11879456909) (lf 11879456909)) (node (lf 101717107974297) (lf 792721501656055840) (lf 101717107974297) (lf 101717107974297)) (lf 14497218720) (lf 3457325)) (node (node (lf 14698111115) (lf 9372081009808703979598) (lf 14698111115) (lf 14698111115)) (node (lf 1441184869865881632) (lf 1153029269363392572) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 1859755) (lf 3285391)) (node (node (lf 126456052383911) (lf 1022424878559035428) (lf 126456052383911) (lf 126456052383911)) (lf 13893197963) (lf 2023603) (lf 126455917625396))) (node (node (node (lf 1646745) (lf 9371927868729675431980) (lf 1646745) (lf 1646745)) (node (lf 31339638464533) (lf 6493974567954688507918) (lf 31339638464533) (lf 31339638464533)) (lf 48934106488855) (lf 3260681)) (node (node (lf 1220629) (lf 9371909858729212428340) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 1153018272770555942) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1603336999258325028) (lf 3408193)) (node (node (lf 103364831690892) (lf 1022424876948422668) (lf 103364831690892) (lf 103364831690892)) (node (lf 1026932878649893058) (lf 1153035867104346182) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16175177901) (lf 3539321)) (node (node (lf 12416589993) (lf 1022420481854636088) (lf 12416589993) (lf 12416589993)) (lf 1062963875027697860) (lf 8523800663) (lf 131953878499386))) (node (node (node (lf 1206988890464952330) (lf 113262180548666) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 9002839869819446395028) (lf 936826794127523854) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 729113) (lf 3195157)) (node (node (lf 117657945956498) (lf 8412634134196832010298) (lf 117657945956498) (lf 117657945956498)) (node (lf 12685107381) (lf 1153025970023153712) (lf 12685107381) (lf 12685107381)) (lf 9076870068535266394310) (lf 3178833)) (node (node (lf 1351717) (lf 846758100450377748) (lf 1351717) (lf 1351717)) (lf 1035941177416278210) (lf 16175194319) (lf 3539327)) (node (node (lf 26941055082509) (lf 127555966099516) (lf 26941055082509) (lf 26941055082509)) (lf 131405666967695) (lf 1007707) (lf 138552290541646))) (node (node (node (lf 1187857) (lf 138552290541646) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 7305739397988488773654) (lf 135802102669463) (lf 135802102669463)) (lf 8389369947) (lf 3244321)) (node (node (lf 12416393367) (lf 9372080998813587701818) (lf 12416393367) (lf 12416393367)) (node (lf 12819316918) (lf 1153025970560024632) (lf 12819316918) (lf 12819316918)) (lf 1007725) (lf 3277151)) (node (node (lf 810742502202319010) (lf 124804905271322) (lf 810742502202319010) (lf 810742502202319010)) (lf 14564270277) (lf 9445818464107210014928) (lf 1671244)) (node (node (lf 8707709976289488486540) (lf 124809066020952) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14027448521) (lf 1139548161054703804) (lf 100067101294636)))) (node (node (node (node (lf 1597603) (lf 8043618180232095678508) (lf 1597603) (lf 1597603)) (node (lf 12282405043) (lf 1153029266142167052) (lf 12282405043) (lf 12282405043)) (lf 5973368901) (lf 3162371)) (node (node (lf 14027202705) (lf 9297996781644673400884) (lf 14027202705) (lf 14027202705)) (node (lf 833265998702641304) (lf 1153022670414479392) (lf 833265998702641304) (lf 833265998702641304)) (lf 140751985574048) (lf 3424565)) (node (node (lf 10805797005) (lf 8855464095949909688410) (lf 10805797005) (lf 10805797005)) (node (lf 13356277955) (lf 140750105575484) (lf 13356277955) (lf 13356277955)) (lf 7584194661) (lf 3457393)) (node (node (lf 3288670247) (lf 1022418282294476848) (lf 3288670247) (lf 3288670247)) (lf 1679437) (lf 1728691) (lf 112162400469046))) (node (node (node (lf 1006739467) (lf 117659824472116) (lf 1006739467) (lf 1006739467)) (node (lf 11363446580124630417428) (lf 1153018271159943182) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 119311441748119) (lf 3195149)) (node (node (lf 12147925139) (lf 8855464075059188760628) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 972868785286086694) (lf 1548349) (lf 1548349)) (lf 134705812644005) (lf 3178821)) (node (node (lf 158331889188880) (lf 1022398488803180558) (lf 158331889188880) (lf 158331889188880)) (node (lf 1630279) (lf 1044953874765119568) (lf 1630279) (lf 1630279)) (lf 16980484301) (lf 3391869)) (node (node (lf 3020251171) (lf 140749837197368) (lf 3020251171) (lf 3020251171)) (lf 1062963875027648652) (lf 17114783959) (lf 117661435084876))) (node (node (node (lf 11610988683) (lf 126456320278586) (lf 11610988683) (lf 11610988683)) (node (lf 34638441930791) (lf 127552879050766) (lf 34638441930791) (lf 34638441930791)) (lf 1794139) (lf 3326229)) (node (node (lf 1677910037) (lf 8486430117691059191866) (lf 1677910037) (lf 1677910037)) (node (lf 16980091067) (lf 1153030368069730352) (lf 16980091067) (lf 16980091067)) (lf 128108608659625) (lf 3342673)) (node (node (lf 10773348923201055662114) (lf 1022405086409916438) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1646665) (lf 1144046262788341966) (lf 102266124582956)) (node (node (lf 90673421238059478307651596) (lf 1022431477776384068) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1071971074416656526) (lf 2056411) (lf 131955757547606))) (node (node (node (lf 5435957263) (lf 131956025983066) (lf 5435957263) (lf 5435957263)) (node (lf 135801968320663) (lf 1153024868766679062) (lf 135801968320663) (lf 135801968320663)) (lf 52232909938767) (lf 3195173)) (node (node (lf 14563877013) (lf 9298086866831360507980) (lf 14563877013) (lf 14563877013)) (node (lf 4228358177) (lf 891813887597920312) (lf 4228358177) (lf 4228358177)) (lf 909387) (lf 3375461)) (node (node (lf 1026919682631073957) (lf 846764697520144416) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 15638143177) (lf 9445818463007429755056) (lf 1867876)) (node (node (lf 7583703085) (lf 17180680284) (lf 7583703085) (lf 7583703085)) (lf 14027432137) (lf 14093884496544902529086) (lf 125355869110316)))) (node (node (node (node (lf 335897) (lf 7896125292435443646508) (lf 335897) (lf 335897)) (node (lf 12550856883) (lf 1044953870201716748) (lf 12550856883) (lf 12550856883)) (lf 5973254165) (lf 3293443)) (node (node (lf 1812127763) (lf 8412634130898297126964) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 855771896305139744) (lf 32439015923739) (lf 32439015923739)) (lf 811043) (lf 3424567)) (node (node (lf 12684845197) (lf 9372081021903331885156) (lf 12684845197) (lf 12684845197)) (node (lf 14161600707) (lf 7674737351848366751806) (lf 14161600707) (lf 14161600707)) (lf 8389501029) (lf 3424627)) (node (node (lf 3825606697) (lf 1022425978875985968) (lf 3825606697) (lf 3825606697)) (lf 51132727140365) (lf 16443547829) (lf 126456051843126))) (node (node (node (lf 9597722763) (lf 112162400469046) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 1153022669206519822) (lf 99517816152213) (lf 99517816152213)) (lf 1108004270019068102) (lf 3326221)) (node (node (lf 1252030384833749010) (lf 7600977392753112088630) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 33539064504365) (lf 828759094768107568) (lf 33539064504365) (lf 33539064504365)) (lf 8707908163813707907236) (lf 3342661)) (node (node (lf 3422855203) (lf 1022431474152505358) (lf 3422855203) (lf 3422855203)) (node (lf 12027736546106405347394) (lf 140751984623704) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 7584211047) (lf 3506557)) (node (node (lf 10994520700901422022666) (lf 882808887701962812) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 44535523106831) (lf 16577650871) (lf 131955086458956))) (node (node (node (lf 1171471) (lf 119860458373196) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 1153018271562596372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 104576584825608357357961290) (lf 3277079)) (node (node (lf 2214797333) (lf 8412697184591615311930) (lf 2214797333) (lf 2214797333)) (node (lf 16980091053) (lf 140749300285488) (lf 16980091053) (lf 16980091053)) (lf 1080992019110461640) (lf 3359067)) (node (node (lf 125905424130211) (lf 1022424877619511318) (lf 125905424130211) (lf 125905424130211)) (lf 5436416069) (lf 13577312605488510795824) (lf 119858310889516)) (node (node (lf 97318390243469) (lf 127558584139844) (lf 97318390243469) (lf 97318390243469)) (lf 62127843434573) (lf 1711436586065690684) (lf 131956025983066))) (node (node (node (lf 3288604689) (lf 138554572243056) (lf 3288604689) (lf 3288604689)) (node (lf 3825655861) (lf 6789194537325686030362) (lf 3825655861) (lf 3825655861)) (lf 1576312102422495310) (lf 3211559)) (node (node (lf 1269787) (lf 9371972922318135263308) (lf 1269787) (lf 1269787)) (node (lf 4094107697) (lf 972878680890736696) (lf 4094107697) (lf 4094107697)) (lf 1958125) (lf 3506533)) (node (node (lf 1324114368224616482) (lf 1022431475360464928) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 6107553867) (lf 811059) (lf 2080894)) (node (node (lf 132503030833297) (lf 17181769955) (lf 132503030833297) (lf 132503030833297)) (lf 16174948497) (lf 141304358887615) (lf 6862999537914772619308))))) (node (node (node (node (node (lf 286739) (lf 9297969755648862617644) (lf 286739) (lf 286739)) (node (lf 1080961228892078224) (lf 1044916486805815308) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6107619411) (lf 1153061709118554302)) (node (node (lf 11879456911) (lf 7600878312461798129716) (lf 11879456911) (lf 11879456911)) (node (lf 466985) (lf 1153011675298037792) (lf 466985) (lf 466985)) (lf 17248755873) (lf 3162411)) (node (node (lf 12550627475) (lf 9298140911126400680014) (lf 12550627475) (lf 12550627475)) (node (lf 1441185969646010400) (lf 140753059119160) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 1958091) (lf 3457383)) (node (node (lf 100066833784994) (lf 1022418281489170468) (lf 100066833784994) (lf 100066833784994)) (lf 13758980235) (lf 2007219) (lf 117659824472116))) (node (node (node (lf 1384593) (lf 8412697176895033917484) (lf 1384593) (lf 1384593)) (node (lf 1482805) (lf 7674512145478718750734) (lf 1482805) (lf 1482805)) (lf 1761367) (lf 3178761)) (node (node (lf 12013723795) (lf 8486430114392524308532) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 1153022670682914852) (lf 105016045559963) (lf 105016045559963)) (lf 1876069) (lf 3522875)) (node (node (lf 846764701211852940) (lf 1022413881831981068) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 11953940561512800755778) (lf 140750642446404) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 7315497005) (lf 3424633)) (node (node (lf 11879653541) (lf 140752723509296) (lf 11879653541) (lf 11879653541)) (lf 114912724082885) (lf 974935) (lf 117660227125306))) (node (node (node (lf 13624369291) (lf 126456051843126) (lf 13624369291) (lf 13624369291)) (node (lf 6936804533563976614036) (lf 1153029266276384782) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1777753) (lf 3293455)) (node (node (lf 118209782161559) (lf 9371972910223507357750) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107757) (lf 1153024870511509552) (lf 8389107757) (lf 8389107757)) (lf 131407277777063) (lf 3342663)) (node (node (lf 11476983971) (lf 1022407285298987028) (lf 11476983971) (lf 11476983971)) (lf 127008023044291) (lf 8523735119) (lf 3441023)) (node (node (lf 12550758539) (lf 103360737542204) (lf 12550758539) (lf 12550758539)) (lf 114912858300559) (lf 25233653816) (lf 125358150811726))) (node (node (node (lf 113259362508938) (lf 119860592590926) (lf 113259362508938) (lf 113259362508938)) (node (lf 105015777091735) (lf 1153009475603660822) (lf 105015777091735) (lf 105015777091735)) (lf 137453651968154) (lf 3277083)) (node (node (lf 5973155865) (lf 9371972912422530613306) (lf 5973155865) (lf 5973155865)) (node (lf 8523341879) (lf 1153024871048380472) (lf 8523341879) (lf 8523341879)) (lf 1080992018976014504) (lf 3195229)) (node (node (lf 125905692598437) (lf 1022418280818081818) (lf 125905692598437) (lf 125905692598437)) (lf 14564270279) (lf 141303419314353) (lf 1474612)) (node (node (lf 6936768500368374268044) (lf 124808529150032) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 12396716465226405969936) (lf 9445872513900345131196) (lf 139653412798566)))) (node (node (node (node (lf 1597579) (lf 8486322023603420708908) (lf 1597579) (lf 1597579)) (node (lf 3959873587) (lf 1153018271025725452) (lf 3959873587) (lf 3959873587)) (lf 14698569923) (lf 17249067249)) (node (node (lf 14026940557) (lf 7527109350565335220276) (lf 14026940557) (lf 14026940557)) (node (lf 833265998702641304) (lf 1153018272367902752) (lf 833265998702641304) (lf 833265998702641304)) (lf 17181638816) (lf 3162419)) (node (node (lf 14698373275) (lf 9298140915524447191126) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 1153030368875036732) (lf 1597507) (lf 1597507)) (lf 1663147) (lf 3375473)) (node (node (lf 126456052375714) (lf 124805576359972) (lf 126456052375714) (lf 126456052375714)) (lf 14698504387) (lf 2056371) (lf 131953475846196))) (node (node (node (lf 1646761) (lf 9372080991117006307372) (lf 1646761) (lf 1646761)) (node (lf 33538661720085) (lf 1153009475066789902) (lf 33538661720085) (lf 33538661720085)) (lf 52232641372183) (lf 3293449)) (node (node (lf 3556941843) (lf 8412697181293080428596) (lf 3556941843) (lf 3556941843)) (node (lf 9224227824150619963546) (lf 1153022670817132582) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13134568224772871192612) (lf 3522881)) (node (node (lf 103364428988556) (lf 1022431474018287628) (lf 103364428988556) (lf 103364428988556)) (node (lf 125357748953282) (lf 1153040265150922822) (lf 125357748953282) (lf 125357748953282)) (lf 16980484325) (lf 3187075)) (node (node (lf 15637815465) (lf 1022424879901212728) (lf 15637815465) (lf 15637815465)) (lf 936861435992506508) (lf 8523800631) (lf 138550948364346))) (node (node (node (lf 1207006482650996746) (lf 117660227125306) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 9002857884217955877012) (lf 1044949472289357838) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14564384969) (lf 3227925)) (node (node (lf 963870386017198226) (lf 8855355991966666555450) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 139100906021045) (lf 7674728336952530599984) (lf 139100906021045) (lf 139100906021045)) (lf 9076870068535266394278) (lf 3211601)) (node (node (lf 55528894308389) (lf 1022420479438716948) (lf 55528894308389) (lf 55528894308389)) (lf 1035945575462789314) (lf 17114718439) (lf 1409068)) (node (node (lf 33538393350157) (lf 140750105632828) (lf 33538393350157) (lf 33538393350157)) (lf 1071971074416656582) (lf 1007675) (lf 139651802185806))) (node (node (node (lf 1140973581) (lf 119861129461846) (lf 1140973581) (lf 1140973581)) (node (lf 105015642841239) (lf 7969822184643240591382) (lf 105015642841239) (lf 105015642841239)) (lf 68725718605901) (lf 3277089)) (node (node (lf 14563877015) (lf 8043708269816829296716) (lf 14563877015) (lf 14563877015)) (node (lf 17047216314) (lf 1153029269094957112) (lf 17047216314) (lf 17047216314)) (lf 893003) (lf 3318163)) (node (node (lf 1026915284316102818) (lf 127558583795738) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 15638012101) (lf 9445818464107210014896) (lf 1687630)) (node (node (lf 8707709974640019669132) (lf 124809066037336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16174948559) (lf 2089087) (lf 102266124582956)))) (node (node (node (node (lf 106663500726410) (lf 9297996777246626889772) (lf 106663500726410) (lf 106663500726410)) (node (lf 12550840499) (lf 936825694615896076) (lf 12550840499) (lf 12550840499)) (lf 5973368853) (lf 3195139)) (node (node (lf 1204243) (lf 9371783757939645825076) (lf 1204243) (lf 1204243)) (node (lf 101717040758936) (lf 846764697184600096) (lf 101717040758936) (lf 101717040758936)) (lf 827491) (lf 3473717)) (node (node (lf 12684894363) (lf 9298194960918998990938) (lf 12684894363) (lf 12684894363)) (node (lf 13624713411) (lf 127555966058556) (lf 13624713411) (lf 13624713411)) (lf 8389533805) (lf 3482023)) (node (node (lf 3825541159) (lf 846773493613166640) (lf 3825541159) (lf 3825541159)) (lf 44535388921869) (lf 9224480056518695862450) (lf 113261912113206))) (node (node (node (lf 1812045835) (lf 119858847760436) (lf 1812045835) (lf 1812045835)) (node (lf 101716973740197) (lf 7305739393590442262542) (lf 101716973740197) (lf 101716973740197)) (lf 119311441649815) (lf 3244301)) (node (node (lf 12147957909) (lf 9371972909123995729972) (lf 12147957909) (lf 12147957909)) (node (lf 4094124085) (lf 91265774092326) (lf 4094124085) (lf 4094124085)) (lf 128108474179749) (lf 3195205)) (node (node (lf 1319065) (lf 1022413881966198798) (lf 1319065) (lf 1319065)) (node (lf 56630151028807) (lf 127557308219472) (lf 56630151028807) (lf 56630151028807)) (lf 16980484269) (lf 3416479)) (node (node (lf 3959791659) (lf 140752723574840) (lf 3959791659) (lf 3959791659)) (lf 1695823) (lf 17114783927) (lf 119860458373196))) (node (node (node (lf 11611021453) (lf 139650460008506) (lf 11611021453) (lf 11611021453)) (node (lf 34638441930775) (lf 140747018584078) (lf 34638441930775) (lf 34638441930775)) (lf 52233044189267) (lf 3162391)) (node (node (lf 2214797335) (lf 8855364999165921312826) (lf 2214797335) (lf 2214797335)) (node (lf 12685058221) (lf 1153035865627951152) (lf 12685058221) (lf 12685058221)) (lf 132506789404841) (lf 3424597)) (node (node (lf 10773348927599102173218) (lf 1022413882503069718) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 4899528773) (lf 1974385) (lf 112161729380396)) (node (node (lf 97318390292645) (lf 1022435875822960708) (lf 97318390292645) (lf 97318390292645)) (lf 1071971074416623758) (lf 2056379) (lf 138552827412566))) (node (node (node (lf 2214731789) (lf 138553095848026) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 1153025968278323222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 69825364451415) (lf 3260709)) (node (node (lf 12416458905) (lf 8486484170782192386124) (lf 12416458905) (lf 12416458905)) (node (lf 4228325425) (lf 1153030368606601272) (lf 4228325425) (lf 4228325425)) (lf 909355) (lf 3391845)) (node (node (lf 1368103) (lf 1022420480244023328) (lf 1368103) (lf 1368103)) (lf 1663051) (lf 974947) (lf 1884262)) (node (node (lf 7583703081) (lf 17181728860) (lf 7583703081) (lf 7583703081)) (lf 16174948557) (lf 14093884496544902398014) (lf 126455380754476)))) (node (node (node (node (lf 598041) (lf 8043699245025388494892) (lf 598041) (lf 598041)) (node (lf 12282388643) (lf 76972122931212) (lf 12282388643) (lf 12282388643)) (lf 6241689621) (lf 3416479)) (node (node (lf 3422773267) (lf 8486421107193269551156) (lf 3422773267) (lf 3422773267)) (node (lf 94905178124558541550665770) (lf 1153025968949411872) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1876195) (lf 3359035)) (node (node (lf 10805747853) (lf 9298240003512342544486) (lf 10805747853) (lf 10805747853)) (node (lf 8338874188302428700867) (lf 891817186132803646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7315693645) (lf 3539315)) (node (node (lf 11342766245) (lf 1022431476434206768) (lf 11342766245) (lf 11342766245)) (lf 51132458639373) (lf 138554908639412) (lf 131953610063926))) (node (node (node (lf 10403029131) (lf 113261912113206) (lf 10403029131) (lf 10403029131)) (node (lf 103916265447573) (lf 1153024868229808142) (lf 103916265447573) (lf 103916265447573)) (lf 972895731106496662) (lf 3162383)) (node (node (lf 1252047977019793426) (lf 7896125297933001785398) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 68723570860085) (lf 1044936280431329328) (lf 68723570860085) (lf 68723570860085)) (lf 9003074083391570215076) (lf 3162439)) (node (node (lf 3422871587) (lf 1022435872199081998) (lf 3422871587) (lf 3422871587)) (node (lf 12027736550504451858498) (lf 17180639324) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 8523751535) (lf 3539325)) (node (node (lf 11611234467) (lf 1022424880169648188) (lf 11611234467) (lf 11611234467)) (lf 61029271347279) (lf 7986683961) (lf 138552156323916))) (node (node (node (lf 148435143614474) (lf 126457528238156) (lf 148435143614474) (lf 148435143614474)) (node (lf 93696104730989123407855638) (lf 1153024868632461332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 104576584825608357357961242) (lf 3326231)) (node (node (lf 3825410069) (lf 8486484160886587736122) (lf 3825410069) (lf 3825410069)) (node (lf 1135011022429913260) (lf 140753059053616) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1080992019110461608) (lf 3391835)) (node (node (lf 99517413499043) (lf 1022431474689376278) (lf 99517413499043) (lf 99517413499043)) (lf 5973286981) (lf 1657386792527724592) (lf 126455380754476)) (node (node (lf 130304007577765) (lf 140752723673156) (lf 130304007577765) (lf 130304007577765)) (lf 62127843434513) (lf 1711436586065559612) (lf 138553095848026))) (node (node (node (lf 5436088337) (lf 139654083887216) (lf 5436088337) (lf 5436088337)) (node (lf 31339772813353) (lf 1153018271965249562) (lf 31339772813353) (lf 31339772813353)) (lf 1576329145188302926) (lf 3227943)) (node (node (lf 1270046982567772170) (lf 9298194953222417596492) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4094107681) (lf 1153040264211398712) (lf 4094107681) (lf 4094107681)) (lf 1941731) (lf 3539301)) (node (node (lf 10847144912192706764834) (lf 124805307924512) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 6107521091) (lf 13651140118577370775602) (lf 100067638165556)) (node (node (lf 97318323159184) (lf 5903597691702104670220) (lf 97318323159184) (lf 97318323159184)) (lf 8855378520966094717072) (lf 140204310388927) (lf 7527082324569524437036))))))
set_option maxRecDepth 524288 in
private def p20361 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a4011461b8c4e008a004c61b0011187630e80088c33186400446178c2e0022261c49909850a7e2e7829e854b173c15242a18b9e0a822edc5c90bb517862e485e0969b17245a6445d8b9a117222fc5cd08bd11862e684608957125c25544ad892e12b2257c497095d2f7e2508c1a963f0fac58f4bd38a5630ca5e6c53917992d3e2eb8b4e9797174c5e54bcf8ba62f4a5ddc5d3179d131e0d084c69767067c0c346e5893e1b925d8c1c117752e262e88bb09707151c5d941058baa04125bdc5d717112dd60cf8b8296b706945bd4a0d83622dd2302c5d30c09180e2e986028c0f174c30346018ba61802304c5d30c11137e2e984de88cf175423344658baa1192159c5d70565118e2ea846288d3175423445e98ba217a20a5c4a502950c7e251831e89a7128426944bb893e12ea268c4a109a1133e25084ce899b128426642ab8bae0aaa156c5d705590abe2eb82ae8563175c158487d8b922d6a25ec49f097912fe24f84be8bdb17442f645eb8ba217aa2f3c5d10bcd17962e885e48c2b17545ef41cb839e072c50640458c2a0022021c0630086011428847f990fa07d43fc431d869e128c18e8596988314340e381c50b2e30fe205840d002d30f654d8ae706062b1a61dc131025630e601f805a986f150c26143c5878a30d618d834c981b01140324b218a4205440e9438d801e0e34606428f81f60a3a58fc54d07020f52522ca4516420ef458f4c338a9a0fac2b84c31968e1bd234fc5c90d3d30be28e85dd8b921772346c7170d1930b65548a5f045a2b9a615c54d07de0f5a2efc5c90bbd30a62a683ef0ae130762a4856e97270bac60e469f8bba2e4c34f4c2788ee17ca5e1c5c917861772612c20d0461308e11886fb8df61c5c34b4c21836e0ae45f0468b8df21ca43454c1f8a1215c238ec72908021c72608c0231822014a60ec54b0c05306e2a484ce98332d943554c178e2e1bea315c7210c56008a338c6d5026a1aa43384bf787ca2fdc0114bfb80462fec0a94c158df21ca439c4c1381da00c232bc72f0cad2ffe07b8bfe8e371cdc38d857e8cdb04d4336865a8c9b1cc43264c11980618a2607c099017d2e2e07780ca8c6b2e2c31a4c0d869e0f62605c3fd00611a76394869c98131ca438ec71d0afd301e334863f8e5e18fa336c7210cd924166038905121d301e23b847b120d30163678c038e6218d2600c0f917ff02440184bfd812600c25fdc6750c512fe601183e717ef18ac39086d097eb06b40ff4bf38ba6175c1774bf1811200c25f7c0fb0061241623c890497db06dc16082a297d72d2427785da97c7175423384650a0e2f8a5a7c2d1169d2fa61128223070d2f9e2e985b30a9e180a36dc7290db52e6604a80308d4f1ac435347078e2e1c1a3a0c5cf05d22e6234fc7410d3e17d62e585f50af60a7a5f2cb650e652f8e2c5860897c3173c1718b9897bf142c2c8846897bb06b414c4bdb87020eb25ecc36f00612ef62eb8b4305622d14111822517791abe2eb85e90bd6161c3574bd78cd2198639786608c5b18b40114b438bae143c0e281c716852f560d584e48e1714ac2b644fb8e1613ea5e9c54b0c012f462f4858508c52f3e2da86008e6b175c087846708ca143c2ca82b28c3f187c39a45d98bb2184a5e6c1c105a201640f646dd8e861b722fcc5cb0bf12f2e2a5860697931cd439b86ac888716bc2fb4203835e07fa100c203004e080221fc4430b1610fa5e3c38d0712005a5e2c5cb0bb62f0e5cf8bc18b9616ac2a185f4975312842a883490b72134a384c38117511b960d2819f09751896312870909f5188631086e4977f148c23784790b96176c39986250dba1d042bc46df8e6e1b7a5dec391071e005a1c3c3870706005a5ddc2d30a6e07a25dcc1f50ab52ede3828746976b128c2528016976716b423d85f28d931c5c3644bb18a6a17aa5d7c55b175b1cd439b871097572d1c3874ba98a722dfa5d3c40508d611725d2c53f1747172c2fa4ba1893e14cc5bf4b9f97261d02382c7290e092e760468204973701640f74b99841e0a7a2f9c5cb0be52e5e07d8298972b1b745c9c7430e652e4605080b88c5b1c343164b8f862a0d32263c4c7031109460cf814302e1091e123858704a12e36134829697171cc4335410588121192081c1050002040a5c4c21705552e1e06585bd01992e16079803096f7132c1b48b7a9707050c0b74b8186360e041a54b7f8bae07042884b7d870a14425bdc18b002a0d3a5bcc36900612dde0898117049d2dd61b9856509c919d6398867496e7067c0a1818a96e306840c64b6f800a008c19d86270d7f1cbc35f4b6d87ea00c25b5c5d10a5e16642f34b6986e600c22f1cb670bc61ccc312869f0e320a7c27c857e96cf13ac278857f053e1c7439486a296bb17545ae4b658e861a7a5b1c5cb041e16bc1528b570be92d5624b852116a91abe28182aa8973127c25c45798b96151c1be85f30af21172311c6230d5d2d86194801696bf17542048b5d8716118a5adc525059217725acc5cb0bf213a42ee4b578e8a1a8639b86a096ab05442574b5386de13925a8c5cb0dba1b7c312861f0e661d142ed84e90be52d3e0e082ae852708741784291852600ac1484b4d8a4617725a5c2850b892d262e6840508da11725a3c7430e812d16234859505612d0e234840f0822005a26fc5b70c11137626e802f09bd) (ReplayFast.packedGroup 6 0x2eea6beccf3174535ee44a820b0afd35e6635832b062a10f2371cc170dc535de25483a10d971b2c37e4d75835605d26b9c36f066535c610586309adf14fc17286a498330a0c1718c2118320c126b6c5d30b6e35ae10a85969ad307d41824d67836e0a7a6a8c53f0b4635445d14bdb87d22f6a6accd590e911ba637487109acb12ac6b1c5c31ac31ba43924cc5982e33126afcb471745357610d80b50495356e0f881ed02be070c00b4d598dce156a6abcb470be5355615f85dc9aa72ef442e4ca18a6632826a8cbab0ab1353e1378b8a9a4f349c1954d4d8152029c2cb46498d6619226a5c00d1a93021403143b581de10dc06643af876a14041d7467180fe19c41f14d47844607141584d458cae02f26a1c07b0c35350625883a9065934fe281850f076134f612080b887af1acc32f43d187a20f5a69dc54f0c1134a6694867299ab00ac66a4d39817a001c0bd4d3786d20d4269ac4fd0a0e0ec2699c6ab060d2ebe28b8bae9a6300bc1024d2f8a2e0b142ee4d2d8a6e34ae2cd85ec9a5319ec0be4d0b8106342a693c3e9069505160a281708ca712d40b8463b803e006c01081530cf2194c31d80b100020132692c26d04c6165a691c4b7065d348632286ec9a3f00040274d1d82fe19ec3394d1b84b204ec0bf4d19806a3462320cc030c8133860588ce1017d34660308d190c81199604e8101017e196c3324d199806013a68bc1010cc218ca68ac03d010601922facb4716ca17d2689c5930b1209e2352c5cf1a2213ec35287490be934462bb857d16af2e8c5ab829e9a1f069c0b84baf975e176a66fcbc719bd3436125824f035205ba44ac20b04fa08c2403c8950572201a40bc2c3056e205a685c03d00b534261c08c629a0f13a45d14d058c621c8a681c20f0bc5340660a84a899ff15ec14f4cfd813a02f267dc03900c133e629285dc99ef1aa432f40ab8156005a390c3630e4133d62e18cf38dae1d1a678c13b02a533be0ee816e99db021c0ff47fd858e0aec16287fc99d714942f04ce98b0e0ac2673c0eb01a13396042806899c715440c284d299c3193432c4cdf8aa2144266ec6950465336e28182b099b308741758cc719910abe15682af0b1a14243014cd7843a0bac15644af8a3e12ba66ac02504090e961bd83a499a7168c2fb4cd180f60f9c6028050999f148c2f04ccd814a0332665c1c105a20aaa664c5b705d6180a663c5090565179e29b85e69953168c6544cc5829a12aa661c5510b720d242664cc186ea139a65fc151095532f61058c089977166c2f34cb989e2178265bc59d0b2d32d60a88230895f0c942574cb382d6093a658c2f1059a3272657c1a7040932b614185c499572f1c2884c478b3a311a654c5db173e17da653cc410561323e30286070b1a323a636c55118d932962ce84b8859314941644ca381d2032a650c16b0975327e2dc84ce85930b242f04c9d842e0ab264dc64f016132663188732992f07cc5e64c958a1e07b2649c20f0541324607780d08aff1a642bf4c8f8a120aaa646c0f7052d322e10b824a98970b446254c8981d6032a643c16b0a6612fa642c4ef0bb52ef60878bbc99070e146314c818a6e31fe16e85ec98fb0ae40db82a298f7100c2104c7983820aaa63bc2170b2d31d628e85da98e707045bd4719880a1c62638c38508c531be1ed8c6d86920f3a635c319065531a62d9854f0c01318e29c805907612d4629282c70bb91c66236871916a211743a28c6298cf1ac43684c65968e1174631c4f50be5318622385c098bf2e7c2ee4c5d828a05b239ec6d90e79316e18a834a97cb17745f282a098b306940c34c57814a2e1a62ac6df08b9314e29785990bc931463698722989f01040314c4d8c3e1c92625c1c10561312616682b08db718a4341817a886310c436d86e080d70104035472f8a3e1cba623c16b049131161928b268e331b7c30f87189887003c0314c378c2e1902619c04100c9306e28085e497ff0fa41c083ce97db12a421086d90df92fae29185da97a302240344ba78aa62eea5cdc5070c012e4e0d3817489c306bc2704b67880a2d8e1be845c968b004c0654743814a032a39bc43f087a103406547318812118a397c32509511ca60d784e48e4f154c30043d18a0e0f42390c315069d1c7e22485c08ddf0dec37745e38b92178a38cc5c917d513b62768b668e2f17545e847158bae2d122bcc4790af11c361748b628e03126461b46f98ba62e4a37bc1ad17fd1bce2e78bec8de314e45cd44438b96110a377c5cd174d0a8e2e782a28953125c25444c1893213022fbc5cb0bed1ba639b86f68c631d0c31846d38e861c02004c70d00111a0638686808cef1c3433b46398e1a18e2322c70d0c891b0e38686d28d831c3436146198e42186235cc7210d7119fe390867e8cb71c8432d464f8e42193a358c7210d811a66358869886271bcc18946d98de61b62365c6f30d9513ee38b84fa8dcf1c5c38a46d78e521c9a34ac7290d291b5639486d68d8f1ca437c46a98d521bc235ec6a90d791ade35486d48d671aa436346838dde1a0a33cc6ef0cf1185e39886168d231cc4373468f8e621ada331c7310cc518be397862e837b1cbc0de40458e5e0112343c72f0dd119ee397867a8aff1c7c2bf46318e3215fa189c6b30625084e34882128c5f1a3c10941bd8d0e06f2011c631004518a631780228c4f)) (q (ReplayFast.packedGroup 6 0x33cc6e34c5f98be2e8a605c3fb1815359e10682bd1acd3a5e14085a90b85337e2508cde994f175c6534da98a2e36a2121c07b0485091607982449a4f0d946934c418bae3102353c5af0d4d070e16b81c29ccf145c73345f5857217d2726c09d1c99389e04e8e269a4300e46904e9581ae04d2688c4f31a21397e16e8e5e9c07037c7014e0d80ea3832700c0791c0136e603a8db8996f127c65b405180ea01426f5c1931bd534660378d189d2716942e1431389360c4a744c08d1d113a160778e84994b06ac6524e7b86d239ea73cc1ab1cf112c61b984b09a830dcc6a043c986d20f22739c3731ce5397616d8d2a859f0b3c72e46538356194a147c1b1051d38f60d28e3c99e3064c6784dc98a2a12a26a7c52f1b91261e27f89869a7b03cc69e40a7814e353a671c5bb19c533be0d38cee8e0316ac3804c0f81aa303a37cc5b70df137161b18dc49a770db46e94c878b6634ea62dc59d190d2ece1b18c5a878b0d941e24b8f82862eca3a0c363171d1a9e17486a70e813a461758d808433086c10c4be9870e2fa408382b09b53317c6d44e8f8506170a746c2dd0bd536ce5b2829e838716740b586f11b66070c0df8017043602d41274b5789d213c45ab4e8b8b76134a5f7c1ad17dd3a260d381dd040d3a1e0d784e69d0b10e40674e8386c2020430d4e3f86e2114a652c36f1c7d05b60b68ca502dd3a06017802903fd39fe09d81549cfb005c0c280ca9cf7132c1a64e79896e05c273bc087189d39d627e850903d112c61d484b10665019e044806696d306bc5b444c5872a38c21e4c4c507920d32739c5690e5139c61d58e309c9319d472442198432005a1d0c52306f611bc1d04bfd81d62ff263bc5d718ed306615c8c189cdf312c5bf8e6d8216041c5da4e6b810e010a63dc47118f539a61bc83a09ccf07d45a88bad0ab9399625184a10b22162421e8e6386ca0d323e7c7d90f9e11d43f048698aa6153c4344e61893214f4312410d8a5e043272fcccb0a6e161c2f64e5d96f6166c28185ec9cb702146194e5986ba0c441dd82688487385c1dd8242970303b413380ca8e430f443908e31170215441ea4e57865638c418b83ce9cab0e74729c03500de013a714c3111c5139461dd8e289c9f116423e4e4d80e2389a725c3670061383601c8e0c9bb3376402741f18c5a19bc09a41e783ce140c0f84e498cd604d2723c42708a539161eb833e9c8716ec2714e4181f2381a71fc4b709c538f6265818a9b7736ec09a4e3b86de0cba71cc36d08a538de07d8e3586ea114a719c36b17f932de10a8cb6861f004c18780cd084e0cea718c31506c60caa690c075078211640308d2108fd38be03d839b009d38b601b804e9c5716d470242438da21b3c3588c03048638a61ac833a9c4f035c33680be9c4b06c40184e23806a388603780609c3f03ec14b434b86ce0d2a134c42f0675098613482610b2d38760d58b789c3716dc3024e198aa6181a121c005009d08de12182370b2d385e1ac83bb07c538561cf804e9c270c5c1964e118362138a122c0b9047209142cb4e0f8aa2133a6dcc3c100c1348e1b78d22833f067c6dc4e0d877a0182705c027005e016c007832a80a300d41cd80509c1303bc6664e07811600c21e3c3c7079a1442702c5530c1134b61e88381079e262c69a45f585ca06dc2fa42d985b234b2701c09b045a02c2700c1cd00a137fe1b484cb186937f625a82508db704ec36d4dfb802a0044197802d017137e600a81709bef035c04e866d017937d60528b8a9be70094014845296d302545b449ad86be18b24ccc59b0b3205c24cac99513320c0c4d6499585fe0c044ca4df180822ed24c3c50d1be108a61148987135a08bc4a5493d80e224f26f8c1ef128e07b263fc5370b0631fa6f7c0d5013202f26f6c9dd06ba27aa6f5c22f19e1159e2b384dc8107020c4c5c03d00c5253e01b804c928f127c2528d0e8453262c4a78229128d262e115822d13152fee09d8bfa9bd301dc03f892e9bcf021c1024de5807a019a6f1c65d017d378601380250531377e016802f0531377628a8d5098cf10a46334ddb809a376631a81349baf035c05f4dd5893e12940d5817097db147c1928bec9ba7127c251832e85431a8415049b7831209e24d3c1a902e126164c289b70606269a6e8c1a10311373e0518dcd807e2ed26e5c60b179d372616e810d8b3217b2084c10d0212005a6e3c53f0b462e8a650c59d1941319e1b083bb0676319c1f14dc5862a0cba6e1c0ef086e37061b384529b7f15341024dbd946a0c0c51e4dbb8cd619340584b9181d22e426dcc14302d936de0d081af09a131662698c59099936d625f81ab097136ce2988329097d36c629c81ee9b5f02146274dad870a119a6d5c2eb09bd35de1928d769b5316bc5d14d579aae1c8a6d3c6450ccd32ee29482cf197535ee62f85f28aeb05446bd45738aea13f42b94da58a560fdc2b64da381d603326d0cb9508c1367e2ed8b9516c536765a88bad1771366e2ed8d99989a17026cbc3491986364c22284d31716069400881869b2b102421e4d93869216e421e4c278b5a309a353c6a70e9a2e8a6c8c521050a05446b24d8f834e07fa6c6cd610b81362e2e08c5198a213026c4cba309ee0a7a6c3c6950dae302411984170b8936162e18d838dae1c4a612c2851849360610e82aa9773146c5dc4d7f8a96) (q (ReplayFast.packedGroup 6 0x13cc2a08b49028201fc18482b508ba15dc2df86310412027c62388531d5a054c09e862f0ce515de2108423064202b462d8247029a3ab4429445d9a122242185c289050e0a14202851708da176c399873b0dce1ce436b81c9072a1b740fc871f02822d9c22e837709ea15644278c6f1099050628b846d0bb61ce436b871f080a1b5439d86e70282112c210842306ba15642a0830b0dd61202185c09b1935050622d851708da176c39c86d70e3e101436a873b182e1ccc2e4861b004618b431486bd0ca219e418585bf1dfe15040a9814109360c9c0de8424828318c4312809f028218ba0a9c5c9092e3ab4318813d02a50c2e28b846d0bb61ce436a8405084606f604d80b080773ae4202851708da176c399873b0e0e1b9c39c86d7117e04fc1ca86dd15fa170c2e385770896113401d8b6708ba13d45d7855903ee07e475d403b83923ae423685170bb61cfc311873b0dce1ccc2e4845b061615045d785590c4a07dc01d8e830cc206f400380fe8617145c66b830b0abd335e0fb81f91dfe186a46ac09b01ba36ea405c53900b2318c1d9848906423bbc094430b872a202c03f830b05c2321c68488d4917f0e5428b846d0bb61ccc36e87390daa1cec373840508c2117c27a837d19ae22fc2d385bf175e156421081f906ba202a45fc46d080a0e5428b85db0e661b7423084f506fa117c39c86d70e761b9c38f8baf0ab222fc2e04cd7872a145c2ed87390dae1cec3738afd175e15642e388bf83f2112c4054885917a22fc109c0fd110a1da209fc5c9093214f42d284c31d2618c409f8285050e027c0bd8681042522fe25c8539117a0e5475c851708da176c39986dd080a118422f837709ea0dfc1be88bf18cf145c2ed87390dae1cec37387070b4a13045d785590b8207e463348bf90d236ac5bf84a1108d22f67888eb890170f8c24086870d9912e675c8ea919ae202c788876b01fa080425c8885843a0bac6638daa89730a443f684b9050a20c225cc1f50971202e28b846d0bb61cfc31187330dba1cec373840515a2118427a837d1e12202c2db8f0b111e204446482851c0a0b846b4480b8e7e188c39c86d7110a202c45e828515fa35a445f82e11c553c2e17585b71c0a2ee440d4cd79e163c443b580fd059a335c3b44f118a2e11b4787cf090bb53c363f78d6905c2321c42a4d69858e35a2785c51708da176c39986dd15a23c2442582cd107a33161758cc49e133b8439c4ea99d521daa783c2e1190d3aa628b846d0bb61ce40e082d11d223b843b444bb870a14e402c8ea918c60fe41fa8c7108220e3c1978585037e05840f584bb035e0812782cdc5079d1876341861c9e070e2c2334f01982e1cba771c2f9151530867718c208d970b8c64943a58d960e9277fc687090121fe308887e9dfb10242cb4efb8a8a18921d2c46b07490886110801696c32d845dc4cb79c92055a34bc6970466106c20f8cb70b8d3be62a08ee89cd3107473446978d2e1a6460b872d1b9210642e34ef7864a372277ac2b718493bce07e84669de314d472e4eef815a109254cc2fd06062a62776c3db0a82156238fc5a70e3d3bae28d81511aca12ac2bd8c229dd30f742ac4ee78a82145419283dd1b921ba637485589dbb05dc13d82769b63016476e8db09d93154c7644ee58e4a3a3a771c6a31dc31b5c7474edf89f20a92763c36d06552b462358ec68387070c5684edd85ae04dc05b8eca9daf0df42304db18a1234d46d8816516d93b261c08ec8862f127c2998c5b062e3b6260cc1f5183132de6b08dc8872f0e5c2ae4ad198b6328465b83191dad2b3e5688483159d3b6e1fa832e9db3316c6508ed786de0caa76ac38107613b4e00981109da31ebc3b1c2b90ec532ce2ce8cb285e70c041798a9c9d8b0c947624b7d8a562df265ec5a919793b3e015802503fd3b3608c81ee9d9701640984c73859631ca14bc027004a0a5a445c28311153b261f483d482c716740b14ec7880a3b1a6b2c5151ac93b1e1bd84609d8b14547628dc89d8311ac7604ec58dd2156a18bc3170a213b0e18b83309d831454202832506f612a4371846089732aec22c8abc82c714c425c816309753afe18b832a9d7b0bc41564ebb80461adc1f14afd8b4e11242e247fb95fa1fea75cc77d0c1a1dea75bc5370bd90d1e1a3801698a331442e146d38da61c3a753c0ef01992bf60fa887e95e73a9c2314a6f95fa29bc2178af29d6b10142304d8385aa0432662cd810a12137a0eac51b03a931561ce824296a71734202871a91170a1444546e58dca12ec5a984be96c3360c2e0416382c62d82613cc27080e11dc62a874483d314546ac8dc703e61d2466281e89d6714b42b84eb181420332757c5af168e2d945d184f717c10a8e617873316ca2d1c28e8be5054615ec27b8ba29d5b14742554eab8b461ab4355861f168e341c2ee4411871e0424232846708220e4400b440f830a052a1c7c40f071e118a754c38500b214e41d94e8f8b523a3a737c1c1042e1bc40af81c10a722fa47374ea78b221442752c21718952db61fc8b6c9d4735642d182fd19e93a862968e9f838207a267accf51b8d356629f85151ab2371a664ccc90a123a4274ec2bb0bba1ccc5b282e50b5e2f8427b8c5e9d37317c6d9c73309ee36ca684c3e91a113a662048c709a1f14e46d88d0f03d91c5e2f585010e2d36166c2855a99e7) (ReplayFast.packedGroup 6 0x13b420985c483870eec260409f8b8210546e4403b9d7200ec15d85170bba1ce436b873b0dce027c0e1851705c2137c643853b0eee3a4c17b855a838700ec75c82bb0a2e17743998b650e7e188c39d868d03861d3c0db81f518fa11740ea830905120dfc23881d28387027c2db803b1d72174c0e1421182f61a0432e41c38576145c2ee873f0c461ccc5b287390d2a1cec3738c1703863bdc6e4876d0642016468483af1dda1dba0e1c1c90eea070c3b38285041a30941198307060a0a7c06e81f703f206e47248154813f00ec75c8679042212e415d85170bba1ce434e86d70e662d9439f8623053a1cec37383a3013d12e633782bb0a2e177439c869d0dae1ccc5b2873f0c460a7439d86e7190e15dc25c88c48aef321c15d85170bba1ce434e86d70e662d9439f8623053a1cec373870717c603f437985fb101d027e304853b013d0a7614185a9041e0b8c3658afd060e0c1412f81f91c4d084633c8eb900760aec28b85dd0e721b5c10882e30aee0a742f1457788da0b8c15d85170bba1ce436b8c870746182429d88471d260bdc5d743a385c60aec28b85dd0e721b5c1d142118cf23ae401d82110576145c2ee81bb0e721b5c2bb829d8a0e0a7439888428aef0aec28b85dd03761d4a108c6791d7200ec15d85170bba1ccc36e87390daa11b4202863104221fb42838553107e20f42bb80fd10151fb631885170bba1d4e39c86d70bc718241d1c5b5053b1c7c4204211857611b420286310a2e177439986dd0e761b9c568837b042214ec2a98ee9107d084664385170b9218242d085e3053a1fb20e9c2bb0a2e17743998b651ace1cec60b8ef70576145c2ee873f0c461ccc5b2873b0dce1a3436481b703ea117414f830903a60e8c1438289042232da337c2bb08da101431885170bba1ccc5b2873f0c461ce436a873b0d1a1d4c0db81f518fa11740ea8d6706120a1c1448077026a23543378423135a109233cc679007506ee3998b650e721b5c34e82830b52083c3658be115fa171412f81bb0fdf113433247ed9cc2211a33cc29b05d918c62d48d028c5f0a0c57e4577880a3b5a2afc5a90abd00ee01d87788abf082c6c344c381ea370225dcee315910aae60283e2842703f4752415385a22ef201dceb90076054c10982ab10a23a6425d87ef109e2d4439c83178dae1c7a155c21305060a1428b82ab062e1cec317431784260c5c14282830556157a1f0c53d0b4a130a155c3170555084e3b58283050a145c1f082130e7615dc31887348bf714f42d284c11772170438f8335088e17ec3f8463185d620c42fec2cd177915de141855f8dce17f425cc53d17721fca1f0c283050a09ec28b81c10aee1cec39c8c170e0e1b5c25c855f0e6a0bac1f088311dee085c1658c471089157e29e85a50982170438f8335088e157c63988350bf716d46ca455f8bf60bac6ca884089730a0c14282ab906e210c1758c7282a700ec75c8153055612e42af8e990c621ce436b8afd1d26204c46c8f0708b918c65a887548abf20545a8845d0e720b8436b8e93190e237a25cc2ab09762142155c2ab0a2e12e42af82e10c5e1ce436b8e930e6a0b8464387da8c5f17745a8862e8abf145c22e862f0bba1ce439f86d70c463a4c2af44b985560c5c25c87390dae3a4c2fec8730a9e36ac42144b98382145c2ee8d2f056a3a44444845f9b6239ba22ecb51179235a2155c2ab0a2e3c242ee8b51056a12e218bc10f1b590aae18b8f090a2e177469782b5055621cc41b854f1cdd0c5e28b853d1d261cac3738c970ab50aae0e085390ba60e146388af30b2a17f4155415380763ae422e83170a2e054c425845f1d26215428b84710bb61cec60b8ef7107621444298411037e087c0b0840e862f145c18b82130e721cfc36b86231d26157c1708c870f760b8464388471b561fdc29d886907ba399a2afcd690fda0bac643855e8c5f0ad46628bbd1019084e2ed847104250c5e28b81c10aee1ce436b8e93062e0f8641e82eb07c10c5e28b81c10aee1cec60b8ef70e721b5c74986950dce1b242e1857b0b8e0c5c6d5853b1dd221a218bc4710382145c2e98847108a210c2a78ba1062e0e2c418883f058a08cc1ee8e688b7f0bac66545778bba176c15a84711d222ef4460445d88ba15da0a9c1530bb62d4423888108aef3ae4747845f8a2e1c9430f85db08e2212a22ec03b1d72145c22e845f1e1d157e39a882889732ef43f9445f8a2e11c410987390e7e1b5c3118afd1d26117c6b4881f103a1186087810488bb00ec75c851708ba3c3a22fc2e107c3321c3dd43a387c201dc2ae84f50745117623882d11aa5084e2ee8b51056a2ef440f413f980e04d209ec0d70ce100ee75c84b9072a22f401d813d04260a2423684050a2e176c39c873f0c461ccc36e86d70e761b9c383868d0fde0b1c0fa830b08c204fc42a8c8705c20c241bf81d509ee2ee21bfc03700ee3762185c4f51771084e09e803b1d72145c23685db02a71cfc31187390dae3a4c786413d807622f425c83951d72084c09e414185ee0c0c54e413d8a2e11b42ed87330dba1cec373840508c2117c27a837f06fa319c4348dab013f2ee43f6403b917a12e475c8885007622fc1448287050a09ec202851708da176c399873b0e0e1b9c39c86d7027e07241ca873f0c461b7436a8c170b9221542a78c8705c20c2c2ad855f09ea)))) (q (q (ReplayFast.packedGroup 6 0x1242152c02d05490a0616d828085d314042f642a5804a0ffa150c0390cc909763078d7e846303540e941bb813e00ec0dd81bf17960a6c12982ec841f182c29485e50b02372a0e9c09919c106fe10781bf013e00ec0e9420f837e0ba404f8878837f027c15d8881007617ea0ddc09f007606fc0dd81d385c616a410782a50d4213b464984011ac106ee0df82e905c608c40dd8876837f094c14d85cf041e08c40df809f00760aec2d4884f1d1e1c940e9871b08061f5a0e9c49918d221ea0dfc25d08aa08c4309841305c60a0c04f85a9041e074c490890d183220bc0df883f054a341448841bf856a0adc45d838f082206fc0af86f112063b64773891c84bb08c4309809f04ba074c48d425d8462027c40e87ea846309741718283013e083c129803b060e08c460d82a105491a5e21f8365108d0a9614182a4860f0ad438b83068bf70ad415b82b90bd617a429b859b10110ba604f803b080a0b8c14185a9041e0ba2209c697101a104c1c5809f00760b8c141820f03a62d7c781846301fa10042c5872712222bf422487250fda1a8476f4413901a1a5c1718413057606ea209c09f0076246c5d38c69121e245c201844909321fb20e9c2e30506083c12982bb03a617ec6568b01162a1c942098290901b027c01d82e30b52083c74787250d422d4c27c89f5193227ea34bc2e3013e16a4107803b04622d7438b8401056a13b4772423184ba027c01d825305060c1c15a8c5305c6083c16e82db05222c041188c19104e1a5c4014231922a20ac11888b0860f17ac2f485370b360a4457382b710190976202809f00760b8c14185a9041e094c12e82b505d313b4152c6ad0e4a0c1c34081330e1909765c485eb0bd214dc2cd829116022b9c23582b705721ffa04fc25d11be31e417485a919562e8c279820f11b2027c1748cab1b8e21a445888df05b20a92610c5b91abd0a9604f82e91956371c610882a813f32ac17485a9174613dc04f838b0549027e43488df19560ba42d48ba30a8e13dc12e820f0e2e04341528611013e140469548df9852083c1748cab0b522e8c2798d1111be21da688cc2919560ba42d48ba309ee0a941c58d10854b3bcc1524d29982a176a655cee10e8d31e629486110bd530a615d88d4865b0c5419647238e4a1c8c30f8b4718f11c762a68caa8d47141c1d942818b3617a2118c20f050205446b382bd04621a8a386c447091d0a96174820f0b9e0a9438684630d4613cc38e48738dae21ca04fc8a9013e2292355c137071615341f78b5f079e3704245469d87de12422bec13b1a52055a20bc5290c2230a212ec2b505d23abc3918681041e16a414188730d3a1aac183830500fa09740ca857c88271a0420984171aa608fc5314d058d42341408242a181fa0a826b0c0fd08c9357e1a484449aa70a0c3408413160134c62a388a891ab16a446a4c1b88ca119c2c28c1a91ab083c17488d49a5f077c07d848e83bf123c71f849083af075c0ef85109a23151c4364d0987ee124226fc5c10ab2111c26f4d079dee358474b41ff838207fa682c0fd1925340e5ab8c5e89d710142754cb7996e1792604cb9f18e92216296856e89d711b42754171817200ac0b844eb981213ac27988850bb533761928c9699af14fc6d442318d2a08c2662c5170bb50d160d68b84863f0d1418f4cb999ba1ce265bc58508c5027e04f8dc6995b1a8430f8cb9053d326e07680ce993311641524c979b1a3722604c5c90e3630243a2873918f1321e25084dd13f932163458b20813f125c2d185cb0e921d1c60b86d7013e3022641cb650de931f628481ec98f3341c2ed4c6f968e2d946c44c6198c2364a36fc6df0c3e321422e4c67841a2d5c74d8d549893083464c8d54988f11c45f54221843e0882618c0710269309639885071775301e67b847c909f0bb441e46898bea1a22293c547109d0de62938378980b0dac1e74be3821e0ac45efc50f08d10de62a383790d492f265b28d6696cf1b1c3974b6181d23ac21bfc5ef06fd097e12f80bb08812d0e1a485b90aa23162579cdc718623bda54ec10f1d7926b623c8b6691bf168c46ccb531dc923565ab8e9c907f100c41f41bb83a606ec2ef483f907e13b62e786a109d9231623b8718918316ec5ef48bf8a7e145c62f48bd9b9210642e048859abe1cca434c2e50b46172c142820d056e21a46c388738d461d1c6c4486989f23442427c525058e317a426c36f1ba5211e220843f08160d32420c49906fa3bea41fc72515f920f62da8604907700a469848358a6a20a616a85ea903f043c5a146038b6e180a276c4ed0e352076202846d0bf5205629583eb1da9204e1b583328e5b1a043968623060d203e1698c788fef1fdc340480d8572200a346c2850d19202e0e08e908fef1c8c3f8c5a91ae11fb62e7820f0b523414340475386da0cca365c53d0b4a2d82346c2c31dd51a062d48cac8cf30fdc641466f87ee14ac318c3850761182624c854506fa13ea2fdc2bb05c618c22f1c5bd188117661788cca807700ec307877c8afb112c22681f08aef0ec476d83b289db13e42be829e89bf0f6c24644b989762aea22ec46d1d690aae155804e8847085c62444158b0a11a21d1c0df08450dfe1788c72853b0164100403b9d72176401d877883a70aec0e981bb046713c42ee41d385760a0c2d4820f17c206ec35185dd0dae) (ReplayFast.packedGroup 6 0x232439e88e318e22d4415d875d08be1ea21d1c723137221040fb844911920edc391809f0b3616142c084ad1dce2bf41d144ad88920c8c2a788f88747166c25688fe8647247c464890883ef15345b185f70e46027c01d871b10821c8c5a98323013e00ec1d185411b3a14540fb858111f2210c3f985a903760a0c4288d651b0a0b2c0a688ba87471604393858510cd0c8e4208bdb0e721b5c747876903ef1c8c04f88410b3a094c47382eb0bee14743da803b16fa155c2a08d9d179e213c202846d17b6243c3d98baf0e761ce42a7832303f207dc60b87070daa1b5c3bb84ab07c20e8c36d4bcf813e00ec38d8722909f21443f982bb18d213744274b7d813e00ec5b1c7230b022f3c3bc47b58e4617dc3da809f0b0200ec39387c28f6b1c8c04f858104ba00ec39387cb0b02027c39188f90a7600ec39388410b0a2d4c3da886790ce31c442c47b5880a11b45ed873b0e72305c37386d50dae0e8c3da4afd98e21f7a473c09f0076160430287228e17152c38548e3895a1eea464c5a7067215146c548bb83e639d23eac36906991ed628e855b0ab20204756819909520c8c4738eba874711341d185c68f6714746808bda8e47027c3be4719870a0eb2382c1a10409153604f803a895b027c431838b8a9e027c48742a396ba1534464409f8bee027c2d188410b0a147425682e505762df4151854701fa11a41c5876e895b027c2c28c711082161404f84ad0e0a31d439d8c170e5e027c45d87a28e0b11c4231838507161eca256c09f095a161423d8c710e0a11c438c87b48e0b027c2c28c71108231d439d8f010ed9134e2d18b62899b1cec39c87070dae1c0412a8e92813f21043b985f717b61ccc5a3809f17821ddc3b984ad08ee1dc442087730bee168c5ed87390dae12b423c84d30edd027e3b984ad08ee11e404f87050ee213343b7470590821dcc2fb8bdb0e72027c17087050eed027e04f87728703112439e409f8ed2166c3bd82e710820a0c04f84ad08f217bc5ed8afd0e6613d436e845d01fa0e0465887a4870321045ed87330dba2bf427a845d01fa168c23687230a3a2f1467a84ad08ee17bc2c38bdf0faa1e9c1c08ebd0f6a0ad44714bdf8b4617bc2698cb110a92f6e2368c74899b161426683ef0bf1238e28e88e2972b14ac5ed4b7d85760b9462f473d864a311c39e8c7a96c733cc2e04b539dee3054623452785ce149a57ec5a308da30245d149fb8e56137a4fac2bb11a5247636e8c64870316741c048e791ce311a256c4ad0bed1d8e07e8cb08e333a64082810f0f4512b62d187190ee616142a684ad0ed515360878bdf084512b62d18841095a15342fb47058dae1c142c385810e023b7474945f78b361dea256c2bb0b361d8c420859b057612b41728ea30fd112b61728cd30e92305c29682b5108217dc1fb80591a7e0ebc0f78321029a12b22fbc2e519a61d2460b82bb1082166c39787be8a9b30bc3998b4705ca17da221c2e7088513de17284f687030e042a683f70a5624722fccc21069231b467180c9178d13de2fc85f709ee33fa4dcc5811243183c5e7491d879e37141d64425880a0c942358424923716142c08444922b161463848c58b5a2312266c5510b3a16142c08d930692113c67184cc922300ec393490f8b0223e601d860091db10142368d9e91cf3c0439d48e388e21cbc60a85e08387070c2ac44d38b0a3182266c4d3099a31640c184e691bf03f445e48db86d206ac27348d98aa2365a45ecad1172a311a36fc46d0dbd22ee2c38585059a2f8a440cc4d188d215e02c85390bf51c6e2c285810e361802427c2d7163521062ce8774905f169428b8d9a8d571aac34e48258e921d1c60b86d70b4622f23f8c3cf0dc30d9c1a742078122081a34dc1cf14451a4e1fb83ae8cff0dcc712465b850a170a2bac5a30be5061e0a381868abf064c5fd43a58cb619fc69c42e9806a017a034c0871cd636fc034425f85f62bb211ac72f064a0e920a9c23502a606ec16a8856846b00ec0a982b504a60a4414181bb110217244da823504be225c46d855f0e722d342ef88d108da3a64471425f850626d42e482b505a2097c2af873916a2177c412846d08c220b212fc283115a11842ba42358b920a0c224840315fa1fdc39288970c3e0b445a8880882a70ba401d825305220a0c0dd85a913722b9c4da884104160b1416188ed105e07040a9891b080a2d4c65e87f70fe21a6c370844708921a4c488825f12061bc4580814d083608d212fcad101fa312c5a7858d0b2a0b8412f484185d222ec0dd889704a60a44141803b177a15d6459846d16010ba61298291050606ec2ba82e9112e207c459846b00762c02174c57504a60a4401d8b6b050606ec42085eb0a0614a417488eb1a0e239a420c03b1082182c41682c315cd21062358b008aeb06ec2d4884f007621045b588d111fa2ef4305849711f220842e68405058615d2427c8a3108300ec5c4481f903e0ba21f5c3eb0a9a1c2a41fc40708ea2d8a2e7c52b0b9d08ce15d86a10c3e08cc5f0457d832615f2413c49f190d20762e68840901b17545be440f843e103a38ac521197d0ba616a810f0562161c17487148fdb148465f815118451fae27e85010faf18042c584628e37141c231460b8a6e3a322fdc3f707620ebc69a83831c7636922e7c3f70ae113b61ed83b088270bb4302430787d2)) (q (ReplayFast.packedGroup 6 0x78c03e8071133624ec01e801705fe02cc05a8bdd135d05be01f89510c5a02845da803d127608a44bc80710b5225ac4eb80e5026a19a431f8cfb076e157c4ed8e65078605ba316c03f12a208a42d4859112f224b403b81e312ba2e4428584ff076611a472e824d13b1078e2d4896b0abe08a44bc89d703c6389a2d4c9d7045225e4072803f12a2010408d8119127626fc4968071018200d46ed455f84521232126c24d08d611c43ef424d8f7e11b43db422993b200fc4a8850b0b2214342c984ff023e044c0908469076625ac4df8bdf05622fec5ab87bf13b6116415d88ca83c7109c216816e83b701dc71341d381422ed20e7c56509b905be4e984a1094616a2060c1c903a2073c4c6816f133500fe01f8865135e02b40ce819b1336251c4c6403f83a6275443289af01be00fc4ae809903b624b40f180b10ca2030433b808117e2266c4c98a51179d078e43289af093e1294113822d045626344df81e302e5076e01f895d0132074c4ea8865135e037c03d80c10162089c11440c18132275443289af01be1284251864b0ca2195c31683551bda0d644e9834f084e03041298259176e264a01fc1d313aa21944d780df049a157c32885670c7624ec3138c03007e26341168e03016225ac04b8dcd121100fe0e989d50ace093443289af01be18ec49d86271806157c32884a50946076c11380b1012e026c00b896b007e24264968c291ca518ee2af865110ca26bc06f863b131a24244b5809b0162089c0ed463b8abe194443289af1c0624244b5456780da01d403d893b131624b22afc1d313aa19dc2af808117e2266c57e89928abf074c4ea824d10ca26bc06f862c849b0d541b08359182a275a0e9c865015a164c2c181d3049a251c4cd89af060630220e9c865135e159c4bc8be303a625ac04d8865135e037c2af80b10ca219dc0568947131a128425289df0ad637441008993039233c22b3c56713ba26340e9896b013621944d780df0abe02c432886391336261c49681cd0c75261e4cd8865135e048c4c349dd83a625ac04d8865135e037c2af80b10ca218e4056849f094a251c0b9899b039218ec49681e3130f0bf44df463b806e01e4026455f90ca26bc114c22d131a076e6ea89dc83a721944d781d312f2076c1158117137d076e43280ad0a16164c27f84a50946160c0ed892d0abe26341268229137e261c0e8810913b20ecc401846b0ffd157e0e9897903b62194056850d093e13fc25289470abe05cc08b81ec8abf21942c980ad0b06092c114c1d3186d076e0e9811512f1074e43289af01be02b40ed807d00ee01c44cd892d1276251c08e89090452276c4ae8c1903a5076e43289af01be128425282ff0606277c4df899b0ad6076c08e8dd1131a24b44c9822d027608040e4863b0abd30de08b897897d7026c5f54c2996ae27625f8c9d5093e1294040807500f601fc4cd893b125a25e40918cef17e226fc4c681c91bd5308e03782e890cb21944ee4a0d80fe04d2432c9db0b1214144ef850b0b22127c2508a0d1c2227541b4837513a60f3c21e89d708520eec4324c19884e1284251842b085e275c37089d2982b2c2c4e949478b26160c0ed824b128d159e4ee849f0942159c4ef4c0992f22fee24489de97e3142c27f83ad1a152fae06e80b097c70c0c4cd4be1806a12842518db91c4227541db83c31cc6274a5efc4ff0b0617b249bc07100fa24da4abc957014225225edc55b175a12b24a5c94b060625225e7c4a1094a06840c54041894a128c02080a3002d2ede25084a5034a062a5d7c39506612df638a8c831acd26161ba8b6291ff141427f856f0ae226140d888fe96c706bc271416f893e12940b74b57925a0e744ea4b539222374a4b3c96512ce0c0c4b140ab8b2214342c984ff094a128c0f5812500aa04740554b33834a0622598c08f00612c2e25084a3086e0d3a57ec4a1094a374252bc36b1ba5294625084a51ba2344a30ac4a5094618524dccd290951265627f85830bc9247e27f8583024617b23eac4a109461f5230ac1090c2924564ca897712e60bf44b841db893e12940ed816f834e05ba488c50b093e13fc251836b121f0ec41984909814a37c2483c55106923a2a47fc37309c523e628185090add239e1b88bf091c700540c2834c91a70dbc72b48bb99721782433c3391661213e52883c31659210e59d8b33077a295a2bac5470ae9210661b8060904716f410f85968f6b043c78147b3873a0f0468c473d86020bec585472384b205fa380c0a119451b6e1b283fe85a714dc16981c119d217b236ac46f17d51a7e20784b5099d17de5e08bb70e0116a61b2834e8b3b162c300459b830a3a2a271c4a1093e138a2a6c1b705820b9434f44ad8a2e177214ac1b105290e8e04f824f049606a4646438b8baa3bf2191c2e505472d5c6818db30bb907de3d381bb0f31027e42081f70b4e112404f85f71b322f6a04fc3a3013e16145ae891503ee11242d388410b360c8c1c5851d0b821c94151861f057617721c5c8f51b1a1cba191c38b0e450a8e0fb84490b4e1c8c420859b0b0224841518cdd0e7a0c8a151c5850545027e1d18723013e166c2c084ad1222241a256c1f70b4e112442085c10e4a187c1d187230b02147439e85dd056a153439388ef16a20aec411845f11a50e8e0fb83170e720e8c42081f70a3a177415a85850892) (q (ReplayFast.packedGroup 6 0xd8c018495783ea1d3a4a8c07300f227fa4a4c00b00b50afe1808ae48463303c32c82310cc60afc081494795262a3417e8a96928b027c11e8596907f099c64d45e3843a178a2e3c2c5050a171c2ee46a186b20eec3504393872620fc5118399142920fe1cd839d164d0e4e5928a19073e2ce20e8c84307820eec52541cb83a2072c1c94431880e10c441f47d781ee024c33f44c78a1e14243eb426986b209a21c3c08901f619fa0ebc143098e0dbc25b8b7503ae0e1c709494380fe0e7441186690cd6195c6018d1f1bad25066a68da28d1717246244323841a0adc19144af82a22c8434584ae927f021c018493d8a7e34c21f8c1a500610cb61968c0506650fb61f883ed00611bee65a86fb16a924ee2d1865a920f0bac70d48c18c2232ea15ec20d057909ee36386d70956170c0a6827b049120562f485eb0b0e336a1cbc53f036e07d417282b90bea0754352870f072d1b5618c832e853f0afc14f4643813a04021d2c143082102f610a8248800706541d2864300be000400180bc8abf02742af468980de04fc61145f9834e09220eac1b70a7e07d434481d48a6713f430044d7963e020c40a43d986f61b542378da08597102c6ad41838306135c46041859986241c0d28185069216ec2a885f9087a308406480ef178e239c1ec416b85963a940e08217196614cc0b58ecc899313245b94937811e0ffa152c2a5091918b615d82e50c59163e1738bc08727284c0e68aa8808f011c1c944cd8a3a31d42668bc48447163c112822303821c7249ac371173124ce01783ab1c16059c199454983321522411c0771d2912962528822846b147c11a492d813e2dda455c0d5115508461ab8210863f102c18f4927813e322a492c09f18ed247e04f8d5c91b3027c6b64249813e0922127c09f049d092e04f824a8b3f027c2cf4653813e194a2fdc52b0bf512ee2dc88d88283050425d49118b4633d2487c2e71d5d242618a8d2691970dd40d78c0091570264058475f863238ea18ec4cb06391d6e04f8dfc8d43035404c842f0676378a278ced105760b1c3aa429f8c3e1a841068d5509e20a7a191c5ad06451d663af875906721d6a377c3e917fe0f440418d348dc71bbc371872e9123135c60e4645885e389a2a4c1cd1c02000c0aa433b8c8a1b0403080050675139e0d48597046e194c25a84e71c2215242cd488181ea38e2014c029004e13923f6c47b0fa1192e03b8e2c857b0af40db864b0fda0bdc5be425f84be2a7c17b8a9484bf0c0c12f421b813e086c127486581b602fa426cb6d18c5200627e850903dd08ce1198ee48f9b16cc49041d1958e283c0e88aa48ab714fc2ad47bf8a7e2ee238fc53f0a2e35ea366cacf15a50ba61cd8e52816b00d403780b505d1171e62685c68c971c5415e8c848c8f220438f438b8b7a027c10a838a8c830c945aa463b85ca11b415d862d97462e7c2ef45ed811217b2196c363065917b61b283cb07fd0796094812b03ca016a155c5b70e4d073e28f8d76821301dc0e782ab1bd2042449945a99c8a303a155c06d0b52262c155455f885602fa00dc0190036157a2d4c1cf021201c44a1803d00da018a084c3730211157e2af80be84230c4419d40bd842202f22afc65d0d820cea0e7c07d134601f449b855f00fe267c0e7803d176a025c00c803f083e25246e789650b520edc1e589a5133a11642178c07017d16a62af893700da37920e7c03d176a255c01f841f1345017624f84a1039d00fe01f8d3b00b9159e0d88bd880bb00fc52b805c8abf01f403b89268a1b002c031405d80ba04cc24642ab80fe24f2059c99f060626c202ec03f00ba1414285849f1ba637141b58911079e345202ec50d0166017401f8941055624d4243841b127d0aae52b82aa8a1b00fc52b8d3b091902ce02e80b289c306c45c243d387961d02059c03f07a61414285849f1e0a02ca1e9ca57007d0b06282849f09fe128426e8b630ae102ce4a28d1516a5017601f84a100ba0edc3a08dd306d602ca02ec05d007e127c2518e3b0abe279202ec03f00ba0b02155c11f05550b064268a5713d508be341864682e7116421786648213127c250856909c10176084897f021200fc28583350a0a01741ed83d30556142c2868593093e12942c18115123e048c08f82b11392254c2d48c631a1a127c2528173045e263a084c33507b60d6401f856702120aac08a85ed1ba508be117889111560b0440045ed86de25ba155c50b093e13fc251890e8213258c0848075124a00d41ce82aa8213142c282805d07b60f4c27f8583023a17b43e6850b0a0a01741ed83d3094a128c084846d023a25dc73689f48b53127c25183308acf127c2518baf06b201d41f186cd0c7e38322afc49f1b8902ce05989e9077a278a234c51d137105be0758ccc818312244fb40b387820f0c4f0403f807e2544059896b0182044c4bc40c193b602cc4b5816f127600fc4a88071023604644df892d018200d45f080b58c820132059c0b3016a27640b7893b13b611642c8850b01fa11a428289d507aa0f043e24229877a34620b7c9db02de27542b3855f12ba306401f8951008225ac713822912f1157e0b789d5007e254405989d901422ed44ed8033007a24b45ab807b009e18f435b8e1713a6078e1b38b0a82df02cc05ac48313bd02ce01f8951094a128c11489790c5a04944df816f12ba) (ReplayFast.packedGroup 6 0xd744f04109821225f404089708ffb1ff440b880692ab06ac12441dd83ba363a266c4cd0ee9096e12d897301b2255212dc0d701c6256212bc29d10c5095612a825704b525e62a387c892af255c3bc4947850a0a0c3bf45e59566267c53b4415882a17922e2c5a31afa171212dc25b155d22262818c1e9063132c599474b8b02161422045c19d121702310c1c117621706382814a8aeb31fc0e08537114e26c428843df87be26b22aec2e7106115662d18285041a0b946378d32860f1454183414982922ae227dc28505062222276c0fd07b10f861f689a4838715040e143b187ee14ac1d843df8c421d2c2ba43b98a5218442f243779ade1574025837709d90cde66a8b68865b3b0c196417b8932172428b85a5095a259439d87390e0e1b9c36b83e10982156474985c1032a0cdc1ef83b901ce18a427d8683037206ec0bd431b8636011a3d7cb1314ea10ac58c42ff85fe251a039c07313a5136e28085070ad90bfe17f8ae306062b0a171c76b05c61da217ac7af05760b143c042f385e62b2417a8a8a89b3136c26c803092c70dac635495d86d63afa4a8c36f07e11a6e58a869b15b50c0610a824a85ff0c0417f8abc8e7b1cf456382f515990e961d28da719f524be1998331005e37e2489c09f1ad5068e0478c38830f068c0c345c38b46355c2e148f78f560c943d14809856e0ae4404454d8a2e14fc2a647af8f5e0adc3c848f585ca0bbc58448878a8621ce292854c827f01c409f8cfa8fdb15843f6484f8ed206ec3b544b98a02141c2b84141828212e4548484b807e0e7c1cc892e8583141427f82c10ad9210e2d182e5041a21cc5a547ed8ac6144238dc37506e215ca11ec36d04791ba61418285110d07f62d782e7041613aa0fdc1fb03fa00c2372c2e50ed51b3647b8325122515e62ef87330dba2d1c2bc464385ca1e022d4c3590b5118261ae8eba8c0f1afc19f46018cd219ac32b8c031a3e02fa2c9c09d1bad088e2c9822288bf0b5c22f44bb830a12ea2f4c5cd0c11157e072855e872f14641cb45e788f21fb22c5c1931a350e260c98e7e863f0e2418f455b8a1e2fa205aca59016a2892299cc6b1c621112272ca53167e0f0459c425f84be258a255c50b0a0a0f521fcc36706990e9601c8642871b3c0c6068466860f1ba4255429d85ca212a13bcba51756156a110c19f18ba09da037c07500de285a0f2c5150a361fd202fc089189d00f609288d8801b23bc23688f4800726fc00180f503be000c08f803d000603d4006403d937e000c07a81df000626fc2ab8c6909ca044c090803d13b6010e23284670b162e6a01ec5e90bd61604299400393ea26fc02f830700be26fc393858b16ba16040018043011a27d463484911ce600f408e8c390bce276a01ec9bf00be27d401e849080bf000c0218557053a181a021c9f5137e0884183800313ea08841d289bf0e4e162c5ae8581007a04742f489bf18d2155c27289da807b26fc39385890aa6000c4fa805f0ba60e3401e81e500850e364df87270b1a27d41b885b70aa63864001805f18d20e3402d8c4b05d908864df800313ea111c30383a507b60eac02c8957044229721d2c9bf0921088656d841f0d9907460e8884f1085063617e8b06831301d40408a3480bf023c2484003800603bc4ff800d9c7e277a001c95d1416155c4df8c6913fe13944dc8129026212441f483f91866254469781df01a6180400189dd09fa141c4c785768007180435183290a62077c0698d2f09220fa41fc8c3312a231a42ab89dd031a17fc1768003043e003413c871b074a1b92001c95118d206244db8003044204d46de80330cd218fc02f418d98d2386c0c68979000527766348907054e063412f8acd13ba000a505c9ff01f212144ef49ff8c0e26fc39385b71c3227d40988a0b0251181e2ab89ff06e237cc1ff46018c02181c2db8a0b854e0bb2500c82f0f9127fe4df849113eb26fc2ab8c6909ca03e4229836d1682299420f8b2a92df01e403d8ad68c0b1814303858d198d09a61dd826892a325444b749e9890a34d24f1c77b08e21db211ec371075d051611e81ab0289000e5478a2f13c6299c0018a8893c72a5453382591511277e71c83ae87070ebc29a8c5307620e0c19749dd85f22b024a8c07d12a11a8e27e86a2933f096c12c8aec84ab29dc534825514e525762ab899e92930a043058949017123664ae88d893b709345a049d995b6297420f8ad293af2f5c08049d381b2274a1d6c4ff0a160eb24eac2190495274e12c800293930db475f49b9805e26e24dfc5ef007513961ba84e5137300ac229499f90763354229498f871e267a25cc4b902820bec574493f835e24fa15fc98f057d26c62808c94914f13f463e489f86ce0d420c7c89f07ba229a0a4cabd14fa28cc6908aba822305240c7400d801a04424d7c37517a925e64bc82fb06062baa4d2cbc7079d267e0078ed293370f441b3899a82230044088499d88b20a143c4499b8aa60f541e88389069d264e1e18af0857f0afc55f498f95320bfc562498d8216005a4c5c0351b71261e03d898691b32a3c56382ff1581091e0d381ad048d104e46c8412930f01bc513496f92de28b40378a0a92f32afc17c8aca92ef0dac598496f80ee01c4500496b826e04e401849658a2e2f6a4b1cac1151e0be456647f383ea1fca4aec1f3187a0c0417e8a9486c7))))) (q (q (q (ReplayFast.packedGroup 6 0x25bc01b8169873a345c02740e995b6109c56c841915a603a45358add091e122c21f81131ce229fc5078459006e1fba074cb910502027c07480a11352123c24581131912047c090836b170e08545638d7909c6329c27883a9059504ee1978169017904962718b90823701fc0388ad7146a0f3468a403d835e06c4099811b15a60e7c507803d13b1046e1ca802f023604ec2538332823706bc0d88ac103562a94013802f0cee194419984b30396046c52e8e03189e29fa08dc1af135206c4015802f02663b1c71c8c6b0026109c05c88d9024a046c11d8a0f14fe0e9c0ed843914d5072e099848e827706bc0d88ac103562a940d28aad027606440158027026605540ab81c9044e08b46858a5d141e08f40e6895106de012c49f856703962a3c5568ac10236038c53f8b91017229ac009809704b20cac6a283950c66192a11eca8704522a942b38303154d08a60d78bd88287050c51d8af9077a2bd20a1c143146e0eec51c41438782264a037c5e714dd014e19481c105a208945e686f102c201640298ecb017237ec1d783f719a9014e16881c10de20ca429c84a11a8e2f3473b814302c200540d38bbd00b204e409b811312d62db41d78d2300a60814307885680a704e409b82d103821bc45e681a700b20ebc1b1823d06aa0e5411281c90c76155c6ef806f140e261c029863d0d6e0f9c530406f80de109c1148243143a106c5104243806a334459a841b166d08a652a8a4f140a090c524406f8a0a0334114859d01aa156c30d806f0ae2280a31dc13905a207043788caf1799186e6088a1b1822106c50f459d956e106c55a457180f629322adc197160514e616881c10de20ca40b0801500b214e42838576844b08940838c4a8653016416881c11a1e0b442ad8ba103821bc45e681a700b2213409b86a3025a0ca42b8415382a622320eec08d03b908a65148a0914f208a453d45539462096451543f98aa616745ae42b787f22e2a0f4c1e90b460b9441b82b7041a0a8c43b41e985ca14d430d8d4f00b20b743058869115e07a430888b083d307a46ee83db1a7d186e43488028c2b36645a8429398960a4c5a7453d8a7a2592117c22f184516ee2dd8e0e8c1322741cb88b684c3098414846078642325a19dc075077a0cea2f3c42d08562bd22e2c5b71241165e23b87868b23148c28e88fa807f0ce401f45058f9e14143e785e708ee1f0a2c4c2c51135160e173879a816702cc2ec448189021aa431e447588ea23b21b2c73706ca398c5a288468ae3041c4c645598aa231b46c983490b3610345e344ed859a13b2288c8df196113b604f82170862329c20084ec8a171fcc43a45058bce1f1227fc08918650036006894489cf00343f644e3801a244a209c00d0825133e006894083af00340eb44c1801a139a255c00d1a490e2e006838a80d3003403444a3801a1c72250c00d0e11127e006880c8863003449243c7801a0f1a11bc00d046d09860068260848b003412243f9801a35321efc00d16fd0eb60068510874f00342cb439b8e0e1b9c0e1c5a503850d3623c83de866f150c31d43118a0614242b642c1814a315c6ca80cc857f14f4260425b8a0e0e4473e84ce84472eb477c41e382ba052a0eac2b70ab1074e306887e827b15a419b4109856e210a060c2b903a902ce296822281570e9c4ae405d82660afa01fc47508610036006850509fe02cc02e803f12e601740848615093e12842c184dd0772093202ec0c113e600fc4f6835f001a127c25084dd00ba155c4f3813d12620e6c03d83e70d9e300c055413d807e27b4006811f083a254a084c00d007e0c841d6848907ee209a059c487090a02cc2b688268183003424389f68167128424f84dd001a121c2428375058102ae20e8e2f12a600dc089896c80bb030400640418c0e186a006c49f0942160c0068995077213740208483131e25c2020c00d0b060ee463f848d0082128424f84dd007e0c841d685050a16260c4f5805d076e0f3c0f180aa80bb111c25084a307f200fc1cc84a1093e13744fc89e5077623cc47886cb10350106250849f0b060ee44ac400d8082003402e848313f9010600684a1093e137402e8483130a23fa006c05d0942128c2e28041001a0d9c0f1834d13060edc055c03f064237b44f58961073204f2006c0410b8a142c28283cf0b22118c01f8321075a27ac4f289f907320eec00640418b8a00fc19083ad00ba14142858591093e13fc250898509ba0dd42b881090aae183c70884e30efa0644231804112fa26041ae8399135a1b44358862b04b6078c1e7897b06220eec728847711dd010602e84a1093e26141ba84e30356064470881090b8a00fc19083ad094602cc37081e30faa109c12d83b7095624540558d0b1096107c4a5804112ce389c304895e816701741ba84e3032200ac250849f09ba261470885570b8a201c2c88109007e16242298445122a107c4a5812503a6212c01980b3007e0f9c36886cf0c56300c0718e2f1251171602e897f13e6127c250898506ea268c708830313650176247899f0c1e2694246805d07ee0fbc2b58e651306142c2c884630efa00fc24f84a1083226844f782fb060624142e2846d0a861b324d6c39907cd2696247848d00ba27ca4cfc9710942127c26e898f807e25ce20c89f092e3128424f895989ba27ca40bc09506e22fba403c03f06ae) (ReplayFast.packedGroup 6 0x1b1c60b81f30e261cac26f846308ca04544d841e999021614638876c83cf0e3416e8d4f03d2079c0fc886910a507e616e838d03ce353c41c41e78b4614fc0f3883305ca2e8c2698ddd12222bcc6ac8825089a112c14381f9069a3aea0f3c5150b4614fc142865b122235946c2872b029a07cc78081e700b20a720f4c1c9074a2144172886915e607a444d43a591ba21a4457438d8ef20dde16e8c7882cb0a2c0b280bc85b716f4271429f8a7e0a7a13dc2db04f50d2e44487d711f10cee22f8052847f0d240a0823f087d030e06b866d018505061a4814086530f6c24541898aae06220bdc54102f50c3e29a80c08547168c15142cb911611b427d42b795620964573429f8bea1c3c3df424385c209da0c2c54710e505062dc855117522d7c6618185034a0dd45ff8451048600c44908c2b010a021c20b8e1f05e209340a04243830a330c5d481a50aa22ffc2288cc107da0f3c469850109762e3c2c284be830b330c5d481a50aa2338c0c2840d08a20f8211fccc31752069406383ed0ab108f6407827309a20dd46608e8703562ec211dc2010ff600f211cc5a7053e1c9432d4219813e08641d341df880e126434541db95ee2c142178a728397152c24f419f8eb60e9a060c53f0a3607d40db85f5057203043878376831307d409fc201007904a615b84391921033e0528c88801b12dc3af800c815b02840678e85015904963fc803c823709040cf40e981ea2d8438080a117222e1c21a84e281570edc68a406787ae164a032c25901ae33f201ec06714d600f40558ad901c2297405080e715820394547806501a602e469e811f02420a0411c81e717022b1c15684f0815700f40338a6b135202ac54780e301ba2b0452e80a101d200f40558a8f01c62b040338a6b01ba2974050883f172208fc39e40ab95b6019453f8add08b2121456b803d003e034c0338a6b0156109c082843715aa0eec23e87c50dd61bbc3588e29061e3b1c56940ab80ca2b6c53f8add08b200f4069806714d603340688097015211940ed406580ca02ac547406580ca019c53580a5007a26a407180dd03962b0452e80e9887202b621a8244815700f456d81131b5e045452e8a35141e038456c848515ba1ecc56b406580ce29ac01e80d302de077a01ec06714d603a456c803d14fe2b740558a8f15b6124402f8a35186219a4343863f0d7e02940778ccd076a109c56a83c31c46084423e8a0f15a6115456f811d0756093425885ea807b03a456c806714d603bc05680ab151e2b7408d813f146a239c0448adb08b203f44d48065071a0fa401e87b682372b6c0748ad9015a2b7422c80fd01562a3c0338a6b13520edc0328a35007230c41e1866915aa19841da80970201019607780891a2a01940058ea717162e1c0948435024902b624880ab81d22b642428ad715ba019c535811b086e2b541dd8359089e2b6c055845914fe08f472d8a35031202b41f18ebb0d9e06446018e411caa283a055c0e915b2019c535811b086e109c055823b14fd08f66d783d08477121456b8add15aa0eec1ac806714d603bc23e86eb0dda1ac419d8e29061e28d45698085186634b476340ab81d22b642428ad715ba019c535811b086e2b541dd8359089e109c0778adb01fa041472787c50dd61bbc3588e290155046e0748ad915ba12140338a6b01de2b6c0b78a7f08b2046c52e809b1b460344008841103b7019c53580a915ae2b6c4d481db141e048c563823b0f12027c255891e84770b0c162875d0c161f7a08dc06716c229aa074c06714d6046c52e8b610236297422380e884630dcc1f8411b88362b6a056c39d023502ae187832b15a5019e03380ad14ba2b6c11d8a7f013a02ac56b8add08b2076c08f8a0e815b2b6c11d8a7f01562b5c56e80ad15aa0eec2178e4f19ee303a056cadb047629fc04e80ab15ae106c56c8add08b2076c50780f9015a276471883951b82109c60786590d2211cc1188123158d08ee6d7811314ba2b740558ad7146a06243508ad504762b4c0898a5d15b6106c56c836d01560c5411e84270e420d2a11ec11314ba2b6c51a80ab15ae303c32c8c031caa046a11dc11314ba107c56d40ab890a2b6456d80ab08322b4a08dc115141d02ae2428ad915b602ac20d8a5c815702ac04980f106c6046c1e98dc509aa2b7a08dcadd090a2b6421580db15b628d40898a7f08b20a82055c48515b22b6c20d8a5d02262b742428ad915b602ec21f842b14fe116405584670fa1019e5478add091e1244033811b00be28d201ec03d15bd046e06b8adb00e230c4334866b0c7e300c08d8a0f006a394c7118e15072a0f0c5698e3115a9046e06b8c310cd2195c08c8a5d181e27642178e7115a9019e53f809d151e2b6c56e845900ce283c411803713ad019e56d8a7f15ba11645478067023636b468483e90fba000c282411b951e29fc56d8add08b2019c047837101ae08ec1f7811b00b6003c019834b02e62b5208dcadb151e29fc1b88add04760fbc22c8067011e046c11e864515aa392c5d980f513b108f654780711a2a28d208dca7f02362a3a11dc459126e0edc11d8645074a2b541e58a348477027406b8071146a17b456a842f02e6001400d411b95ba0fbc2968891113e2b54322842f00e2046c42d8a35007a2212033cadd01ae109c2c98e4d0cca197c51a80330d5211f41db806683b7)) (q (ReplayFast.packedGroup 6 0x1dc03880839256020c49c40a9803e00644e2835b0012126c24c80230d66112419f401f84d626ac491801f033606740548989132e075c4de8063803200ce4e28419138d006607780190066264413589ab003e10d471a89cc806700644918197032600cc4d58989139a16f421a843704c60dd42604033832e26ac71b89cc80330064019897504a6127424c8063132205fc33d866901de00245068e3f138500660198253093a1264031899102fe1a1435980190936109c21b89cb138239441a089c3076e0f0c49c8d1509fe049a019c253093a1264031899102fe1a14359849b0066109c21b89cb138239441a089c3076e0f0c5e889388067094c24e849900c626440bf867d0032253424d816f12d2026c30b80330072352449c406380c625d424389ce815b107c4e340a185ee265a031c273137609ac17c89aa809f01fc03e89c3132e068449a401f9246065c0cd8991139a26241388275033d00760ca89971196273200cc92301d1002624e8499003a00244ba80dd01c6035c4a689ab12b60064129826b1722264468e801e803300244ba80d712b603744a680e3135603944e280d3124602b2004c0090032033c4ad80d50226253200cc009003226ac06f80d9129a1c044ad401992d200644a680d512b603844e280091246013c04f8128809f002414840198012006424e849b023e271c49580370e02256c06d809d138a0114319804f073a12144e1401f893a125c03140098032007424e849904a600244e280e101b6039c4a6895b1356044c050826b04da25a44c8817f0cfa300c00f4063844e0904031401f9246047c4e3892b006e013c70a8395073a26f44e189630489002600f895b01aa25341298019093a126c089811f138e25a4495809d006e011400486330cba385406289bd084e22020eec03703a7047c49541cf822625a2031c1571311007e129801d093a126c24c80631272007c04b80a5014225a44a6803901be185c4d5867d04d605fc4c8401f84a6007c00e80d31246127424d84991b460ed45c38427086a2704271833f0d8a1a0c0bf81ce80c7007c00e80d31246126c24c80850a1a368c1da8b87084e10d44e084e3067e1b143418063039f264413589ab1722037c4a64063893a12640bf825300c6002c5c541b98b4a146415f86d31df106d628c8223188d069e31a8a0c82d300dc03d816882eb0b941428910829f0b940db82b906f10136431840508d62fb4224804d046a1b8c235837b039e01ec39786f50dba2b441ee814f0902253a0a7c7930d1a0132057c2d11d4101360268793015e240c236851d029e0b142f082850e7222ec36b857b0cb5053e3c9890308da14742e3841d08d102be480852903a60ddc4148821057a2342026c7930e5e1bf436c8425015e08d437a86dd15a200dc192846b080a07743718bed06f6073c1b0807b0a3e125c2e6814f02ea01345fb8667036905d639786fd0db208d437a86dd15a211ac20281dd17da0dec0e7836100f6253c3158636829f1e4c39786fd0db2109405782350dea1b745688037064a11ac20286e317da0dec0e7836100f6147c24b85cd009a199c0a7894f0c6e18f435b83e5077e0eec07f8625062606e430c414f8b9a125c202837b064a147c11a86e30f2611ac0e7872f0dea1bf45f683610db21b745688037084a02bc0268667029e0644363873907b6129c0e482c902ea06d40f386250a76069c2358aaa834f0cb46b9890d034e242a0f3cad1036e03fa0dac6dd15a20dec2e681e6809b01ec361863907ca01341df83bb0c4a0c4c0da800883cf0efc07f81b70c490776202846b064a10940708420834f074c294856c83031a3447541598d1a2462066c1b7041a0c9432084af0df61bd417b8bc880bb06040a5405783121fd2023c2d9008d015613280bc808f07e41c6834d03ce014c112881f0aae0b7429b81a700ae015475b8d4f1cbe0b4c2c085850b0e0b842ec81ef008e3a7c310883b19aa1c145ee8017066609e4066831f0aaa0f7c18d805d0879011e0f781e705ba3adc2c385d905a6069c02b8c4f103e014c72f82e1071a155c6a78055069a08944978159008e1db428c8d5107b60f42023c38d03ce397c170834d008e017622384d2808f079c1c6853705ba014c0d382d3022a155c40f81ef008e00546a789a7125e04640ee84dd00b9056629b81590aaa0c6c1ef415984a2161c2c081591332005c4d3802b063e0d3a0acc587002a05641a141ef83ce0b7475b85870bb216046a78537034e015402b81c1044a0e342ab85d103de2ec4128823d0b76337c46d8ce2847b079c029838d0aae08940e081a700ae015416e8eb70b02161c16985d903de2ec408a823d1bbe06a45cb83ff091908f66a781e700a60e342ab82250382069c02b805505ba3adc2c0858705a617640f78bb104a204542c28279054a0d1c6e1823c868f155c24686db08790a960668e09054907be66a85c1173a1c145ee8db704f20d1c06641a783ce08941c6855705ba17442ba8cd5017220ec0e0853703de069c01880910261017602e8aa314b61074550434d83ce14dc01d8828868716041a6802d1bbe0d0c1a7c0cd04f10d36018834f018e11443a540478aaa011c1ef41f98c1a182a0f3c1e70076182a0f4c8cd10d222720f3cc810b32079c3d588690f15079e0f38c810b0a168c1c6853f05ba14540f4872f1d8a) (q (ReplayFast.packedGroup 6 0x2702032c01912b60274019404f809e047c4a6404f805227144e3803512d2013c00c895b0012272c22c8c0f0542197c49c86a90156393a027c0f9003a26f41b68e46806b00744de801912b600d421389cb085e27046e28e31176614c408a8ed4806b00644ad801d137a044c4a680991386127424d8c0f0cb2185c02789c11b8a38c4298811512563b5401a8e5b1271013e24d84990b5100a6014897501a6253400c895b009e02740e7404f805225d4069894d00a2013c08981dd12d1014600c895b0856272a027c01912b6127424d88650c2e1962019c075003a26f400c895b0012127424d8617006619641db83bd017e27042138bb28067127424d8840805303644e1807f06c200744de801912b6002409a86690d7e008c4e08e31072a19c41db8bb3084e389c300805112d1008e24d8499085a0cfa00ec01d0065007e4d580a11311007600e80ad129900764e680f50046270c5b48997003a26ac181848512e9007601189c30936125c00e801f064e03d433f808f138e0e7c4954023892e126c00e801f064e0e644e3401f81ea127424b802106ba0d5c4e189c116d2265c00f89750152024c33e8e1d0cea26240aa81cd03a5007e07a8b69132e007c49c83870105007e07a8b69132e0dd400c895b003e13841f889ab00e6264200fc49d0932023c495801f132208bc0be401f8996013c1f98028803b1aec35a86bd0d0618fc32a801d06aa00841af835d138a270c4e6801f129a008c044808f1272308c495404f9cf60054418401f8cae007a011c01912b6127424c80f509c20fc44d587231321007e00c895b1bde22ac129822704fa0a3c4d5401d803a25d435a86570032256c00f89c5015a253407a802300fa01fc027808b132e270c4c88969102e01944d54023815a253435e801f138a002401181910102265c0ce8199135626241208b96810300644ad80090d7a008c0c8801f138a02b44a680f50d6a1afc49a89c3010224e40438e4b01b5020600f89c5015a253407a86b90c6e1ad435f80df1382020404682e91255037e24d8499077a0cf200fc01f083a2532045c07700a30464495401f8d6a00744ba801f12d200744ba868f0cd600644ad8119104624aa00fc6570032256c2af89ca803b1ad400e89c5083a007c4a6401d8d761a0c05486b90c6e1af435a801912b6002424e849b090a270c06f806d012202140458023132e24e4495801d033a06640288035132226ac4c481c9008a046c04c894c81bf12144e180f90d761a0c05486b50d7e00644ad808101b7270472c89ca81031af400483671c9606440118075010224e44cb893f139902a600c895b09320d7c1ae8357138a270c4e689c101f2024c11887d71c3a26444d5858b1311007e00c895b093a126c08f8113125625a401b809d0089006600c801f0e02253200fc01f015a26f2031c483139d007e00c8701003e265c03180eb19ce32240548677139a002c0088013129a248c06d89ab13aa06740508e79131102a600c80631912002c008801319ce03ac05489690e0225344918651139a036c4d589d51cf2380c4c440db881a0a5410d82370b723292031c0a912d20064380894d003e265c4ba80630ca22fac1818227052226aa031c0631386006424d86c101b632442138437139639444e040db80321c0406c89c481530064380894d1bea034c4e2406386d6007c4cb806312ea02a406d80ed0105010624d849906b6010206dc0190e0200c43a1808f024d02f618a83c91a8238f42658147078a0eb2054c01f132e018c4ba89cd0362020e18189aa80c70dac00c80eb17fa024c3808063015226aa031c94d0932125c4e681ab046226240318990803f007c09e89cc803f007c24689c301de0db44e681af127e2f6449c808d1256114c24d8427086e272c4e0898b0c923942031c22d0af9007e04880eb003e00c40d789cc803f0dbc4e640198012007c4c8808301da018c4de8019032206544e6899717b20244043808d12ea24e4344892a8033018c4de808301da007c4c88019138a094c004849d093612640bf86850cf61a0c35980bd0352036c4cb80df13860d846a18629125601b403a836312722704071cd15076e0cf206fc36b012a304a06dc083017a06a4129849d0932007c4c8817f0cf6018c4de8267137600644e280091d06270c1b58bfd05f625d205ec253093a126400f899102fe19f433a8063137a020c0768019138a125c4c48389017a0d844e189cd16d206c44cb8977039a24aa062c6751806125c7388e3112560e542a440bd84a6127424c801f132205fc041868300c626f407680090c5201b4054c5671399020e00c89c501062534054841d137902a64d5801f1322065c129849d093205fc33e8675010625340508989060227341b784b71cf2005419740a1893a125c1168156810727344918063137a2e44006c36f017a00340d584b71c85007e4e68273137609ac4d580a1018a031c5b489c3003e10ec4e080a900ea01ec041401f8032271406280c716d2270c1b08427003e069413989bb04d626ac13a82711246127424d8499092e0b6c1d38b910eb625344c4822d02ae19cc35f833f13820be45bc809112e9031613a8019138a248c06284e3172203664a680d38836271a062c27504e2248c2c280c5015227041b4831c818b09d449180c5138601fc2678974818b06941b98bfd12ea) (ReplayFast.packedGroup 6 0x1f60d685f880f70a2c146803080ef32842b38c5a80e7358c2544071928e0a44580406f83f63aca036c535070a31e43378611023a1052034cbf319da379c296806880cf0f041dd8a40801b00343b4406589f60f440a187c480c7063401e40619142011c00f87fe80bf18441408782809b013447e40519d8e0cac1b5848a809f16b4203891d0e66178427484ef184d012e307870a808b183c2e7404185a20804092403985be1ff400040359ae6204c2b940338b5e149a014c0bb00dd008e307869c8043145c2c8401b8862104a00cc5531479004e531822b1601003612a85e48017232c5b4848a800f12143f84001800200140098b12800b002c53a800114be03540028a9b0032001c09a86690cd6195c3268c0f1bde22ac213827f15ce38dc58d4007800a2a6c00c800b14ea000452f80d5026a07c433480070cae2c44607842716322c54217841f161e24245864007800a2a6c00c800b14ea000452f80d506b22c3c58d81350cd2195c6078def084e001a002cb151632121458880f9001629d40008a5f0132035420f8139161a0db40188191001a2a0c0108b0f06b205cc1dd842f000a006c5b7402196322c540068a8308b238c46d68772801b2c5458c84851622045450987b31b5e28fa000c001001a002c53a809d004600845888001001629d42428b130f5e2192011c6590cc6002c53a809d0002047c5098037162a040422c8b1880432c540058a7500422a0c04e80011632116408f8169142500860898000801b044c5414001891e00042138b19001629d421784c3161d001e129800b14ea38dc5ad82b68003002c53a8a9b01ae006409a866b180619a432b848f01ea389c0618dd71506025c000800702322c542488a131c2a0dc43008b0d072a3b1c05c8963071e089c22983951c621d4c5b584a71d8e00543358675001611142dc800d0042055c58d8ca515510086129819102f2062c558400b801612440118b1301de008471f401980fe0064588402380161c32010c02100161242010c00b091e109c4e88437089e2c3c074803500162a6c4e880e914be03740778019004204d402f81310cd219ac51f808f0d7e18fc3268061006208440008b0d163602c4499867f1859006603e807700e200a45638a13147e0fa400c4021804600840198039076e2c6421b8b0f078628fc68a84ff025d00e6005848f0042002c704812a806b002c095403380162c6458884930776370c587402980ee01c45098d15147d008e005848e804327445b083b7163200845888bd1147e0f0c587843b003900865b0800b16320f6c1dd8b0f086e124a005c00b09162c540058b130836297c0108b1500162c4c4e88419161a0dac635801c8043002c5898b150836297c07589d116da0fd45c88419003a1c045868319051604ea009ca5f08362c52005cb15001603ac5b08a5f083e38e4586400b890a2c440758b19084e113c21b8b0f0016008c70381b11635002e5738435087227440148013001608640104029963212145888427086e2c3c4e8802315ce10d458a80eb0196045416d8a83020a2672011cb1518aa284a010cb15163203240528a83020a116427d401d96c20074380401f8392062200ec2db1721006668589d103b207841e38d14801b11ac2388916801300344e280d900120036031801e80132714006800912550036028801f003a26f400c895b1ce2047c08c89c112ea25a41ad80670045002600f801d137a012c0048989001a06a4010400d809600244c48029003a26f400c895b1246127424c89ab0066273469184b7002a0c6418a814502e2194c4e083a7001a0d6c01184c90d8a26443418722806700744de80131a462732014c01f003a26f44918191004226ac0ce8197139a265c4c88d230026075a010c0f31a7a028c719812c801300744de801f06d600240cc819b132e26ac04a83448013273400f801d137a00644ad849d0936126401089ab001225d404980f1022625444b48991013a00dc30e858a8013014400f801d137a00644ad8009124601dc02080c31382094c12c80bd13210086028801d137a007c1b5800901e61f5c2708b6912ea01b44cb8041026a2704062866a803f270c01a897500fe00a44e2801d137a00644ad80090936272c010894d013204d4334866b0d7e195c33a82691bae2704213801e8043270c01a8975004224ac00e89bd005227141b6801912b603d44e38e47128500864e1803512ea00cc00e89bd007200a44e28119129a00644ad809900122834334866b0cae19d46eb842700ca270400fc315176638c41db83950ce200844e68d231c6e007a01cc033127200e44a6801912b6026401a89751272270c00e89bd005227141b68009141a19a435f86571bae109c02289c10e422eca022c35901bd00e601a89751386002408c892b138e069c72a4033938600644ad8969013a011449c80390065011601a89750032256c4b489c300fe00744de800909e613e402780371256011433189c71c4e28346fb84270cd21a1c03289c11766272c1db845908fe1a9c0814065938600d44ba8009141a19a435f849b09320d64071404f8032256c04e849d0936185c022c66b006a25d44e18009141900d600e89bd005227141b689c30032256c004849d093603e401a8969013a013c495807b006e185c022863300ca24e404280310322189c1ac8e2d098a)))) (q (q (ReplayFast.packedGroup 6 0x112420185c9007e1f2c155879f013a18bc3fb87250f1e255c10986de80db11b43b94067884e2cf4001889f10ce1f92031c05f0a96011412e876d0c8e1dc202fc00f0ef501765e88ce50929016e4df810f0085015e02d883b0e52328402b405b807a0ad439e82fd153e2bb407b8057052e01da02bc4dd164500e6007803880a3042c6254047948a019c52183c31639003e0518047041e003a023c047009b0804017c9570079003e051805717121db402b80a3015602c463c80011712011c026800f07261d4c1998d73092a00bc6ef820700c5003e0288057014602ac63c85eb0a26140427e8b89008e1df40268d0b00be04e402d800f06620f5403684790f9601743e3406d967e2cec1cc8b2880c32c1454084591601017e02b804d0162028c24a805f1bc2023446c405f81462e24023806d1875015e02680a309220b54023877d009a02c405580a30246017c2fd80570705017e09982d50efa02c4030805f03aa1e8a030c12305aa011c3be804d016202ac0518061015a0e4a030c3930666015e0178207017600f2026c0a300a2013402382d5106a31e440a81a301fa02ac3b6846b00c2080434d404d808e1df43b580b1009a0fbc1fb80ab00ae1fd443480a503d1015e055881301620144051886900be11ac622404d8162028c0558051009a2e2415a83e900e61df402b876a80e7014405880a30156013411d876b015614d41ed82e5018237743fa405785ca21a449e88a9116a20141be8521036e1a92026c813009a11ac02b8b26809b0f6c02681e9013e0794039807d090a223c03d8810813f233c43488a080af0c9402b877d013e22d2039c04d03d201f4039409f90d2239203ec2e51bba07a2039c88f013e2042030c7f51d821d8202ec3250a7e168c5798ec505ee01ca028c04700a202ac0518281014201f416a883505c231e402e88af1166018457988b080bb01743fa82c30001017602e82850b4624446c8882a81431dac02880a305021f84434878880fb028c16a86ae80db03d44a4405d82b220b2028c0ab01460a0405b806d008e028405c852907720e3c0288cb70a0e01f4005881f017a123c22380171a5e042414288f715dd005e1c8850f0b0e023c2288c0b03060f1448d80c900ba005a005c491091612e426d80f9001502f60518c1b022e1c5a05cc0bd016d028602380a305021d440518281103e1e0405580a3050201b4023881f00be028405f86ab029e1e12052c893029e2292050c643017202946ac80a0817f028c140878e80bf028c02f806080db01b405ec81f008e028c140813f01771de405cc1f5014902de05b804701460a0440f80ab017231e43f180bb1032060444b40bb901202ec3b240b9856a02e405b804701460a0440f87650f6202ee0668792817302ac3f140b781561f8c0518281015602dc4518b890a6a3a641c288ad082a169c224811d0bf60ecc30388b8816f02dc3e0881f0156028c5c48535070a105408e85fb07660c845aa86ff0d3205443468ef511d502de02387648163028c14040ad86663a0401a40ab8146314a054c2010a1600f2051c03b008e028c3a740a58ea205d43aa40a3814a168c0fa851b01460b9c13b40a3814602ac17080a9059e02b4422868d0ab902a6054876a815b02a46c1876a815707d405480a31b8e35643a688450c4614bc08682b5060a0a146c18e5d110502a617280b10c2206ec42480a38146029630887788147028c08682d50149028e28d85a30146085405487bf04f61c4a054c0a9014602ac05680b19b8e1d2437387be815b0b9477888cc81570e5c3b540a98146146c0fa85a304860b3a052c29f0ed5028e3ba868d0ecd0286449830f0c11027e2d1853f0e2a1b1c60b871313f502760dd87ac807f16c401f4099937e184a04bc38b011d02566578800811f1184427408b85761daa044c2cd0226021a014c02914de29c42148a6c810708041488082810b0a444a38084810f085c1d140858402020e4ab81488103247c0b1407f8dca1df203ecd75172615ba03dc53f02a20ca41834031847e0d240a08b4307a2352c246402b806213844aa4027892200960128027004a085c1fd896b00fa00b415888f906962552012c0250ad6122403d802b05fe0fbc5de850480f70ff41fd807b07ee0fbc46084890aca15ac015802500fe1414178808080ff085c1fe83fb00f62a74015c60f0056009e013848e805724842db82170746044c05b82b11a8e00ac1568ea50a060d2c47c808512aa25aa012c25d0106085c03f82b1004a175c16d80551816056c04340558bae0b6c10b82b116f601540a58087821630fa041c08300ff027c2f182f100fd0216017837306d605b45c6824880ff071c0e28c9d020e005c0878025013e178c3a18217188216e428180271182302c1fb843f062a36d4126807e81032c5c12682f280ff1ddc3bd8769099a1df2016c113125a06a4125402b842e025403e81fe804b0094013807f01ee123a012c025005a009c10b85d70ac215942b1807f01e601ec076824f07de00ac2738b8f193e0202015c0ed005607040e2818702da327c3a0843e81070bc45bd4081878a10fa03fc0b7124d009e10b8027049603ec12781a91815009e07a8c0b042e03d403f8027090623e40d88954804f03d41b8802704ba114a013c21705622dec089802701ea01fc1b882f100f6120c46c407f926a) (ReplayFast.packedGroup 6 0x1f2202ac5070a1e16f42228441089e30d4471869e80a311843b9404f8a460cec3db404d8fb6163c3cd40498efa168c02f87790dca22fa021c2d1003e1d3a018c4f50be22d22017c73f0e9a2d62013c2e10005008601082c70e9d008601085a3005e022c0138c4b169e082417084ea804f0b14013802f0042022c19d81c1056a03f401880430f0500be01782c5106e009e045802706fe0082013c08b067600bc15a821d00a2009c024816b009a2174438838110dd01360e085d705b601540af8c3e80930b140178027106d010e2918bbf08de0f646548bc50802165c3c684bb0f09009e04580210bde0a4c07e833b117a1db2010c08b056a0084405833b052603f40178879117a1f02010c03b005e022c021887906760124752816b08da022401380210bb61ce436b848f088e1a044638b671185012616281528087022c0038921000900c617082e71b021dfa017c08b056a2ef2014c10f052500961768002803711dc027400f88da177a006c3ef0061002e4df8042800726fc5e58779000a00344df8059107a000c02e800b004a003c09c8123040a007c0d780b4801726fc00680430036002a006c025022a003200dc9bf107a000c24789bf17ce20f400782d700be1dac3b887770ee61d9c28b85b103bd003e4df82af000204e400d800f137e2f9c01f820510761ca40b282e3164500364df8be7004a001409c81170002003c00d800d0c060b8c02b4025937e20f4001848e801b0254453400b937e00ba002c00500be001c4df872700b61de428b87710ede11d43b9400580be001c4df805b177620f4002854f088e00fc100833b05a200ac00082c500161f743de84ed0f1d002e41787db0f7613b43c64005937e001424740078b6a26fc003848f00061de42db85b5137e001c2478c91009216cc01382910046227c4a381da800f01342db85b519ce01242d9800707de0fec242835100160b34012400b8522251c0144007809a16dc2da8ce7137e01242d980071b5e022403382910916227c0e886e903b5001e09c805b009a00342ff89bf0b6e16cc2da858d189601b421182910916002c0038ce5113e01940e886e900c1001e0338c43000d01b644482030621019e4df83ef1336122a026c04d1b5e16dc2da8ce7137e012404481150522251c508807114e62c1451e87b308562bec2428afe809b26fc2c68c4b009900362db8067001a0a4414b8c7317e900362db85b300ce2dc42c689bf0b6a332c76780d10019019e4df806d04be019c302406d937e00f42db829118e62f2c4ab4067822e323a013c2cd004d01664df8e18809316d43b840418dce0c2a01cc27d112a0c140a681f3015d00b62a5806e801f003c17a402b801e093200ec00f13c5006e00784f08033003c04c4013801e167a002c013000a26fc6348ba70b6a241c09b8066802726fc1768005174e3394634825d0b6a122c34b827304de006400989bf05da16d45d38c69000a122c34b826704de024c6728bbb0a0e142427e825d0ba62ff41ff802d003600ac205801c805b04540168041114e00e2015c1370036047c5c880490aee00ac040401b860204bc02c8038803316d44df8ba718d2122c34b80931776141c28484fd04ba045c091804900262ff41ff83b30e8210f461f81e30da9004e41d803e800b003c00d825d002626fc6128485174e339400c87e900e60aec00240198036004c4df8485174e33945dd850918d209742f78cc90f3e01b408f808705220a0c08a82b1014e044400c8b0115f62a046908b0480db26fc00d8bbb04ba00fc020c2010122025200dc013137e111c12e813305c20ad4036890700ed004e00789bf04ba006c009804100d9004e007801b137e309422784851776141c12e8005027225ac01f82010dee0254631811f048e09340098790803726fc2428bbb0a0e097400d8c63040200fa00dc01b137e113c2428bbb0a12022c15a8517184a31a45d385b50ba6332403d80fd1bea044c08a82a90a660e8c1c982910b1211b436f801316722cfc3818711031e070c44c407b856a0ac42c38595042e098403d858909f611c4580407b928e018200dc9bf184a12145d38ce517760974002806d02460a9c66c89e900360b44054401b984a111c6348ba70036003c1268a00803716d40e88433003611b403840778f3e0a0c396406d84ba01b43bc4073801e23a447088d708da1392036c9bf1776048c4f4844f090a2e9c6728c6900da003c43d886d10c2074419a81b880db26fc5d38c690b6a0ad43b5806d0a660e4c42c817b10bd01b600789bf174e33945dd850909fa122c227825d0b6a309463485d30bde0ad409982e1014e10d421b8123074e006c2cf806d05d60b7c4b5816703d607cc03981d110d501ce00789bf174e0744184886d0d5a187c256406d8916048c67280cf05da01b446589af03d60212036c00f05a2020c1658b4080cf0d94245404b87ee152c02281af0095018e26381ca807f018c01f800f0ef21dec4df8c690a2e1dc45d387770ede06d43b68e990ee611b44768cc507361cea01fc00f0ef6112421389bf00c631a401f806d071e131c02187eb07f20d4c03387e511921f2a033c9bf18d200f400181f5091e2cbc08b811503da1d6201fc9bf18d2112401e8063007e20bc3bb403f937e31a4224803f0fba01cc4df80670f9501ce4df83f8807f26fc63487e50932)) (q (ReplayFast.packedGroup 6 0x34001805f000a00842e485ef0b4600a4168805300121dcc570846f0f2a082c173800b1d5600e422b857e801b1d3c008800d0efa017c5a880158e721b5c49d401180be1d3c2928003000a005402f400b80be0b9c0028021088600bc3a286990c46187c01c887d0e9d0016002803b00be008400080430005001602f8021000a1c7c2d6800a801b001c3b34005800a000a003c00300be17f43b9846d059a17f43b9805f00420004022800d0075000e3b580070006017c0108045007611b4006c01b0ee1001e00387728007004400c800305c2017c00682390ee10036006874f00be008400082d70ecd0066006874f00be008400082d70022017c010803300060b8463484ad007e1cfc0f98623060a0a1401540118efa017c006874f0042000416b805f003a1d9a003c05f0032001c00e877c801700443b840078032017c0038517041a00840138be501fa002a003c01900be1154003803b003b083401082e505450066006874f0032115400f829b00be00840208007003a1d9c16b88f50075007600c800d0e9e00dc00e402380be00846178b4d0f7100663b3805f004200343a782d70031007e14d82ed000606fc00f805f0efe008c3d0832300221e62011c29b0049007e3b4805f00422354006874f05ae003e01d8000801b00344df805f0392007c00780230ede31a4023401f801a26fc00f400d80be00342a6803b003d003602f800d0ede06143be400d8efa012402f8b510e662d945a3802105ca13dc37980fd1e061dcc00680308093017c5a8873316ca01240e487e7008e0b943b786f301fa00443e988c51e061f6a024c05f110e1df2023c05f0e9e06dc5a8873b0e6614940c280470fce207401d8006808f26fc00385e90eed011602f8011007500162ab80048033155c00c4015802a1de2007c00f0ef100360068778800f001c3bc403980721de2020c5c50ef100f60578778806f19e43bc402380461de201ac4a30ef100ce12e8778805b14b43bc4005805a0014008805e800b00143be402d800a1df4002802d00631df423b8770805b1dcc3b8847b0f6a1dba00cc019000100ae29e878c802f11bc570400f800e1154007801700420004091802d076200aa016c5070b9e00aa00bc017144600b459e8033001e00f403c80210bbe000439c811702421a545428a63013600dc71680e10c6e18cc601864f0cc206f407f844b1dea066431340178246005a016c00f090a12e438d80f9088e00cc00380210002048c1d880350c2a1d3c0168030806b16842d189210f8100ce0078395002e00cc07c84850ae6048c1c9813909b200d2019c2b50242001c2378ccf0e761b2459e8a6309160f6c20e83a0801f001c019800f08de01045a08569091501064658b408067008400083f7012204dc09183b10d2608a426d400f80420004003802103e604cc007873f0c460c34184828505c21e0c00182cd04ad003e010800e80631f0400888c510b500564df800704ba1be44df8021000217242ee8739059a251c1488771136a101c3b38cbd0ed1004e4df82d10001001e018876f002a004c02f8471188e1ccc5a386470fa200cc00387d90a8e2e8c17087350c5a1e9a003c9210b8a001c0fb40338b42168c49087d88063005402f80130d56191c3e840178042000200ac05f04ba00443be401380be00543db8013002e00443f0401787ee005c018876f1766124467281d080630fac1b78d0917a60fac0d7896a802f2e543e887e10ede2e0c18b874680271edc1fb85570a962eec001804b008a1c2c0348ec90026005c3e6876f0fa2169c3ed8d37067215146288a4b165a0a1c144807506ba2fe200bc54b008a0fdc001804b00d23b243b78b25148e0f04594401380261dba00ac015002e018c3be4017802a1f0449085c5000e1e54119876a802b1aac00a876f002e1ccc5a38b830022216a00bc015004200042d18cf90eae0b4416b829d0ed6319c3c140158ede0fdc29586311a2a3a6438c801397660742008c011011e004c00a80210bde11b400785790e661e5c36e8b47121e0b9c0fe85af17461e943c284f50ec6117200ac0210b061e6c3e285af0a8e00cc46a8c5f0eba013c3d440138022023c01085ef002a004c2c1879b009a1d1430f88d519f2335c3d4875d01661f72009c0150022004c010800f0e662d1c2c78768802b00440068349028212ec21f840d191200642474013802200842f7879d05ce07f42d7878d117e23543f2885509ae14443dd40118022004c00b4011802200543b740138022004c3b58011004200c45e087450c3e003a018c21d008e150c24c80110042172c1708031199e0dec29187330c4a06cc46f82b2806308fc10e8ccb0e9e01243998b470b46004436e80310be614942e5804101fa116c15987770eda135c0d98e610ef10126010804719d5010610e801100421db426b800f08ba1de439d8ccb00821d3a023c46d0021005e11f8776802b00842368578802716ac19b40118ee601442de80210baa3a6404b840908221cc45ae84a5020a14040098055018e004400a8017097a05740b082990e9e088429285a305c22f0c4bc8c5e802f1d044e482c0802b143c20485d5094a087c2de84b5002e052c6ff8d948023143c0088015081e12d412d40178a0e10242ea84a500aa10dc2cd850f043e00542f784b502960bbc03f804900d605dc00b85f7008e) (q (ReplayFast.packedGroup 2 0xa14000803500163aac18281f3007a058400a80228017017c010800d00060b4400740018012002c00680030052017c01082d10ee600043b7803b050a11e42a385c28017000c10e85bf00190026006800300be00840098009050a001c148800d0006017c010802905a2014c43c80170f8100260038291050a) (ReplayFast.packedGroup 1 0xe1d9c002800d005a000c0e085d7000e017c0108009043a08940298ccb05c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20361 : (runProg 6 (evenMask 217) (s20361,get4 s20361 0) p20361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h52 h64 h78 h79 h87 h96 h106 h110 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4053 u15 15) u23 23) u79 79) u87 87)
  have u66 := (R (R (R (R Z4054 u15 15) u23 23) u79 79) u87 87)
  have u3 := (R (R (R (R Z4055 u15 15) u23 23) u79 79) u87 87)
  have u67 := (R (R (R (R Z4056 u15 15) u23 23) u79 79) u87 87)
  have u42 := (R (R (R (R (R Z4927 u15 15) u23 23) u79 79) u87 87) u106 106)
  have u60 := (R (R (R (R (R Z4934 u15 15) u23 23) u79 79) u87 87) u124 124)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have good : Claims4 f s20361 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5077,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1230 u87 87) u96 96),Z6719,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,Z2083,(R Z3258 u111 111)⟩,⟨⟨(R u4 Z353 4),(R (R Z5312 u23 23) u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u60 Z1398 60),(R Z7352 u64 64),(R u60 Z1398 60),(R u60 Z1398 60)⟩,(R (R Z2426 u15 15) u48 48),Z3503⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5704,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1620 32),(R (R Z7729 u64 64) u110 110),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u117 Z2740 117),Z3784⟩,⟨⟨Z945,(R Z6338 u111 111),Z945,Z945⟩,(R u117 Z1900 117),(R u121 Z2930 121),(R (R Z4938 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5137,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1277 121),(R (R Z6879 u52 52) u110 110),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R u42 Z2157 42) u58 58),Z3337⟩,⟨⟨(R u65 Z415 65),Z5359,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1470,(R Z7466 u52 52),Z1470,Z1470⟩,(R u121 (R u117 Z2544 117) 121),Z3591⟩,⟨⟨(R u78 Z690 78),Z5871,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1712,(R Z7784 u111 111),Z1712,Z1712⟩,(R u53 Z2760 53),Z3854⟩,⟨⟨(R u68 Z1002 68),Z6474,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1945,Z2999,(R (R Z4965 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5213 u23 23) u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1328,Z7002,Z1328,Z1328⟩,(R Z2238 u111 111),Z3384⟩,⟨⟨(R Z517 u3 3),Z5446,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1509,(R Z7642 u64 64),Z1509,Z1509⟩,(R Z2634 u52 52),Z3645⟩,⟨⟨(R u1 Z828 1),(R Z6086 u110 110),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1791 u3 3),(R (R (R Z7851 u52 52) u64 64) u110 110),(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u53 Z2809 53),Z3880⟩,⟨⟨(R u117 Z1058 117),Z6541,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1986,(R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64),(R (R Z5001 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R (R Z5256 u23 23) u87 87),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨Z1368,(R Z7161 u52 52),Z1368,Z1368⟩,Z2320,Z3441⟩,⟨⟨(R u4 Z561 4),Z5562,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1553,(R Z7693 u110 110),Z1553,Z1553⟩,Z2715,Z3737⟩,⟨⟨Z897,(R Z6226 u52 52),Z897,Z897⟩,(R u4 Z1836 4),Z2893,(R (R Z4917 u15 15) u79 79)⟩,⟨⟨Z1118,Z6630,Z1118,Z1118⟩,Z2046,(R Z3182 u64 64),(R (R Z5035 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z5087,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1235,(R Z6761 u111 111),Z1235,Z1235⟩,(R u121 Z2121 121),(R Z3263 u111 111)⟩,⟨⟨(R u68 Z367 68),Z5319,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z7422 u64 64),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,(R u112 Z2500 112),Z3527⟩,⟨⟨(R u78 Z632 78),Z5748,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z7737 u110 110),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u117 Z2745 117),Z3801⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z6361,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,(R u117 Z1909 117),(R u121 Z2936 121),(R (R Z4944 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5167,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1299,(R Z6914 u111 111),Z1299,Z1299⟩,Z2194,Z3352⟩,⟨⟨(R u65 Z428 65),Z5369,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,(R Z7530 u64 64),Z1485,Z1485⟩,(R (R Z2581 u52 52) u58 58),Z3613⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5986,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1744,(R (R Z7816 u64 64) u111 111),Z1744,Z1744⟩,(R u117 Z2781 117),Z3861⟩,⟨⟨(R u68 Z1010 68),(R Z6492 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1962,(R u60 (R u57 Z3003 57) 60),(R (R Z4971 u15 15) u79 79)⟩⟩,⟨⟨⟨Z225,(R (R Z5218 u23 23) u87 87),Z225,Z225⟩,⟨Z1336,(R Z7020 u52 52),Z1336,Z1336⟩,(R u60 (R u42 Z2245 42) 60),Z3390⟩,⟨⟨Z535,Z5521,Z535,Z535⟩,⟨Z1518,(R Z7656 u110 110),Z1518,Z1518⟩,Z2648,Z3675⟩,⟨⟨(R u65 Z851 65),Z6122,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1808,(R u117 Z2833 117),Z3884⟩,⟨⟨Z1076,(R Z6554 u110 110),Z1076,Z1076⟩,Z2009,(R u57 (R u53 Z3110 53) 57),(R (R Z5007 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u87 87),(R (R Z5263 u23 23) u87 87),(R (R (R Z332 u67 67) u79 79) u87 87),(R (R (R Z332 u67 67) u79 79) u87 87)⟩,⟨Z1374,(R Z7226 u64 64),Z1374,Z1374⟩,(R Z2346 u110 110),Z3469⟩,⟨⟨(R u68 Z574 68),Z5582,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1566,(R Z7701 u110 110),Z1566,Z1566⟩,(R u53 Z2721 53),Z3750⟩,⟨⟨Z905,Z6253,Z905,Z905⟩,(R u68 Z1854 68),Z2904,(R (R (R (R Z4922 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1124,(R Z6662 u111 111),Z1124,Z1124⟩,(R u112 Z2058 112),(R Z3207 u110 110),(R (R Z5052 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5103,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1253 57),(R Z6838 u64 64),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u121 Z2128 121),(R u112 Z3304 112)⟩,⟨⟨(R u68 Z377 68),Z5329,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z7440 u110 110),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,(R u112 (R (R Z2504 u110 110) u111 111) 112),Z3559⟩,⟨⟨(R Z651 u79 79),Z5816,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1663 1),(R Z7758 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2752 117),Z3827⟩,⟨⟨Z970,Z6409,Z970,Z970⟩,(R u117 Z1917 117),(R u121 Z2942 121),(R (R Z4950 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5193 u23 23) u87 87),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R Z1310 u58 58),(R Z6970 u64 64),(R Z1310 u58 58),(R Z1310 u58 58)⟩,Z2210,Z3359⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z5393,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1498,(R Z7596 u64 64),Z1498,Z1498⟩,Z2598,Z3620⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z6014 u110 110),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R Z1763 u66 66) u106 106),(R (R Z7829 u64 64) u110 110),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u117 Z2785 117),Z3868⟩,⟨⟨(R u68 Z1016 68),Z6510,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z1974 u110 110),(R u57 Z3013 57),(R (R Z4978 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z251 u2 2),(R (R Z5227 u23 23) u87 87),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1340,(R Z7026 u64 64),Z1340,Z1340⟩,(R u112 Z2275 112),Z3417⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5531,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u78 Z1534 78),Z7662,(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2663,Z3691⟩,⟨⟨Z882,Z6138,Z882,Z882⟩,(R Z1816 u67 67),(R u117 Z2844 117),(R (R Z4905 u15 15) u79 79)⟩,⟨⟨Z1093,(R Z6568 u64 64),Z1093,Z1093⟩,(R Z2025 u111 111),(R u121 (R u117 Z3136 117) 121),(R (R Z5021 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z5286 u23 23) u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1381,(R Z7245 u111 111),Z1381,Z1381⟩,(R u42 Z2365 42),Z3475⟩,⟨⟨(R u68 Z583 68),Z5658,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z7712,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R u53 Z2725 53),Z3757⟩,⟨⟨(R Z914 u66 66),Z6302,(R Z914 u66 66),(R Z914 u66 66)⟩,(R u68 Z1862 68),Z2909,(R (R (R (R Z4928 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1128,(R Z6682 u52 52),Z1128,Z1128⟩,(R u112 Z2065 112),Z3231,(R (R Z5064 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z5114,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1270 121),(R Z6873 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u42 Z2147 42),Z3321⟩,⟨⟨(R u1 Z389 1),Z5352,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z7451 u52 52),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u57 (R u53 Z2518 53) 57),Z3570⟩,⟨⟨(R u78 Z683 78),Z5834,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1694 65),(R (R Z7767 u64 64) u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2756 53),Z3833⟩,⟨⟨(R u4 Z982 4),Z6454,(R u4 Z982 4),(R u4 Z982 4)⟩,Z1935,(R u121 Z2977 121),(R (R Z4957 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5202 u23 23) u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1317,Z6986,Z1317,Z1317⟩,Z2225,Z3376⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z5414,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u32 Z1502 32),Z7637,(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2607,Z3635⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z6061,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1782,(R (R Z7839 u64 64) u110 110),Z1782,Z1782⟩,(R u117 Z2789 117),Z3876⟩,⟨⟨(R u53 Z1041 53),(R Z6531 u64 64),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z1978,(R u121 Z3039 121),(R (R Z4996 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z274 78),(R (R Z5247 u23 23) u87 87),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1349,(R (R Z7036 u52 52) u64 64),Z1349,Z1349⟩,Z2299,Z3424⟩,⟨⟨(R u4 Z554 4),Z5554,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1544,(R Z7681 u64 64),Z1544,Z1544⟩,Z2704,Z3713⟩,⟨⟨Z891,Z6190,Z891,Z891⟩,(R u4 Z1825 4),(R (R Z2880 u52 52) u64 64),(R (R Z4910 u15 15) u79 79)⟩,⟨⟨Z1105,(R Z6614 u110 110),Z1105,Z1105⟩,(R Z2029 u111 111),Z3158,(R (R Z5028 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z5291 u23 23) u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1391,(R Z7275 u111 111),Z1391,Z1391⟩,Z2415,Z3495⟩,⟨⟨(R u68 Z590 68),Z5686,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1612 32),(R Z7720 u111 111),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u53 Z2732 53),Z3778⟩,⟨⟨Z926,Z6318,Z926,Z926⟩,(R u53 Z1874 53),(R u57 Z2921 57),(R (R (R (R Z4933 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨(R u32 Z1202 32),(R (R Z6702 u52 52) u111 111),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u112 Z2071 112),(R Z3235 u64 64),(R (R Z5071 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5080,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z6728 u111 111),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,(R u57 (R u42 Z2086 42) 57),Z3259⟩,⟨⟨(R u68 Z361 68),Z5313,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z7361 u64 64),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,(R u112 Z2497 112),Z3505⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5707,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1623 32),(R (R Z7730 u52 52) u111 111),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u117 Z2741 117),Z3786⟩,⟨⟨Z952,(R Z6342 u52 52),Z952,Z952⟩,(R u117 Z1903 117),(R u121 Z2932 121),(R (R Z4940 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5140,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u121 Z1279 121),(R (R Z6880 u64 64) u110 110),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R u42 Z2159 42) u58 58),Z3339⟩,⟨⟨(R u65 Z418 65),Z5362,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1471,(R Z7481 u52 52),Z1471,Z1471⟩,(R u121 (R u117 Z2550 117) 121),Z3593⟩,⟨⟨(R u78 Z692 78),Z5914,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u42 Z1726 42),(R (R Z7796 u52 52) u64 64),(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u53 Z2761 53),Z3858⟩,⟨⟨(R u68 Z1004 68),(R Z6478 u110 110),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1948,(R u60 (R u57 Z3000 57) 60),(R (R Z4967 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5214 u23 23) u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1329,Z7003,Z1329,Z1329⟩,(R Z2240 u111 111),Z3385⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z5453,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R u32 Z1511 32),(R Z7649 u111 111),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R Z2635 u52 52),Z3647⟩,⟨⟨(R u65 Z840 65),(R Z6094 u52 52),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1796,(R u53 Z2817 53),Z3881⟩,⟨⟨(R u117 Z1059 117),Z6545,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z1995,(R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64),(R (R Z5003 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u79 79) u87 87),(R (R Z5257 u23 23) u87 87),(R (R (R Z328 u67 67) u79 79) u87 87),(R (R (R Z328 u67 67) u79 79) u87 87)⟩,⟨Z1370,(R (R Z7169 u64 64) u110 110),Z1370,Z1370⟩,(R (R Z2342 u110 110) u111 111),Z3443⟩,⟨⟨(R u4 Z563 4),Z5565,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1554 32),(R Z7694 u111 111),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2716 u124 124),Z3738⟩,⟨⟨Z899,Z6234,Z899,Z899⟩,(R u68 Z1848 68),Z2899,(R (R Z4919 u15 15) u79 79)⟩,⟨⟨Z1119,(R Z6642 u111 111),Z1119,Z1119⟩,(R Z2052 u48 48),(R Z3183 u58 58),(R (R Z5046 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5090,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1239 57),Z6781,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2123 121),Z3292⟩,⟨⟨(R u68 Z371 68),Z5325,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1422,(R Z7430 u110 110),Z1422,Z1422⟩,(R u112 (R (R Z2501 u110 110) u111 111) 112),Z3530⟩,⟨⟨(R u78 Z633 78),Z5749,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z7740 u64 64),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u117 Z2747 117),Z3806⟩,⟨⟨(R Z967 u67 67),Z6362,(R Z967 u67 67),(R Z967 u67 67)⟩,(R u117 Z1911 117),(R u121 Z2937 121),(R (R Z4946 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5168,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1300,(R Z6916 u64 64),Z1300,Z1300⟩,Z2196,Z3353⟩,⟨⟨Z436,Z5371,Z436,Z436⟩,⟨Z1495,(R Z7542 u110 110),Z1495,Z1495⟩,(R (R Z2582 u52 52) u58 58),Z3614⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5989,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R Z7817 u52 52) u64 64),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u117 Z2782 117),Z3862⟩,⟨⟨(R u68 Z1012 68),Z6493,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z1963,(R u57 Z3010 57),(R (R Z4973 u15 15) u79 79)⟩⟩,⟨⟨⟨Z228,(R (R Z5223 u23 23) u87 87),Z228,Z228⟩,⟨Z1337,(R Z7021 u64 64),Z1337,Z1337⟩,(R u60 (R u42 Z2256 42) 60),Z3412⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5524,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1531,(R Z7658 u52 52),Z1531,Z1531⟩,Z2649,Z3677⟩,⟨⟨Z859,Z6126,Z859,Z859⟩,(R Z1813 u67 67),(R u117 Z2834 117),Z3885⟩,⟨⟨Z1087,(R Z6557 u111 111),Z1087,Z1087⟩,Z2010,(R u57 (R u53 Z3116 53) 57),(R (R Z5008 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z333 u67 67) u79 79) u87 87),(R (R Z5264 u23 23) u87 87),(R (R (R Z333 u67 67) u79 79) u87 87),(R (R (R Z333 u67 67) u79 79) u87 87)⟩,⟨Z1375,(R Z7237 u64 64),Z1375,Z1375⟩,(R u42 Z2353 42),Z3470⟩,⟨⟨(R u68 Z577 68),Z5583,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1592,(R Z7703 u52 52),Z1592,Z1592⟩,(R u53 Z2722 53),Z3753⟩,⟨⟨Z908,Z6262,Z908,Z908⟩,(R u68 Z1857 68),Z2905,(R (R (R (R Z4923 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1125,(R Z6666 u52 52),Z1125,Z1125⟩,Z2059,(R Z3208 u110 110),(R (R Z5056 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5106,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1256,(R Z6847 u64 64),Z1256,Z1256⟩,(R u42 Z2137 42),(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u68 Z378 68),Z5334,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z7441 u111 111),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,(R u112 (R Z2505 u111 111) 112),Z3563⟩,⟨⟨(R u78 Z679 78),Z5823,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1680,(R Z7762 u64 64),Z1680,Z1680⟩,Z2753,Z3828⟩,⟨⟨(R u4 Z973 4),Z6418,(R u4 Z973 4),(R u4 Z973 4)⟩,Z1919,(R u121 Z2943 121),(R (R Z4951 u15 15) u79 79)⟩⟩,⟨⟨⟨Z175,(R (R Z5194 u23 23) u87 87),Z175,Z175⟩,⟨(R Z1311 u58 58),Z6971,(R Z1311 u58 58),(R Z1311 u58 58)⟩,Z2217,Z3372⟩,⟨⟨(R u78 Z467 78),Z5396,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1499,(R Z7604 u64 64),Z1499,Z1499⟩,Z2600,Z3629⟩,⟨⟨Z758,(R Z6022 u52 52),Z758,Z758⟩,⟨(R (R Z1764 u66 66) u106 106),(R (R Z7831 u64 64) u111 111),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R u117 Z2786 117),Z3873⟩,⟨⟨Z1023,(R Z6518 u110 110),Z1023,Z1023⟩,(R Z1975 u110 110),(R u121 Z3036 121),(R (R Z4991 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R (R Z5229 u23 23) u87 87),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1341,(R (R Z7033 u64 64) u110 110),Z1341,Z1341⟩,(R (R Z2292 u106 106) u124 124),Z3418⟩,⟨⟨Z546,Z5534,Z546,Z546⟩,⟨Z1535,(R Z7666 u64 64),Z1535,Z1535⟩,Z2665,Z3692⟩,⟨⟨(R Z885 u2 2),(R Z6154 u110 110),(R Z885 u2 2),(R Z885 u2 2)⟩,(R Z1817 u67 67),(R u117 Z2846 117),(R (R Z4906 u15 15) u79 79)⟩,⟨⟨Z1098,Z6602,Z1098,Z1098⟩,Z2026,(R u121 (R u117 Z3142 117) 121),(R (R Z5024 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z5287 u23 23) u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1384,(R Z7247 u64 64),Z1384,Z1384⟩,(R (R Z2372 u14 14) u48 48),Z3488⟩,⟨⟨(R u68 Z586 68),Z5659,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1608 32),Z7713,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u53 Z2726 53),Z3763⟩,⟨⟨(R Z915 u66 66),Z6306,(R Z915 u66 66),(R Z915 u66 66)⟩,(R u68 Z1863 68),Z2910,(R (R (R (R Z4929 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1182,(R (R Z6694 u52 52) u110 110),Z1182,Z1182⟩,Z2066,(R Z3232 u64 64),(R (R Z5065 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z5127,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1271 121),(R Z6875 u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u42 Z2149 42),Z3323⟩,⟨⟨(R u1 Z392 1),Z5355,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z7452 u64 64),Z1447,Z1447⟩,(R u57 (R u53 Z2524 53) 57),Z3574⟩,⟨⟨(R u78 Z684 78),Z5837,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1698 65),(R (R Z7768 u52 52) u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2757 53),Z3835⟩,⟨⟨(R u4 Z984 4),Z6462,(R u4 Z984 4),(R u4 Z984 4)⟩,Z1937,(R u121 Z2979 121),(R (R Z4958 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z5208 u23 23) u87 87),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1320,(R Z6989 u111 111),Z1320,Z1320⟩,Z2230,Z3378⟩,⟨⟨Z493,Z5417,Z493,Z493⟩,⟨(R u32 Z1504 32),(R Z7639 u110 110),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2608,Z3639⟩,⟨⟨(R u1 Z814 1),Z6070,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u3 3),(R (R Z7841 u64 64) u111 111),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2806,Z3877⟩,⟨⟨(R u53 Z1043 53),Z6533,(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z1982,(R u121 Z3040 121),(R (R Z4997 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z277 u66 66),(R (R Z5249 u23 23) u87 87),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1358,(R Z7080 u52 52),Z1358,Z1358⟩,Z2310,Z3425⟩,⟨⟨(R u4 Z555 4),Z5558,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1545 78),(R (R Z7684 u64 64) u110 110),(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2705,Z3719⟩,⟨⟨Z892,Z6193,Z892,Z892⟩,(R u4 Z1827 4),(R (R Z2881 u52 52) u64 64),(R (R Z4912 u15 15) u79 79)⟩,⟨⟨Z1113,(R Z6618 u111 111),Z1113,Z1113⟩,Z2030,(R (R Z3179 u58 58) u64 64),(R (R Z5031 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z5305 u23 23) u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1394,(R Z7280 u111 111),Z1394,Z1394⟩,Z2418,Z3498⟩,⟨⟨(R u68 Z592 68),Z5694,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1614 32),(R Z7722 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u53 Z2736 53),Z3780⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z6322,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,(R u53 Z1879 53),(R u57 Z2922 57),(R (R (R (R Z4935 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1221,(R (R Z6705 u64 64) u111 111),Z1221,Z1221⟩,(R u112 Z2073 112),Z3244,(R (R Z5072 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5084,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z6729 u52 52),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,(R u57 (R u42 Z2089 42) 57),(R Z3260 u111 111)⟩,⟨⟨(R u68 Z365 68),Z5315,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z7394 u64 64) u110 110),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,(R u112 Z2498 112),Z3506⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z5723,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z7731 u64 64) u111 111),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u117 Z2742 117),Z3787⟩,⟨⟨Z958,(R Z6346 u64 64),Z958,Z958⟩,(R u117 Z1905 117),(R u121 Z2933 121),(R (R Z4941 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5164,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1280 121),(R (R Z6883 u52 52) u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R u42 Z2161 42) u58 58),Z3341⟩,⟨⟨(R u65 Z424 65),Z5367,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1473,(R Z7511 u64 64),Z1473,Z1473⟩,(R u121 (R u117 Z2551 117) 121),Z3594⟩,⟨⟨(R u78 Z695 78),Z5970,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u42 Z1729 42),(R Z7807 u64 64),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u53 Z2762 53),Z3859⟩,⟨⟨(R u68 Z1006 68),(R Z6482 u111 111),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z1949,(R u60 (R u57 Z3001 57) 60),(R (R Z4968 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5216 u23 23) u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1330,(R Z7006 u111 111),Z1330,Z1330⟩,(R Z2241 u111 111),Z3386⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z5483,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u32 Z1513 32),(R Z7650 u52 52),(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2645,Z3649⟩,⟨⟨(R u65 Z845 65),(R Z6098 u64 64),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1802,(R u53 Z2818 53),Z3882⟩,⟨⟨(R u117 Z1067 117),Z6549,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2004,(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R Z5004 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),(R (R Z5259 u23 23) u87 87),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨Z1372,(R (R Z7172 u52 52) u64 64),Z1372,Z1372⟩,(R (R Z2344 u110 110) u111 111),Z3445⟩,⟨⟨(R u4 Z564 4),Z5573,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1557 32),(R Z7695 u52 52),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R Z2717 u124 124),Z3739⟩,⟨⟨Z901,Z6246,Z901,Z901⟩,(R u68 Z1851 68),Z2902,(R (R Z4920 u15 15) u79 79)⟩,⟨⟨Z1122,(R Z6646 u52 52),Z1122,Z1122⟩,(R Z2055 u48 48),(R Z3205 u110 110),(R (R Z5047 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5094,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1242 57),(R Z6805 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2125 121),(R u112 Z3293 112)⟩,⟨⟨(R u68 Z372 68),Z5326,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1423,(R Z7431 u111 111),Z1423,Z1423⟩,(R u112 (R (R Z2502 u110 110) u111 111) 112),Z3531⟩,⟨⟨(R u78 Z634 78),Z5752,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z7747 u64 64),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R u117 Z2748 117),Z3823⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z6370,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,(R u117 Z1913 117),(R u121 Z2938 121),(R (R Z4947 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5171,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1302,Z6934,Z1302,Z1302⟩,Z2198,Z3355⟩,⟨⟨Z440,Z5389,Z440,Z440⟩,⟨Z1496,(R Z7577 u64 64),Z1496,Z1496⟩,(R (R Z2584 u52 52) u58 58),Z3615⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5998,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1761 u66 66),(R Z7822 u64 64),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u117 Z2783 117),Z3864⟩,⟨⟨(R u68 Z1013 68),Z6494,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z1971 u110 110),(R u57 Z3011 57),(R (R Z4975 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z5224 u23 23) u87 87),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1338,(R Z7024 u111 111),Z1338,Z1338⟩,(R u60 (R u42 Z2258 42) 60),Z3413⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5526,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u78 Z1532 78),(R Z7659 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2660,Z3689⟩,⟨⟨Z864,Z6129,Z864,Z864⟩,(R Z1814 u67 67),(R u117 Z2835 117),Z3886⟩,⟨⟨Z1088,(R Z6561 u52 52),Z1088,Z1088⟩,Z2013,(R u57 (R u53 Z3122 53) 57),(R (R Z5010 u15 15) u79 79)⟩⟩,⟨⟨⟨Z334,(R (R Z5266 u23 23) u87 87),Z334,Z334⟩,⟨Z1377,Z7241,Z1377,Z1377⟩,(R u42 Z2354 42),Z3471⟩,⟨⟨(R u68 Z580 68),Z5586,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z7704 u64 64),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,(R u53 Z2723 53),Z3754⟩,⟨⟨(R Z911 u66 66),(R Z6278 u110 110),(R Z911 u66 66),(R Z911 u66 66)⟩,(R u68 Z1859 68),Z2906,(R (R (R (R Z4925 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1126,(R Z6674 u110 110),Z1126,Z1126⟩,(R u112 Z2061 112),(R Z3209 u110 110),(R (R Z5058 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5107,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1265 121),(R Z6862 u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u42 Z2138 42),Z3317⟩,⟨⟨(R u68 Z379 68),Z5338,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1444 u124 124),(R Z7443 u64 64),(R Z1444 u124 124),(R Z1444 u124 124)⟩,(R u112 (R Z2506 u110 110) 112),Z3566⟩,⟨⟨(R u78 Z680 78),Z5824,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1689 65),(R (R Z7765 u64 64) u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2754 53),Z3829⟩,⟨⟨(R u4 Z976 4),Z6450,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1924,(R u121 Z2944 121),(R (R Z4954 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5199 u23 23) u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1312 u58 58),(R Z6981 u64 64),(R Z1312 u58 58),(R Z1312 u58 58)⟩,Z2219,Z3373⟩,⟨⟨(R u78 Z472 78),Z5404,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1500,(R Z7624 u111 111),Z1500,Z1500⟩,Z2601,Z3632⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z6030,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1765,(R Z7835 u52 52),Z1765,Z1765⟩,(R u117 Z2787 117),Z3874⟩,⟨⟨(R u53 Z1030 53),(R Z6529 u64 64),(R u53 Z1030 53),(R u53 Z1030 53)⟩,(R Z1976 u110 110),(R u121 Z3037 121),(R (R Z4993 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z5230 u23 23) u87 87),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1346,(R (R Z7034 u52 52) u111 111),Z1346,Z1346⟩,Z2295,Z3420⟩,⟨⟨(R u4 Z548 4),Z5537,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1536 78),(R Z7672 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2696,Z3696⟩,⟨⟨(R Z887 u2 2),Z6174,(R Z887 u2 2),(R Z887 u2 2)⟩,Z1818,(R Z2857 u87 87),(R (R Z4907 u15 15) u79 79)⟩,⟨⟨Z1100,Z6606,Z1100,Z1100⟩,(R Z2027 u111 111),(R u121 (R u117 Z3148 117) 121),(R (R Z5025 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z5288 u23 23) u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1387,(R Z7256 u64 64),Z1387,Z1387⟩,Z2412,Z3489⟩,⟨⟨(R u68 Z587 68),Z5661,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1609 32),(R Z7715 u111 111),(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u53 Z2728 53),Z3775⟩,⟨⟨(R Z916 u66 66),Z6309,(R Z916 u66 66),(R Z916 u66 66)⟩,(R u68 Z1864 68),Z2911,(R (R (R (R Z4931 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨(R u32 Z1197 32),(R (R Z6697 u64 64) u110 110),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u112 Z2067 112),(R Z3233 u64 64),(R (R Z5067 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z5129,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1274 121),(R Z6876 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u42 Z2151 42),Z3325⟩,⟨⟨(R u1 Z398 1),Z5357,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,(R Z7457 u110 110),Z1464,Z1464⟩,(R u57 (R u53 Z2525 53) 57),Z3575⟩,⟨⟨(R u78 Z686 78),Z5862,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1700 65),Z7776,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2758 53),Z3837⟩,⟨⟨(R u4 Z987 4),Z6466,(R u4 Z987 4),(R u4 Z987 4)⟩,Z1939,(R u121 Z2981 121),(R (R Z4961 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5210 u23 23) u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1322,(R Z6991 u64 64),Z1322,Z1322⟩,(R Z2236 u111 111),Z3380⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5443,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1505,(R Z7640 u111 111),Z1505,Z1505⟩,Z2609,Z3641⟩,⟨⟨(R u1 Z819 1),Z6078,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1788 u3 3),(R (R Z7845 u64 64) u110 110),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u53 Z2807 53),Z3878⟩,⟨⟨(R Z1044 u23 23),Z6537,(R Z1044 u23 23),(R Z1044 u23 23)⟩,Z1984,(R u121 Z3041 121),(R (R Z4998 u15 15) u79 79)⟩⟩,⟨⟨⟨Z281,(R (R Z5250 u23 23) u87 87),Z281,Z281⟩,⟨Z1363,(R Z7117 u64 64),Z1363,Z1363⟩,Z2316,Z3427⟩,⟨⟨(R u4 Z557 4),Z5560,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u78 Z1546 78),(R (R Z7686 u64 64) u111 111),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R Z2713 u124 124),Z3733⟩,⟨⟨Z894,Z6202,Z894,Z894⟩,(R u4 Z1831 4),(R Z2883 u64 64),(R (R Z4913 u15 15) u79 79)⟩,⟨⟨Z1114,(R Z6622 u52 52),Z1114,Z1114⟩,Z2033,(R (R Z3180 u58 58) u64 64),(R (R Z5032 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R Z5308 u23 23) u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1395 32),Z7332,(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R (R Z2423 u15 15) u48 48),Z3500⟩,⟨⟨Z599,Z5697,Z599,Z599⟩,⟨(R u32 Z1617 32),(R Z7724 u111 111),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u117 Z2737 117),Z3782⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z6326,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,(R u53 Z1885 53),(R u57 Z2927 57),(R (R (R (R Z4936 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1224,(R (R Z6710 u52 52) u64 64),Z1224,Z1224⟩,(R u112 Z2076 112),Z3246,Z5074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5086,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1234 u96 96),(R Z6746 u52 52),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u57 Z2095 57),(R Z3261 u111 111)⟩,⟨⟨(R u68 Z366 68),Z5316,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z7410 u64 64),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,(R u112 Z2499 112),Z3517⟩,⟨⟨(R u78 Z631 78),Z5730,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z7732 u52 52) u64 64),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u117 Z2744 117),Z3789⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z6358,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,(R u117 Z1907 117),(R u121 Z2934 121),(R (R Z4943 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5166,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1288,Z6895,Z1288,Z1288⟩,Z2189,Z3351⟩,⟨⟨(R u65 Z427 65),Z5368,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1476,(R Z7521 u64 64),Z1476,Z1476⟩,Z2560,Z3596⟩,⟨⟨(R u78 Z699 78),Z5982,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1735 u2 2),(R (R Z7814 u64 64) u110 110),(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R u53 Z2763 53),Z3860⟩,⟨⟨(R u68 Z1008 68),(R Z6490 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z1951,(R u60 (R u57 Z3002 57) 60),(R (R Z4970 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5217 u23 23) u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1335,(R Z7015 u64 64),Z1335,Z1335⟩,Z2242,Z3388⟩,⟨⟨Z529,Z5498,Z529,Z529⟩,⟨(R u32 Z1515 32),(R Z7651 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2646,Z3651⟩,⟨⟨(R u65 Z849 65),Z6114,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1805,(R u53 Z2820 53),Z3883⟩,⟨⟨(R u117 Z1069 117),(R Z6553 u110 110),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2007,(R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64),(R (R Z5006 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u87 87),(R (R Z5260 u23 23) u87 87),(R (R Z330 u67 67) u87 87),(R (R Z330 u67 67) u87 87)⟩,⟨Z1373,(R Z7201 u64 64),Z1373,Z1373⟩,(R (R Z2345 u110 110) u111 111),Z3446⟩,⟨⟨(R u4 Z566 4),Z5576,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1560 32),(R Z7696 u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R Z2718 u124 124),Z3743⟩,⟨⟨Z903,Z6250,Z903,Z903⟩,(R u68 Z1853 68),Z2903,(R (R (R (R Z4921 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1123,(R Z6658 u110 110),Z1123,Z1123⟩,(R Z2056 u48 48),Z3206,(R (R Z5050 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5097,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1248 57),(R Z6828 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2126 121),(R u112 Z3298 112)⟩,⟨⟨(R u68 Z373 68),Z5328,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1441 u96 96),(R Z7433 u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u112 (R (R Z2503 u110 110) u111 111) 112),Z3553⟩,⟨⟨(R u78 Z635 78),Z5794,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1659,(R Z7753 u64 64),Z1659,Z1659⟩,(R u117 Z2751 117),Z3826⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z6386 u110 110),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u117 Z1914 117),(R u121 Z2941 121),(R (R Z4948 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5192,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1305,(R Z6945 u64 64),Z1305,Z1305⟩,Z2207,Z3357⟩,⟨⟨(R u42 Z450 42),Z5391,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1497,(R Z7587 u64 64),Z1497,Z1497⟩,(R Z2585 u58 58),Z3619⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z6006,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z7826 u64 64),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u117 Z2784 117),Z3866⟩,⟨⟨(R u68 Z1015 68),Z6502,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z1972 u110 110),(R u57 Z3012 57),(R (R Z4977 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z5226 u23 23) u87 87),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1339,(R Z7025 u52 52),Z1339,Z1339⟩,(R u112 Z2273 112),Z3415⟩,⟨⟨(R Z543 u67 67),Z5528,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1533,Z7661,Z1533,Z1533⟩,Z2661,Z3690⟩,⟨⟨Z879,Z6130,Z879,Z879⟩,(R Z1815 u67 67),(R u117 Z2843 117),(R (R (R (R Z4904 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1090,(R Z6565 u64 64),Z1090,Z1090⟩,(R Z2024 u111 111),(R u57 (R u53 Z3123 53) 57),(R (R Z5011 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5277 u23 23) u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1379,Z7243,Z1379,Z1379⟩,Z2356,Z3472⟩,⟨⟨(R u68 Z581 68),Z5655,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z7711 u64 64),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,(R u53 Z2724 53),Z3756⟩,⟨⟨(R Z913 u66 66),(R Z6286 u52 52),(R Z913 u66 66),(R Z913 u66 66)⟩,(R u68 Z1860 68),Z2907,(R (R (R (R Z4926 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z1127,(R Z6678 u111 111),Z1127,Z1127⟩,(R u112 Z2064 112),Z3211,(R (R Z5059 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5113,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u121 Z1268 121),(R Z6871 u111 111),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u42 Z2140 42),Z3319⟩,⟨⟨Z387,Z5339,Z387,Z387⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z7450 u111 111),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,(R u57 (R u53 Z2512 53) 57),Z3568⟩,⟨⟨(R u78 Z681 78),Z5830,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1692 65),(R (R Z7766 u52 52) u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2755 53),Z3830⟩,⟨⟨(R u4 Z978 4),Z6453,(R u4 Z978 4),(R u4 Z978 4)⟩,Z1928,(R u121 Z2945 121),(R (R Z4955 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5200 u23 23) u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1316,Z6985,Z1316,Z1316⟩,Z2224,Z3375⟩,⟨⟨(R u78 Z478 78),Z5407,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1501 32),(R (R Z7627 u110 110) u111 111),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2602,Z3633⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z6054,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1771,(R (R Z7838 u52 52) u110 110),Z1771,Z1771⟩,(R u117 Z2788 117),Z3875⟩,⟨⟨(R u53 Z1032 53),(R Z6530 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1977,(R u121 Z3038 121),(R (R Z4994 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z268 78),(R (R Z5234 u23 23) u87 87),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1347,(R (R Z7035 u64 64) u111 111),Z1347,Z1347⟩,Z2296,Z3422⟩,⟨⟨(R u4 Z551 4),Z5538,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u78 Z1543 78),(R Z7677 u64 64),(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2699,Z3710⟩,⟨⟨(R Z888 u2 2),Z6186,(R Z888 u2 2),(R Z888 u2 2)⟩,(R u4 Z1822 4),Z2859,(R (R Z4909 u15 15) u79 79)⟩,⟨⟨Z1103,Z6610,Z1103,Z1103⟩,(R Z2028 u111 111),(R u121 (R u117 Z3149 117) 121),(R (R Z5027 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5290 u23 23) u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1389,(R Z7264 u64 64),Z1389,Z1389⟩,Z2413,Z3493⟩,⟨⟨(R u68 Z589 68),Z5682,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1611 32),(R Z7717 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2729 53),Z3776⟩,⟨⟨Z917,Z6310,Z917,Z917⟩,Z1871,(R u57 Z2920 57),(R (R (R (R Z4932 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨(R u32 Z1200 32),(R (R Z6698 u64 64) u110 110),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u112 Z2070 112),(R Z3234 u64 64),(R (R Z5068 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),Z5130,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1276 121),(R (R Z6878 u110 110) u111 111),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u42 Z2154 42),Z3331⟩,⟨⟨(R u1 Z404 1),Z5358,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1469,(R Z7460 u64 64),Z1469,Z1469⟩,(R u121 (R u117 Z2538 117) 121),Z3589⟩,⟨⟨(R u78 Z689 78),Z5864,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1706,(R Z7779 u111 111),Z1706,Z1706⟩,(R u53 Z2759 53),Z3841⟩,⟨⟨(R u68 Z999 68),Z6470,(R u68 Z999 68),(R u68 Z999 68)⟩,Z1942,(R (R Z2998 u106 106) u124 124),(R (R Z4962 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5211 u23 23) u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1326,(R Z7000 u64 64),Z1326,Z1326⟩,(R Z2237 u111 111),Z3382⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5445,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1507,(R Z7641 u52 52),Z1507,Z1507⟩,Z2611,Z3642⟩,⟨⟨(R u1 Z825 1),Z6082,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1789 u3 3),(R (R (R Z7850 u64 64) u110 110) u111 111),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u53 Z2808 53),Z3879⟩,⟨⟨(R u117 Z1056 117),Z6538,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1985,(R u60 Z3062 60),(R (R Z5000 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z302 u3 3) u15 15) u23 23),(R (R Z5253 u23 23) u87 87),(R (R (R Z302 u3 3) u15 15) u23 23),(R (R (R Z302 u3 3) u15 15) u23 23)⟩,⟨Z1364,(R Z7136 u64 64),Z1364,Z1364⟩,Z2318,Z3430⟩,⟨⟨(R u4 Z560 4),Z5561,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1548 u96 96),(R (R Z7687 u52 52) u64 64),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R Z2714 u124 124),Z3735⟩,⟨⟨Z895,Z6210,Z895,Z895⟩,(R u4 Z1833 4),(R (R Z2885 u52 52) u64 64),(R (R Z4916 u15 15) u79 79)⟩,⟨⟨Z1115,(R Z6626 u64 64),Z1115,Z1115⟩,Z2040,(R (R Z3181 u58 58) u64 64),(R (R Z5034 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z352 4),(R (R Z5309 u23 23) u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1396,(R Z7342 u64 64),Z1396,Z1396⟩,(R (R Z2425 u15 15) u48 48),Z3501⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5700,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1618 32),(R Z7726 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u117 Z2738 117),Z3783⟩,⟨⟨(R Z941 u3 3),(R Z6334 u110 110),(R Z941 u3 3),(R Z941 u3 3)⟩,(R u53 Z1888 53),(R (R u57 Z2929 57) u58 58),(R (R Z4937 u15 15) u79 79)⟩,⟨⟨(R (R Z1229 u87 87) u96 96),Z6716,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2079,Z3255,Z5076⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20361 ok20361)
