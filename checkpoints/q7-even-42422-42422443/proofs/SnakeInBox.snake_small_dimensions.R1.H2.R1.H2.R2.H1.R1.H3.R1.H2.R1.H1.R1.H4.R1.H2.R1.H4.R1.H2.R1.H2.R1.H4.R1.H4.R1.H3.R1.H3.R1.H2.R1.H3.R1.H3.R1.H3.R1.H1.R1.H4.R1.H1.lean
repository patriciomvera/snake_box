import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s28869 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 837768491972378676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832771213) (lf 1022439170734014478) (lf 14832771213) (lf 14832771213)) (node (lf 8855486620552901755048) (lf 693636810013884438) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1384593) (lf 1026919680147488820) (lf 1384593) (lf 1384593)) (node (lf 12819193999) (lf 981902372551442486) (lf 12819193999) (lf 12819193999)) (node (lf 52232775720983) (lf 15235022880) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085497268139327664) (lf 8191345245313766752282) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013756563) (lf 1026938369496236039) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 9150620990736868098106) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245001371) (lf 1022431477910601798) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905641107641) (lf 8191246172719034187814) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 120957017735308) (lf 981879282806997036) (lf 120957017735308) (lf 120957017735308)) (node (lf 14161584323) (lf 9150666042126304673878) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714698912) (lf 82472901722126) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244337) (lf 8191345265104976052286) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138823) (lf 3457387) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 1026919677798547508) (lf 11879653543) (lf 11879653543)) (node (lf 43435743043599) (lf 1044959918052671508) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941707) (lf 96767089967126) (lf 1941707) (lf 1941707))) (node (node (lf 13624270987) (lf 126452897726518) (lf 13624270987) (lf 13624270987)) (node (lf 1450129) (lf 1117015860944044086) (lf 1450129) (lf 1450129)) (node (lf 118211661586583) (lf 1022424878693253158) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023651) (lf 855771894291857440) (lf 2023651) (lf 2023651))) (node (node (lf 963853893275631750) (lf 1026943869403299936) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511308765289616048152) (lf 1080983764853276750) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1826911) (lf 990910671921840216) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678942) (lf 7969930285327948841008) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 4228079631) (lf 94563637772332) (lf 4228079631) (lf 4228079631)) (node (lf 56630687948871) (lf 9150612004428334268512) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644037) (lf 9529950222) (lf 134705812644037) (lf 134705812644037)) (node (lf 3440955) (lf 127556637229126) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 1532075) (lf 9150593965840568942644) (lf 1532075) (lf 1532075)) (node (lf 16174948497) (lf 1022438071759241238) (lf 16174948497) (lf 16174948497)) (node (lf 893029) (lf 8191246163922941165590) (lf 893029) (lf 893029))) (node (node (lf 1187857) (lf 1035930177937129530) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1026922976333381690) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 11811971120) (lf 66526963769429) (lf 66526963769429)) (node (lf 958549) (lf 8191345248612301635616) (lf 958549) (lf 958549))) (node (node (lf 12416393367) (lf 139653278654564) (lf 12416393367) (lf 12416393367)) (node (lf 11584834533905444192282) (lf 1026940568519524436) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123160269373654) (lf 16846225512) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195149) (lf 7969930289725995352120) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 8265105209906579554348) (lf 2885984291) (lf 2885984291)) (node (lf 5436416069) (lf 1022398488668962828) (lf 5436416069) (lf 5436416069)) (node (lf 135805189808295) (lf 7969669061156398088212) (lf 135805189808295) (lf 135805189808295)) (lf 3342663))) (node (node (node (lf 204817) (lf 837764097616855084) (lf 204817) (lf 204817)) (node (lf 792728653582860428) (lf 5637783606) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972369477) (lf 15234973722) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114718439) (lf 90170288537626) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 17046757454) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 9150548933142830039098) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117015867454570696) (lf 124809065988156) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130791) (lf 8117540260117842952228) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 139654620831864) (lf 14698111115) (lf 14698111115)) (node (lf 2089151) (lf 139653412601940) (lf 2089151) (lf 2089151)) (node (lf 12986944728738600517712) (lf 104463000387596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326231) (lf 13959299132) (lf 3326231) (lf 3326231))) (node (node (lf 88255274414894044227608580) (lf 9150611975841031946284) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1663051) (lf 1044959917515800588) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 7231952420594004721684) (lf 132506789404901) (lf 132506789404901)) (lf 3178841)))) (node (node (node (node (lf 548871) (lf 3391845) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 8264979113515059462196) (lf 1384489) (lf 1384489)) (node (lf 15906414733) (lf 1022399588717477908) (lf 15906414733) (lf 15906414733)) (node (lf 909421) (lf 84672461881366) (lf 909421) (lf 909421))) (node (node (lf 1646761) (lf 139650057429044) (lf 1646761) (lf 1646761)) (node (lf 1071961176731369638) (lf 1080981565829988406) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 103367511432038939215151126) (lf 124805576097828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958515) (lf 8191093047033168429088) (lf 958515) (lf 958515))) (node (node (lf 46732801155093) (lf 1080981567373705302) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 1144050657277182010) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224362949183415074970) (lf 1130525565549002822) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1121531563521802424) (lf 120957419880486) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214813711) (lf 1080958476085542956) (lf 2214813711) (lf 2214813711)) (node (lf 1613893) (lf 8486511200076538052698) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 84671925010446) (lf 843875) (lf 843875)) (node (lf 3424565) (lf 127556100358206) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3441009) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 139650057011252) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644899552838074382) (lf 1022405086409916438) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958091) (lf 855766396733718550) (lf 1958091) (lf 1958091))) (node (node (lf 1155085) (lf 136348368306230) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 1117018059967332406) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571270) (lf 1022438072832983078) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056403) (lf 999887084515196960) (lf 2056403) (lf 2056403))) (node (node (lf 1677910037) (lf 1080987064931844192) (lf 1677910037) (lf 1677910037)) (node (lf 136901614280873) (lf 1117015860944044110) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332690001999) (lf 14496325720) (lf 53332690001999) (lf 53332690001999)) (node (lf 9408965512754617893054) (lf 118759067680816) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375530511) (lf 1026915279751987244) (lf 6375530511) (lf 6375530511)) (node (lf 127008023060679) (lf 1144040764222521440) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229124) (lf 107761669537806) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244349) (lf 127557308317776) (lf 3244349) (lf 3244349)))) (node (node (node (lf 122887) (lf 3219847) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 9150611980239078457396) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 15234940950) (lf 1728595) (lf 1728595)) (node (lf 1974509) (lf 8117540252421261557782) (lf 1974509) (lf 1974509))) (node (node (lf 5435957263) (lf 1116994971095728186) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 139650459615290) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 1022421581366280248) (lf 66526963769417) (lf 66526963769417)) (node (lf 7852433461) (lf 127554087092256) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877013) (lf 139653412601861) (lf 14563877013) (lf 14563877013)) (node (lf 1126004372998013082) (lf 139652607197268) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139652943790294) (lf 82472767504396) (lf 139652943790294) (lf 139652943790294)) (node (lf 3326221) (lf 8191327247407931654200) (lf 3326221) (lf 3326221))) (node (node (lf 11476967587) (lf 1144031964639707180) (lf 11476967587) (lf 11476967587)) (node (lf 7047094345) (lf 1022407284762116108) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 8191075026037589147668) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244369))) (node (node (node (lf 598057) (lf 1026915282100977708) (lf 598057) (lf 598057)) (node (lf 1062944631225090188) (lf 125351037091894) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133264076821) (lf 1022418281220735008) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129454063665) (lf 101165404979226) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 123154228576340) (lf 14027202705) (lf 14027202705)) (node (lf 134702322458773) (lf 8855419042361449857082) (lf 134702322458773) (lf 134702322458773)) (node (lf 9150593986187843141784) (lf 127558583386172) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16577781975) (lf 122056797306916) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805797005) (lf 810742496564248620) (lf 10805797005) (lf 10805797005)) (node (lf 12819243169) (lf 8412697199984778100822) (lf 12819243169) (lf 12819243169)) (node (lf 123710025212113) (lf 118756651761676) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277089) (lf 14764703804) (lf 3277089) (lf 3277089))) (node (node (lf 99517413531813) (lf 1144046258291081260) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794251) (lf 1022399588314824718) (lf 1794251) (lf 1794251)) (node (lf 132506789404841) (lf 855765297222090772) (lf 132506789404841) (lf 132506789404841)) (lf 3293529)))) (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 1144016572013559860) (lf 7046766631) (lf 7046766631)) (node (lf 1062970472298791052) (lf 1022408384810631188) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 909387) (lf 8117288050842128351254) (lf 909387) (lf 909387))) (node (node (lf 1812045835) (lf 8926167094) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176328683662) (lf 1026940568519524406) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 119311441748119) (lf 1022435873675477028) (lf 119311441748119) (lf 119311441748119)) (node (lf 679987) (lf 7674638256163890004000) (lf 679987) (lf 679987))) (node (node (lf 10182981059645284720644) (lf 139652339130454) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1515577) (lf 136347495596110) (lf 1515577) (lf 1515577)) (node (lf 6510321755) (lf 1022435876628267088) (lf 6510321755) (lf 6510321755)) (node (lf 2089211) (lf 101166881374256) (lf 2089211) (lf 2089211))) (node (node (lf 4228128791) (lf 837764094328520748) (lf 4228128791) (lf 4228128791)) (node (lf 11953940559313576148996) (lf 1144039664308224090) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859747) (lf 8117288046444081840142) (lf 1859747) (lf 1859747)) (node (lf 3522871) (lf 122058944790596) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 9150548929844295155764) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192777) (lf 1022418280549646358) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056395) (lf 7969849206241004863510) (lf 2056395) (lf 2056395))) (node (node (lf 1206988890464952324) (lf 102263507501114) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1466419) (lf 139653412601910) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1022418282294476848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1728691) (lf 8191210140623480274976) (lf 1728691) (lf 1728691))) (node (node (lf 2214797333) (lf 139653010202720) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 1117024657037197390) (lf 1531963) (lf 1531963)) (node (lf 6376087639) (lf 1044959922884509788) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 855785088431390776) (lf 3514795) (lf 3514795))) (node (node (lf 6509830169) (lf 963864884029325356) (lf 6509830169) (lf 6509830169)) (node (lf 8486466154191170060422) (lf 1144040764490956900) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 114358739402766) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 122060555403356) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1171591) (lf 3441021) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 9150666023434607001652) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1022413882771505178) (lf 6107619411) (lf 6107619411)) (node (lf 1941677) (lf 122055857782806) (lf 1941677) (lf 1941677))) (node (node (lf 3288604689) (lf 117656804573262) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286613) (lf 1035930175722389562) (lf 33538930286613) (lf 33538930286613)) (node (lf 103972048137830297449857048) (lf 1022435875017654328) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023543) (lf 7010555471708161441828) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576596) (lf 1117024657909678192) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094124085) (lf 1117015860944044116) (lf 4094124085) (lf 4094124085)) (node (lf 53332690051105) (lf 90169349013516) (lf 53332690051105) (lf 53332690051105)) (node (lf 3277077) (lf 127555697705016) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 1144034163662995500) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 124803965485068) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 7231862348601457147924) (lf 66527500755045) (lf 66527500755045)) (lf 3391829))) (node (node (node (lf 1253511) (lf 98959670804485) (lf 1253511) (lf 1253511)) (node (lf 11879669903) (lf 117653516222518) (lf 11879669903) (lf 11879669903)) (node (lf 102762974726248130400632900) (lf 1022425977802244128) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 10335256602) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812127763) (lf 136348368306260) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 8486511182484352008250) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133398278171) (lf 972881979761164350) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872496543863466164312) (lf 8117396146029278461990) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14832328845) (lf 8412526040109193527340) (lf 14832328845) (lf 14832328845)) (node (lf 12752191648) (lf 8486511197877514797142) (lf 12752191648) (lf 12752191648)) (node (lf 123710025113761) (lf 81373390077966) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309861) (lf 7969885257028256448574) (lf 3309861) (lf 3309861))) (node (node (lf 6641602578041397330052) (lf 98961684086836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027415749) (lf 1022408384407977998) (lf 14027415749) (lf 14027415749)) (node (lf 132506789388489) (lf 107762072190996) (lf 132506789388489) (lf 132506789388489)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3506535) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 139650056962100) (lf 3825606697) (lf 3825606697)) (node (lf 52232238784583) (lf 1022425976996937748) (lf 52232238784583) (lf 52232238784583)) (node (lf 13355938164704931299370) (lf 738672806287671318) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 9597722763) (lf 123154362794038) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914660876304) (lf 139652607197238) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441649815) (lf 15235055652) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007267) (lf 7674674284960909033504) (lf 2007267) (lf 2007267))) (node (node (lf 5838675991) (lf 139652607549530) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119913) (lf 1117010363385823310) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305051) (lf 1044959922079203408) (lf 15101305051) (lf 15101305051)) (node (lf 208914994790460) (lf 104465416306736) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 6375858209) (lf 8412553061706957799468) (lf 6375858209) (lf 6375858209)) (node (lf 15369576645) (lf 1144046261378089050) (lf 15369576645) (lf 15369576645)) (node (lf 107598678076773038304280612) (lf 91268994875406) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277113) (lf 8191327255104513048646) (lf 3277113) (lf 3277113)))) (node (node (node (lf 172037) (lf 3252619) (lf 172037) (lf 172037)) (node (lf 11611234467) (lf 9150566944242804670516) (lf 11611234467) (lf 11611234467)) (node (lf 15101206729) (lf 1022431474689376278) (lf 15101206729) (lf 15101206729)) (node (lf 1941613) (lf 104463671476246) (lf 1941613) (lf 1941613))) (node (node (lf 1417357) (lf 963872583899070522) (lf 1417357) (lf 1417357)) (node (lf 3959873587) (lf 102260219166778) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 972874283179769904) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131109) (lf 7969930276531855818784) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972959257) (lf 1035953267681312868) (lf 5972959257) (lf 5972959257)) (node (lf 11584834534455804051498) (lf 1008923970718318676) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 140202833862875) (lf 1044959923018727518) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227913) (lf 104465953177656) (lf 3227913) (lf 3227913))) (node (node (lf 15100813465) (lf 1080958476085788716) (lf 15100813465) (lf 15100813465)) (node (lf 4899528773) (lf 9150666050922397696102) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 122055320911886) (lf 131407277777095) (lf 131407277777095)) (lf 3162439))) (node (node (node (lf 139271) (lf 3383707) (lf 139271) (lf 139271)) (node (lf 90673421238057828838834188) (lf 981886979388424246) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698569923) (lf 1022431474957811738) (lf 14698569923) (lf 14698569923)) (node (lf 7449927759) (lf 7969714100451206758426) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715087) (lf 136348502523982) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337364) (lf 8043744288718243676218) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136903762043081) (lf 16845832248) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798679) (lf 855774093315112996) (lf 7986798679) (lf 7986798679))) (node (node (lf 6107389979) (lf 139654083772423) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 1117018059967332436) (lf 1564735) (lf 1564735)) (node (lf 53332555800657) (lf 101164465455116) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211543) (lf 13153894460) (lf 3211543) (lf 3211543))) (node (node (lf 88253503491431971867082756) (lf 9150593961442522431532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012101) (lf 1022431474018287628) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642341) (lf 6789194534027151147028) (lf 66528037642341) (lf 66528037642341)) (lf 3408215))) (node (node (node (lf 1253509) (lf 98961684070407) (lf 1253509) (lf 1253509)) (node (lf 12819243151) (lf 126450682986550) (lf 12819243151) (lf 12819243151)) (node (lf 102762974726248130400518164) (lf 1022438072430329888) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1085498367919587504) (lf 7969930273233320935450) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161191059) (lf 17046757460) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 8486529196882861523002) (lf 31339772796951) (lf 31339772796951)) (node (lf 12765561280206010400794) (lf 16845881406) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 13872496542763149099064) (lf 8117423167627042734118) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14832279693) (lf 837764092583657516) (lf 14832279693) (lf 14832279693)) (node (lf 1597507) (lf 8855464093750886432854) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 7010438366023221690382) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375405) (lf 114361960628286) (lf 3375405) (lf 3375405))) (node (node (lf 8412526040113757855876) (lf 1035926877187260468) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14832771269) (lf 1022425976594284558) (lf 14832771269) (lf 14832771269)) (node (lf 136905372803273) (lf 120956211920916) (lf 136905372803273) (lf 136905372803273)) (lf 3342685))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 90119) (lf 90119)) (node (lf 10847144912192706764806) (lf 837768492375031860) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15906513037) (lf 1044959917650018318) (lf 15906513037) (lf 15906513037)) (node (lf 9150634525732254580904) (lf 7010456384819777716246) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1646737) (lf 1035926879268028468) (lf 1646737) (lf 1646737)) (node (lf 12819161231) (lf 1008923970718318646) (lf 12819161231) (lf 12819161231)) (node (lf 48934106488855) (lf 16845635616) (lf 48934106488855) (lf 48934106488855)) (node (lf 974965) (lf 120956614574106) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 1035945568885194759) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 1144040761672384570) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029675210) (lf 1022435875957178438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136904835801273) (lf 108862791794726) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120956615032972) (lf 1008900880973873196) (lf 120956615032972) (lf 120956615032972)) (node (lf 13624729795) (lf 1144046261109653590) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976446263456) (lf 5903651735997144842254) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260721) (lf 8560280146579838173246) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 1035926877187506228) (lf 12416524455) (lf 12416524455)) (node (lf 52232104501263) (lf 15234924564) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941675) (lf 828744798835245078) (lf 1941675) (lf 1941675))) (node (node (lf 11476885643) (lf 131948911968261) (lf 11476885643) (lf 11476885643)) (node (lf 1974449) (lf 139653009899574) (lf 1974449) (lf 1974449)) (node (lf 122609976533143) (lf 1022425978204897318) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023635) (lf 891800691847692320) (lf 2023635) (lf 2023635))) (node (node (lf 117657945956486) (lf 1035951068523839584) (lf 117657945956486) (lf 117657945956486)) (node (lf 12416622761) (lf 1117012562409111630) (lf 12416622761) (lf 12416622761)) (node (lf 53332690034775) (lf 1022438076188426328) (lf 53332690034775) (lf 53332690034775)) (node (lf 1148555360443678910) (lf 8191291214212866113584) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6375563279) (lf 963864884029276204) (lf 6375563279) (lf 6375563279)) (node (lf 98530627489893313900199942) (lf 1144039664710877280) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644005) (lf 7969849201842958352398) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473723) (lf 118761215164496) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1351813) (lf 3473785) (lf 1351813) (lf 1351813)) (node (lf 1400971) (lf 1144037462734798900) (lf 1400971) (lf 1400971)) (node (lf 132506252353737) (lf 1022439171270885398) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315693613) (lf 108861718052886) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140973581) (lf 1080966172666970117) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 1035930175722340410) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 15235153968) (lf 53332287332377) (lf 53332287332377)) (node (lf 958517) (lf 120957017227296) (lf 958517) (lf 958517))) (node (node (lf 14563877015) (lf 1080990363466727526) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276699) (lf 1035947767908483156) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465621479638) (lf 78074720927756) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244301) (lf 8191291218610912624696) (lf 3244301) (lf 3244301))) (node (node (lf 3422855203) (lf 8412679162496524402732) (lf 3422855203) (lf 3422855203)) (node (lf 5973286981) (lf 1022399588180606988) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 82473304375316) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457359))) (node (node (node (lf 335889) (lf 94567060324396) (lf 335889) (lf 335889)) (node (lf 1062946280693907620) (lf 117653516173366) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972369429) (lf 1022407286104293408) (lf 48933972369429) (lf 48933972369429)) (node (lf 1958119) (lf 8191102050933888303130) (lf 1958119) (lf 1958119))) (node (node (lf 14026940557) (lf 117656670355540) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 1144031965579231290) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905540248) (lf 120952923586620) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712130775) (lf 8191327236412815376420) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 810742494550982700) (lf 14698373275) (lf 14698373275)) (node (lf 17114325179) (lf 1117024657037197396) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600517664) (lf 8191246158425383026700) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3408159) (lf 999917870841004092) (lf 3408159) (lf 3408159))) (node (node (lf 99517413499043) (lf 1144039661221216300) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107553867) (lf 15234859020) (lf 6107553867) (lf 6107553867)) (node (lf 136904835916005) (lf 7969822183543728963604) (lf 136904835916005) (lf 136904835916005)) (lf 3211609)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 8412553066105004310580) (lf 2751782949) (lf 2751782949)) (node (lf 1062970472298791108) (lf 1022401787740766228) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 893027) (lf 720658407778156566) (lf 893027) (lf 893027))) (node (node (lf 7379454317793767374980) (lf 102263507337270) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071953479747289230) (lf 1117010363385823286) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 103367511405016791359471638) (lf 1022421580024102948) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974931) (lf 90170691190816) (lf 974931) (lf 974931))) (node (node (lf 10182836929063844724740) (lf 1117010364258517078) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 117653516222542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1044959921408114758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9187586568371679461560) (lf 122056931524646) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4228128795) (lf 1116987273641377836) (lf 4228128795) (lf 4228128795)) (node (lf 55531042021443) (lf 8855446081551400173658) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876195) (lf 720654009731645454) (lf 1876195) (lf 1876195)) (node (lf 3473717) (lf 114362363281476) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 8043744285419708792884) (lf 15637749925) (lf 15637749925)) (node (lf 1712209) (lf 1022407285433204758) (lf 1712209) (lf 1712209)) (node (lf 1958059) (lf 990874387568099350) (lf 1958059) (lf 1958059))) (node (node (lf 9887652990688889487364) (lf 136348502523958) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686381) (lf 139653278367798) (lf 16174686381) (lf 16174686381)) (node (lf 8191327264458147414166) (lf 1044959919260631078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056371) (lf 10737909792) (lf 2056371) (lf 2056371))) (node (node (lf 2214797335) (lf 1117015861816655968) (lf 2214797335) (lf 2214797335)) (node (lf 16711622825) (lf 139653009899598) (lf 16711622825) (lf 16711622825)) (node (lf 6510338135) (lf 15235481688) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 120958090969136) (lf 3162371) (lf 3162371))) (node (node (lf 6375858199) (lf 1035922479140945964) (lf 6375858199) (lf 6375858199)) (node (lf 127008023044291) (lf 9150666047623862812768) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229092) (lf 8191246159524894654478) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3350935) (lf 120960775323736) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 1144039661758087220) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 16845553686) (lf 5839167571) (lf 5839167571)) (node (lf 16175177901) (lf 118757322850326) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 1116994971229945914) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286643) (lf 963872580610719802) (lf 33538930286643) (lf 33538930286643)) (node (lf 103971162662587912732344344) (lf 1022424879901212728) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712114405) (lf 91270471270436) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416458905) (lf 139653412855910) (lf 12416458905) (lf 12416458905)) (node (lf 1126002723126591642) (lf 1026943867054456916) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 8191075021639542636556) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 118759604551736) (lf 3178773) (lf 3178773))) (node (node (lf 12013838499) (lf 8265123224305089069100) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 1022408384273760268) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 87970862596116) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260753))) (node (node (node (lf 79791760605869320014184452) (lf 1080958477629521964) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062946280693858444) (lf 131948912164918) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 124805307662368) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510992464) (lf 855768595756974106) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 123151745449991) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 9150566947541339553850) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1117015867454455960) (lf 811068) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2039929) (lf 127554355527716) (lf 2039929) (lf 2039929))) (node (node (lf 14832378011) (lf 7896017206044386557996) (lf 14832378011) (lf 14832378011)) (node (lf 12416589985) (lf 8855419057754612645974) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212065) (lf 120955675049996) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195173) (lf 14898937916) (lf 3195173) (lf 3195173))) (node (node (lf 125905692598437) (lf 1144050656337657900) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663115) (lf 1022401787338113038) (lf 1663115) (lf 1663115)) (node (lf 136904835915977) (lf 999880487445430292) (lf 136904835915977) (lf 136904835915977)) (lf 3342681)))) (node (node (node (node (lf 548883) (lf 3359079) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 98961684283444) (lf 3288670245) (lf 3288670245)) (node (lf 1062970471896088716) (lf 1022413882368851988) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 811083) (lf 8191075027137100775446) (lf 811083) (lf 811083))) (node (node (lf 2885787659) (lf 117656670355510) (lf 2885787659) (lf 2885787659)) (node (lf 1450033) (lf 1035947767908483126) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 1022438072698765348) (lf 122610110881991) (lf 122610110881991)) (node (lf 13651122103079349665842) (lf 7969786161343779700768) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12147925139) (lf 1008926172224684122) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136309) (lf 17046339662) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241869909) (lf 1022438075651555408) (lf 6241869909) (lf 6241869909)) (node (lf 2056411) (lf 855780690384879664) (lf 2056411) (lf 2056411))) (node (node (lf 6375612439) (lf 7896044227642150830124) (lf 6375612439) (lf 6375612439)) (node (lf 97926681115941660810297348) (lf 9150621008329054142554) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 8191075022739054264334) (lf 1876069) (lf 1876069)) (node (lf 3178809) (lf 127556503011396) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1144031965176578100) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 82470016352278) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056363) (lf 8117423158830949711894) (lf 2056363) (lf 2056363))) (node (node (lf 1155211) (lf 102263641718842) (lf 1155211) (lf 1155211)) (node (lf 3691421747) (lf 1117024657037197366) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 1022424879364341808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 104464342564896) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410069) (lf 139653009899527) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399027) (lf 139654083772494) (lf 34638710399027) (lf 34638710399027)) (node (lf 6376087631) (lf 14764761180) (lf 6376087631) (lf 6376087631)) (node (lf 3383707) (lf 999900278654730296) (lf 3383707) (lf 3383707))) (node (node (lf 6509830161) (lf 981879282807242796) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575462789254) (lf 9150666049822886068324) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 57731273252903) (lf 118756785979406) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 127558113624156) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (node (lf 33538393350157) (lf 1144046258827952180) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698602707) (lf 124804905009178) (lf 14698602707) (lf 14698602707)) (node (lf 1957999) (lf 127553416003606) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 126452897726542) (lf 5436088337) (lf 5436088337)) (node (lf 31339638464533) (lf 1080966172667183162) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 1022438074040942648) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147495) (lf 96768029491236) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1117024658043895920) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 139653009899604) (lf 4094124077) (lf 4094124077)) (node (lf 53332690018385) (lf 8191102043237306908684) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293461) (lf 990896377800671292) (lf 3293461) (lf 3293461))) (node (node (lf 29140078338083) (lf 8412724198492798189612) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638012103) (lf 1022421578413490188) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498665) (lf 8117306064141126238228) (lf 57731273498665) (lf 57731273498665)) (lf 3424597))) (node (node (node (lf 1384583) (lf 98964972421172) (lf 1384583) (lf 1384583)) (node (lf 12819243175) (lf 119852807913526) (lf 12819243175) (lf 12819243175)) (node (lf 102762089264516544363790356) (lf 1022431475360464928) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057660081) (lf 7969849208440028119066) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 136347495596039) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 8855446063959214129210) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765570287955625001034) (lf 1130525565012131902) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 13872496543863466164280) (lf 101166210285606) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805747853) (lf 8855247897879028072492) (lf 10805747853) (lf 10805747853)) (node (lf 12752126112) (lf 8855446079352376918102) (lf 12752126112) (lf 12752126112)) (node (lf 123709890961617) (lf 5682272792713718054926) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162407) (lf 108864402407486) (lf 3162407) (lf 3162407))) (node (node (lf 8412490009117514285188) (lf 963869282075590708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027415693) (lf 1022413881966198798) (lf 14027415693) (lf 14027415693)) (node (lf 132506789388457) (lf 108861583835156) (lf 132506789388457) (lf 132506789388457)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 963869282075836468) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 1022431474555158548) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 90170020102166) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 125351036895237) (lf 10403029131) (lf 10403029131)) (node (lf 1450157) (lf 1026943867054456886) (lf 1450157) (lf 1450157)) (node (lf 135804250415255) (lf 16845668388) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007251) (lf 7969822190140798730272) (lf 2007251) (lf 2007251))) (node (node (lf 5838921751) (lf 139652607197191) (lf 5838921751) (lf 5838921751)) (node (lf 11511025036863824265240) (lf 139652338729038) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101305051) (lf 13959454800) (lf 15101305051) (lf 15101305051)) (node (lf 208914994659388) (lf 107763951239216) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1812127759) (lf 8486340038001930223660) (lf 1812127759) (lf 1812127759)) (node (lf 1026930679425286276) (lf 1144050659424665690) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076771388835266596) (lf 96766553096206) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309881) (lf 118760544075846) (lf 3309881) (lf 3309881)))) (node (node (node (lf 303109) (lf 3375481) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 1144034164199866420) (lf 12550774955) (lf 12550774955)) (node (lf 16174948553) (lf 972859989528608790) (lf 16174948553) (lf 16174948553)) (node (lf 7584194661) (lf 7969876227838769135638) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171471) (lf 1026922978548154426) (lf 1171471) (lf 1171471)) (node (lf 3691405331) (lf 963872580610670650) (lf 3691405331) (lf 3691405331)) (node (lf 48934106603545) (lf 1022435874480783408) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121131093) (lf 8191291205416773091360) (lf 8121131093) (lf 8121131093))) (node (node (lf 5973155865) (lf 1080989263955099748) (lf 5973155865) (lf 5973155865)) (node (lf 11584834534455804051482) (lf 1026938369496236116) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 140202833862871) (lf 15235530846) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260681) (lf 7969876246530466807864) (lf 3260681) (lf 3260681))) (node (node (lf 1319057) (lf 1116987273641623596) (lf 1319057) (lf 1319057)) (node (lf 5436416071) (lf 1144046262183395430) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288167) (lf 127552879132686) (lf 135805324288167) (lf 135805324288167)) (lf 3211591))) (node (node (node (lf 204807) (lf 9060139013) (lf 204807) (lf 204807)) (node (lf 97318390292645) (lf 1008908577555300406) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 1022435873004388378) (lf 14698569875) (lf 14698569875)) (node (lf 16175194343) (lf 8117288053041151606810) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456911) (lf 17046290437) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025196665124454420) (lf 8265105217603160948794) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136903762043033) (lf 104460248924220) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986798647) (lf 11006345252) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 139654083960944) (lf 12550627475) (lf 12550627475)) (node (lf 4228341815) (lf 139653278367828) (lf 4228341815) (lf 4228341815)) (node (lf 53332555800609) (lf 855760899175579660) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227927) (lf 13288128572) (lf 3227927) (lf 3227927))) (node (node (lf 88255274378863047984037892) (lf 1144037462197927980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564335817) (lf 1022435872064864268) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738633) (lf 792714902304587796) (lf 66527500738633) (lf 66527500738633)) (lf 3424599))) (node (node (node (lf 1384581) (lf 98965106884660) (lf 1384581) (lf 1384581)) (node (lf 16040583345) (lf 131948912214070) (lf 16040583345) (lf 16040583345)) (node (lf 1761367) (lf 1022439171941974048) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 8191291202118238208026) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403111059) (lf 981902375437156438) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 8855464078357723643962) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765570287405265141786) (lf 1022425980218163268) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 136905775456473) (lf 8191210143922015158310) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87971266199692) (lf 94563234922540) (lf 87971266199692) (lf 87971266199692)) (node (lf 4765294659) (lf 1144039664039788630) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764496) (lf 7969669057857863204878) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457325) (lf 8117540274411494113342) (lf 3457325) (lf 3457325))) (node (node (lf 1368103) (lf 1080962874132054068) (lf 1368103) (lf 1368103)) (node (lf 15906513093) (lf 1022431474152505358) (lf 15906513093) (lf 15906513093)) (node (lf 136905372803241) (lf 122055723565076) (lf 136905372803241) (lf 136905372803241)) (lf 3318163))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 7896044232040197341236) (lf 15503532199) (lf 15503532199)) (node (lf 15906611397) (lf 15234875406) (lf 15906611397) (lf 15906611397)) (node (lf 9150666052579047833768) (lf 7969687076654419230742) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1384601) (lf 1116991671687872519) (lf 1384601) (lf 1384601)) (node (lf 16040386703) (lf 1026938369496236086) (lf 16040386703) (lf 16040386703)) (node (lf 52232641372183) (lf 1022408385884373028) (lf 52232641372183) (lf 52232641372183)) (node (lf 958563) (lf 122056126218266) (lf 958563) (lf 958563))) (node (node (lf 7748434236364146507923) (lf 1035945571099918422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680279) (lf 9150666026733141884986) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956933029675162) (lf 1022438074980466758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521933528) (lf 114360350015526) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 120957017686156) (lf 1026915279751790636) (lf 120957017686156) (lf 120957017686156)) (node (lf 14161633475) (lf 1144050659156230230) (lf 14161633475) (lf 14161633475)) (node (lf 1013430876934635680) (lf 7010456380421731205134) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309873) (lf 120959030493246) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 1080962874132299828) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465414) (lf 16845537300) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958115) (lf 8117396137233185439766) (lf 1958115) (lf 1958115))) (node (node (lf 13624369291) (lf 131948911968263) (lf 13624369291) (lf 13624369291)) (node (lf 11879686313) (lf 1035953265466703926) (lf 11879686313) (lf 11879686313)) (node (lf 135804653068439) (lf 1022431475763118118) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023603) (lf 936836688792485920) (lf 2023603) (lf 2023603))) (node (node (lf 117657878806662) (lf 1035951068658057312) (lf 117657878806662) (lf 117657878806662)) (node (lf 12416622745) (lf 139652607197262) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034767) (lf 1022439175700070488) (lf 53332690034767) (lf 53332690034767)) (node (lf 1148555360443547838) (lf 114361021104176) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6375858203) (lf 981879282807193644) (lf 6375858203) (lf 6375858203)) (node (lf 98531217821732469624815622) (lf 8855473106447699329120) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 8191210130727875624974) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506491) (lf 120960238452816) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1613957) (lf 3506553) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 8486529193584326639668) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353681) (lf 1044959918186889238) (lf 132506252353681) (lf 132506252353681)) (node (lf 892973) (lf 7969930271034297679894) (lf 892973) (lf 892973))) (node (node (lf 2214731791) (lf 1080966172666970119) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 1080966172667134010) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 16845766704) (lf 66526426865737) (lf 66526426865737)) (node (lf 7852564565) (lf 8560289137286418513952) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 1117019160351539302) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998078634) (lf 1080983764853276756) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139653010940122) (lf 666609714691473420) (lf 139653010940122) (lf 139653010940122)) (node (lf 3260685) (lf 114361557975096) (lf 3260685) (lf 3260685))) (node (node (lf 3422871587) (lf 8855401020266358947884) (lf 3422871587) (lf 3422871587)) (node (lf 7047028805) (lf 1022401787203895308) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 84672327663636) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490127))) (node (node (node (lf 598033) (lf 94567060373548) (lf 598033) (lf 598033)) (node (lf 8707655931444491223180) (lf 119852807864374) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132995625029) (lf 1022408385615937568) (lf 51132995625029) (lf 51132995625029)) (node (lf 2089199) (lf 91269800181786) (lf 2089199) (lf 2089199))) (node (node (lf 11879587985) (lf 119855693643860) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025317) (lf 8265123232001670463546) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867454570648) (lf 124809334456380) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17114783975) (lf 118758262374436) (lf 17114783975) (lf 17114783975))) (node (node (lf 981886983751221386) (lf 6862999537914772619308) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819308721) (lf 139654083772500) (lf 12819308721) (lf 12819308721)) (node (lf 12986944728738600452128) (lf 114358605185036) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211553) (lf 14496235580) (lf 3211553) (lf 3211553))) (node (node (lf 125905692565667) (lf 1144040760732860460) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214667) (lf 16845471756) (lf 5302214667) (lf 5302214667)) (node (lf 128108608659657) (lf 8117396136133673811988) (lf 128108608659657) (lf 128108608659657)) (lf 3227993)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 8855274923874838855732) (lf 3288670247) (lf 3288670247)) (node (lf 990906280788394124) (lf 1022405086275698708) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 893003) (lf 7010483406417541988374) (lf 893003) (lf 893003))) (node (node (lf 1138699) (lf 8926117942) (lf 1138699) (lf 1138699)) (node (lf 1071961176731369614) (lf 139652338729014) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 103367511432038389123694614) (lf 1022425978070679588) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974899) (lf 8191102054232423186464) (lf 974899) (lf 974899))) (node (node (lf 10182981044251920580612) (lf 139652339114070) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104703966975552176150) (lf 119852807913550) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810525) (lf 15235334214) (lf 1810525) (lf 1810525)) (node (lf 1121531562716496056) (lf 127554489745446) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375612443) (lf 139649519894572) (lf 6375612443) (lf 6375612443)) (node (lf 55531042054213) (lf 9150593986731289870426) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892579) (lf 7010483402019495477262) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 118760409858116) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 8265105214304626065460) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192783) (lf 1022408384944848918) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859787) (lf 999881586957058070) (lf 1859787) (lf 1859787))) (node (node (lf 1206973497100812292) (lf 17046741046) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16174686377) (lf 1080990361923141686) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571222) (lf 15235072038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859795) (lf 7674701306558673305632) (lf 1859795) (lf 1859795))) (node (node (lf 3825410071) (lf 1117015861950873696) (lf 3825410071) (lf 3825410071)) (node (lf 16711622809) (lf 139653278367822) (lf 16711622809) (lf 16711622809)) (node (lf 6510338127) (lf 16846094424) (lf 6510338127) (lf 6510338127)) (node (lf 3227907) (lf 122057602613296) (lf 3227907) (lf 3227907))) (node (node (lf 10551960982613441822734) (lf 1116987273641574444) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 963880284776317062) (lf 1144046261780742240) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8707908163813707907236) (lf 108861181181966) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3547567) (lf 122060286967896) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (node (lf 33538124898341) (lf 8855473082258443518004) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107603027) (lf 1022405086678351898) (lf 6107603027) (lf 6107603027)) (node (lf 1941733) (lf 8191345243114743496726) (lf 1941733) (lf 1941733))) (node (node (lf 3288473613) (lf 139650460065850) (lf 3288473613) (lf 3288473613)) (node (lf 31339638579221) (lf 981886979388637242) (lf 31339638579221) (lf 31339638579221)) (node (lf 103972048106303450790821912) (lf 1022425979412856888) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712114357) (lf 6789194542823244169252) (lf 16712114357) (lf 16712114357))) (node (node (lf 14563942553) (lf 139653412601863) (lf 14563942553) (lf 14563942553)) (node (lf 9224227823600260169882) (lf 1035951066443415636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690051161) (lf 87970325725196) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195157) (lf 120958627840056) (lf 3195157) (lf 3195157))) (node (node (lf 11476983971) (lf 8412697176895033917484) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 1022413881831981068) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 6493992585651732906004) (lf 1908841) (lf 1908841)) (lf 3342673))) (node (node (node (lf 1106053) (lf 139649520541740) (lf 1106053) (lf 1106053)) (node (lf 11879669927) (lf 136347495546934) (lf 11879669927) (lf 11879669927)) (node (lf 51132995510293) (lf 1022421579755667488) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577312605488510992432) (lf 990876586591354906) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 123154362794068) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 1144034164602519610) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794139) (lf 1859644) (lf 1794139) (lf 1794139)) (node (lf 66528440295481) (lf 8191147093527231856678) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10403094669) (lf 8043591158634331406380) (lf 10403094669) (lf 10403094669)) (node (lf 104465954111648) (lf 9150566962934502342742) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025179345) (lf 122055186694156) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227941) (lf 15570108476) (lf 3227941) (lf 3227941))) (node (node (lf 125906229469349) (lf 837768490630168628) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698504387) (lf 1022405085873045518) (lf 14698504387) (lf 14698504387)) (node (lf 136904835915945) (lf 9932603412) (lf 136904835915945) (lf 136904835915945)) (lf 3359067)))) (node (node (node (node (lf 548899) (lf 3408231) (lf 548899) (lf 548899)) (node (lf 3825541157) (lf 981883680853704756) (lf 3825541157) (lf 3825541157)) (node (lf 1062970472298741900) (lf 1022418280415428628) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 811051) (lf 87970996813846) (lf 811051) (lf 811051))) (node (node (lf 5033271307) (lf 119855693643830) (lf 5033271307) (lf 5033271307)) (node (lf 1369121227708629008) (lf 1080983764853276726) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 135804653084887) (lf 1022439172210409508) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023669) (lf 8191147090228696973344) (lf 2023669) (lf 2023669))) (node (node (lf 12147957909) (lf 1008926172358901850) (lf 12147957909) (lf 12147957909)) (node (lf 66524279136297) (lf 981902372551442510) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321749) (lf 1022439175163199568) (lf 6510321749) (lf 6510321749)) (node (lf 2056379) (lf 11811651632) (lf 2056379) (lf 2056379))) (node (node (lf 4228128783) (lf 8043618180232095678508) (lf 4228128783) (lf 4228128783)) (node (lf 11953940565910847266820) (lf 1144040763819868250) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 57731139018789) (lf 87970459942926) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211577) (lf 114362497499206) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 8265123228703135580212) (lf 3959791659) (lf 3959791659)) (node (lf 12396716465226540187664) (lf 124804636573718) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1663147) (lf 8191210135125922136086) (lf 1663147) (lf 1663147))) (node (node (lf 11611021453) (lf 102263507550266) (lf 11611021453) (lf 11611021453)) (node (lf 3959857203) (lf 139654083772470) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 1022425978875985968) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 107762877497376) (lf 2007157) (lf 2007157))) (node (node (lf 5972893717) (lf 139653010219104) (lf 5972893717) (lf 5972893717)) (node (lf 33539064487963) (lf 139654620708942) (lf 33539064487963) (lf 33539064487963)) (node (lf 6376054863) (lf 15235514460) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 12348522552) (lf 3178761) (lf 3178761))) (node (node (lf 1297089471455625232) (lf 1008900880974118956) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1035945575395639430) (lf 1144046262049177700) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108203214782563847118798918) (lf 8191345238716696985614) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260741) (lf 127558247841886) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (node (lf 33538124849165) (lf 1144050656874528820) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134467) (lf 1022421579353014298) (lf 14430134467) (lf 14430134467)) (node (lf 7584211047) (lf 720660606801412122) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436219409) (lf 131950455947342) (lf 5436219409) (lf 5436219409)) (node (lf 33538661720085) (lf 1116994970223018042) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930391) (lf 1044959920468590648) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 7010591500505180471332) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107127827) (lf 139654083772421) (lf 6107127827) (lf 6107127827)) (node (lf 4094074925) (lf 1035953265466703956) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018337) (lf 7010555458514021908492) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326229) (lf 999903577189630012) (lf 3326229) (lf 3326229))) (node (node (lf 55528357437477) (lf 8486511174787770613804) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399365) (lf 1022424876948422668) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 90169885884436) (lf 66528037642343) (lf 66528037642343)) (lf 3490133))) (node (node (node (lf 1646727) (lf 98959670804487) (lf 1646727) (lf 1646727)) (node (lf 11879637135) (lf 123151745450038) (lf 11879637135) (lf 11879637135)) (node (lf 102762974726248130400632852) (lf 1022435873407041568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506789224625) (lf 8191210137324945391642) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403094675) (lf 17046741076) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296204436) (lf 9150593969139103825978) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12765570287955625000986) (lf 12751495230) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 13872496543863466033208) (lf 999890383050080294) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14832378005) (lf 9150395803058917769260) (lf 14832378005) (lf 14832378005)) (node (lf 104465954111648) (lf 9150593984532266614870) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709890961569) (lf 5903633721598635327502) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260711) (lf 7969930293024530235454) (lf 3260711) (lf 3260711))) (node (node (lf 8412526037914533249156) (lf 981883680853508148) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832722117) (lf 1022418280012775438) (lf 14832722117) (lf 14832722117)) (node (lf 136904835899593) (lf 114359142055956) (lf 136904835899593) (lf 136904835899593)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 981883680853753908) (lf 7046897705) (lf 7046897705)) (node (lf 52232238784527) (lf 1022435872601735188) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941731) (lf 8117315072439892623382) (lf 1941731) (lf 1941731))) (node (node (lf 10403045515) (lf 125351036895239) (lf 10403045515) (lf 10403045515)) (node (lf 16174686381) (lf 1035951066443415606) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631495) (lf 1022413883576811558) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007219) (lf 8191183119025716002848) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546404981246148614) (lf 139652607565914) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94300641405253634983526424) (lf 1008926169741606990) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1810651) (lf 15235416144) (lf 1810651) (lf 1810651)) (node (lf 208914457788476) (lf 8191246178216592326704) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 4228079639) (lf 8855274919476792344620) (lf 4228079639) (lf 4228079639)) (node (lf 1630279) (lf 8486529217773582450784) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 101164599672846) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359035) (lf 120959567364166) (lf 3359035) (lf 3359035)))) (node (node (node (lf 565253) (lf 3408249) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 8486511179185817124916) (lf 11611234443) (lf 11611234443)) (node (lf 16175079633) (lf 1022435872735952918) (lf 16175079633) (lf 16175079633)) (node (lf 925805) (lf 107762206408726) (lf 925805) (lf 925805))) (node (node (lf 5301739535) (lf 1026922978682372154) (lf 5301739535) (lf 5301739535)) (node (lf 12550840499) (lf 981886979388588090) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 1022438073504071728) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131061) (lf 114359947362336) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 1117018059967332359) (lf 10268893333) (lf 10268893333)) (node (lf 11584834534455803985946) (lf 1080981565829988436) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 140202699612375) (lf 16846143582) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293449) (lf 8117450199120411656248) (lf 3293449) (lf 3293449))) (node (node (lf 1843361) (lf 139649520140332) (lf 1843361) (lf 1843361)) (node (lf 5973286983) (lf 1144050660901060720) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 6051207677487115059220) (lf 128108608413863) (lf 128108608413863)) (lf 3227975))) (node (node (node (lf 335879) (lf 8926167047) (lf 335879) (lf 335879)) (node (lf 97318390243469) (lf 1035930175722176566) (lf 97318390243469) (lf 97318390243469)) (node (lf 981902380672499858) (lf 1022438072027676698) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114734831) (lf 8191075029336124031002) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940559) (lf 17046741070) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 8486466146488078221370) (lf 101716973740197) (lf 101716973740197)) (node (lf 136904298930377) (lf 124807857881148) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986667575) (lf 8191210142822503530532) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 139654620815480) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 1080990361923141716) (lf 1564859) (lf 1564859)) (node (lf 53332555735073) (lf 9395732492) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277079) (lf 972891874627551292) (lf 3277079) (lf 3277079))) (node (node (lf 88255274414891845003001860) (lf 8486529189186280128556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638077641) (lf 1022438071088152588) (lf 15638077641) (lf 15638077641)) (node (lf 66527500738601) (lf 96766955749396) (lf 66527500738601) (lf 66527500738601)) (lf 3473751))) (node (node (node (lf 1646725) (lf 1026919680013271092) (lf 1646725) (lf 1646725)) (node (lf 16040468623) (lf 136347495596086) (lf 16040468623) (lf 16040468623)) (node (lf 48934106587159) (lf 1044959918857977888) (lf 48934106587159) (lf 48934106587159)) (node (lf 1085498367919390896) (lf 114359544709146) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013723795) (lf 981902375571374166) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 1144039662160740410) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610379350171) (lf 15235317828) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905775325369) (lf 104464745218086) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 990879889287708812) (lf 94563637575724) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 13356277955) (lf 9150621006130030886998) (lf 13356277955) (lf 13356277955)) (node (lf 8302034753247350751392) (lf 8117243010447808053262) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522861) (lf 8191327250706466537534) (lf 3522861) (lf 3522861))) (node (node (lf 10846928731713944436742) (lf 1116991671687888948) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14027366541) (lf 1022435872199081998) (lf 14027366541) (lf 14027366541)) (node (lf 9150666052579048063176) (lf 127553281785876) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375457))))) (node (node (node (node (node (lf 286727) (lf 3375461) (lf 286727) (lf 286727)) (node (lf 1035920284480454790) (lf 8043618184630142189620) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14832672909) (lf 16845488142) (lf 14832672909) (lf 14832672909)) (node (lf 9150666052578913616040) (lf 8117261029244364079126) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1646745) (lf 139650057412660) (lf 1646745) (lf 1646745)) (node (lf 855780697633505422) (lf 1035945568885194806) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 103367511432038939215151174) (lf 1022418281489170468) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958547) (lf 127553684439066) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 1080981567239487574) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 1144046259230605370) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029609626) (lf 1022439174492110918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521933496) (lf 118758396592166) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214813719) (lf 1035922479140749356) (lf 2214813719) (lf 2214813719)) (node (lf 8338874188302428700867) (lf 8412724223781565628506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 7969687072256372719630) (lf 827491) (lf 827491)) (node (lf 3375413) (lf 122058542137406) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 1116991671688134708) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929465358) (lf 1022401787874983958) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056431) (lf 101165136543766) (lf 2056431) (lf 2056431))) (node (node (lf 7453250302387237781643) (lf 131950455947318) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833321) (lf 1080989262411497526) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804116066455) (lf 1022435873809694758) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056419) (lf 972865486348320800) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 1080987064797626464) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 1080987063388209230) (lf 16711622837) (lf 16711622837)) (node (lf 6510338139) (lf 1044959922616074328) (lf 6510338139) (lf 6510338139)) (node (lf 1148555359906676926) (lf 8191327243009885143088) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 4228046863) (lf 1008900880974069804) (lf 4228046863) (lf 4228046863)) (node (lf 118210990497987) (lf 9150621011627589025888) (lf 118210990497987) (lf 118210990497987)) (node (lf 134705543946405) (lf 104463134605326) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522875) (lf 122059750096976) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 8855464075059188760628) (lf 12550758539) (lf 12550758539)) (node (lf 1080987069898621072) (lf 10067140630) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175177957) (lf 114359276273686) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473615) (lf 1080966174210916410) (lf 3288473615) (lf 3288473615)) (node (lf 837768498751226002) (lf 1116994970222968890) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526426865689) (lf 124806918275128) (lf 66526426865689) (lf 66526426865689)) (node (lf 7852564533) (lf 122056528871456) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 1117019160485757030) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998078618) (lf 1117012562409111636) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139653010940118) (lf 81373255860236) (lf 139653010940118) (lf 139653010940118)) (node (lf 3293453) (lf 8117540271112959230008) (lf 3293453) (lf 3293453))) (node (node (lf 11208532131) (lf 9150548925446248644652) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 1022405085738827788) (lf 5973352521) (lf 5973352521)) (node (lf 8781695141208057757862) (lf 7969714097152671875092) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211601))) (node (node (node (lf 335897) (lf 963864887317676076) (lf 335897) (lf 335897)) (node (lf 1062946280693907596) (lf 123151745400886) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51133264076869) (lf 1022413883174158368) (lf 51133264076869) (lf 51133264076869)) (node (lf 1974385) (lf 96767358402586) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 119855827861588) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025301) (lf 8486484160886587736122) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117012018962432152) (lf 124809468690492) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114783959) (lf 120957285662756) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805797013) (lf 810742496161595436) (lf 10805797013) (lf 10805797013)) (node (lf 12819308705) (lf 139654620708948) (lf 12819308705) (lf 12819308705)) (node (lf 123710025212121) (lf 8191327223218675843084) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244321) (lf 999920069864292412) (lf 3244321) (lf 3244321))) (node (node (lf 125906229436579) (lf 9150666019036560490540) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663171) (lf 1022398488803180558) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 101165002326036) (lf 136905372803303) (lf 136905372803303)) (lf 3277145)))) (node (node (node (node (lf 548875) (lf 3506533) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 9150422829054728552500) (lf 3825541159) (lf 3825541159)) (node (lf 1062963874826322060) (lf 1022407285298987028) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 892971) (lf 7969714098252183502870) (lf 892971) (lf 892971))) (node (node (lf 1006739467) (lf 9060335670) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731336846) (lf 1008926169741606966) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 122610110882003) (lf 1022431475628900388) (lf 122610110882003) (lf 122610110882003)) (node (lf 811091) (lf 91270202834976) (lf 811091) (lf 811091))) (node (node (lf 83418980840614172431630340) (lf 139652338728967) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730988573316399126) (lf 123151745450062) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555817045) (lf 16845946950) (lf 53332555817045) (lf 53332555817045)) (node (lf 1121530463204868280) (lf 828759092486406192) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214780943) (lf 837764093925867564) (lf 2214780943) (lf 2214780943)) (node (lf 11953868501719538221060) (lf 1144037465284935770) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859779) (lf 7969714093854136991758) (lf 1859779) (lf 1859779)) (node (lf 3473719) (lf 120959433146436) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 8855401024664405458996) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412305) (lf 1022413882503069718) (lf 53331750412305) (lf 53331750412305)) (node (lf 1859755) (lf 10066821142) (lf 1859755) (lf 1859755))) (node (node (lf 1206988890263601156) (lf 17046757430) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16174686353) (lf 1117019159478976566) (lf 16174686353) (lf 16174686353)) (node (lf 9076770979996205891734) (lf 16845684774) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859763) (lf 7969849211738563002400) (lf 1859763) (lf 1859763))) (node (node (lf 5972893719) (lf 139653009899525) (lf 5972893719) (lf 5972893719)) (node (lf 1116994424494424216) (lf 139653412601934) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232909938767) (lf 1022439175968505948) (lf 52232909938767) (lf 52232909938767)) (node (lf 3416479) (lf 127555160834096) (lf 3416479) (lf 3416479))) (node (node (lf 1318945) (lf 139649520091180) (lf 1318945) (lf 1318945)) (node (lf 1035937878814244998) (lf 1144050659827318880) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003056068993060733092) (lf 7969930266636251168782) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178821) (lf 127557845188696) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 33538393350181) (lf 9150620987438333214772) (lf 33538393350181) (lf 33538393350181)) (node (lf 5704933395) (lf 1022407285701640218) (lf 5704933395) (lf 5704933395)) (node (lf 15906676909) (lf 120956346138646) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 139650460082234) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286629) (lf 1008908577555513402) (lf 33538930286629) (lf 33538930286629)) (node (lf 103972048137830297584074776) (lf 1022431476971077688) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16443547829) (lf 792723698397610020) (lf 16443547829) (lf 16443547829))) (node (node (lf 14564139161) (lf 139653412872294) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504365) (lf 1080987063388209236) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051153) (lf 7010501415318493364236) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227925) (lf 122058139484216) (lf 3227925) (lf 3227925))) (node (node (lf 12013854883) (lf 8855419034664868462636) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 1022418279878557708) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 7010501419716539875348) (lf 62129454243941) (lf 62129454243941)) (lf 3375445))) (node (node (node (lf 1187975) (lf 139649520558124) (lf 1187975) (lf 1187975)) (node (lf 12819243179) (lf 17046290486) (lf 12819243179) (lf 12819243179)) (node (lf 64327135043605) (lf 1022424878290599968) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 999883785980313626) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812111379) (lf 125351037140999) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 8412724206189379584058) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52233044189211) (lf 2056252) (lf 52233044189211) (lf 52233044189211)) (node (lf 66527500640313) (lf 96768163708966) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14832328853) (lf 8264952087519248678956) (lf 14832328853) (lf 14832328853)) (node (lf 12752191664) (lf 1144034166481567830) (lf 12752191664) (lf 12752191664)) (node (lf 123710025179297) (lf 127552744914956) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260709) (lf 107764890763326) (lf 3260709) (lf 3260709))) (node (node (lf 125906229502117) (lf 98961281433652) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698504331) (lf 1022407284896333838) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803301) (lf 104463537258516) (lf 136905372803301) (lf 136905372803301)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1080962874132250676) (lf 7046766629) (lf 7046766629)) (node (lf 44535523139599) (lf 124804502355988) (lf 44535523139599) (lf 44535523139599)) (node (lf 614443) (lf 6789140491931134230550) (lf 614443) (lf 614443))) (node (node (lf 1812062219) (lf 123154228576310) (lf 1812062219) (lf 1812062219)) (node (lf 1369155862660448272) (lf 1117012562409111606) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 122610110881943) (lf 1044959919126413348) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056437) (lf 96767761055776) (lf 2056437) (lf 2056437))) (node (node (lf 810731505810817156) (lf 1117012563281772634) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136281) (lf 1080981565829988430) (lf 66524279136281) (lf 66524279136281)) (node (lf 1567305453124927572) (lf 1130525566220091472) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 208914994790492) (lf 8191210149419573297200) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 6375612431) (lf 8264979109117012951084) (lf 6375612431) (lf 6375612431)) (node (lf 15369543875) (lf 9150666044325327929434) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076773038304280644) (lf 90169483231246) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227961) (lf 8117540278809540624454) (lf 3227961) (lf 3227961)))) (node (node (node (lf 106501) (lf 3506547) (lf 106501) (lf 106501)) (node (lf 1417387) (lf 8855419039062914973748) (lf 1417387) (lf 1417387)) (node (lf 12396716473473078722576) (lf 1022425977131155478) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9224444023323630321834) (lf 8560145016600784257046) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187981) (lf 963872583764852794) (lf 1187981) (lf 1187981)) (node (lf 3557187619) (lf 139654620708918) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348821) (lf 1022431476434206768) (lf 53332287348821) (lf 53332287348821)) (node (lf 991349) (lf 108862389141536) (lf 991349) (lf 991349))) (node (node (lf 3825475609) (lf 1035953267547095140) (lf 3825475609) (lf 3825475609)) (node (lf 34638576050203) (lf 981902372551442516) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195735) (lf 16846127196) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211529) (lf 8117423177522647384120) (lf 3211529) (lf 3211529))) (node (node (lf 1319065) (lf 1026915279752036396) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 1144050660095754340) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 120955809267726) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342661))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 102259816349750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134419) (lf 1022425977399590938) (lf 14430134419) (lf 14430134419)) (node (lf 7584211023) (lf 7010483408616565243930) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 136348368306254) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 139650459664442) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509721) (lf 15235219512) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147447) (lf 101166076067876) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107127819) (lf 139654083944560) (lf 6107127819) (lf 6107127819)) (node (lf 1423171021246464044) (lf 1080989262411497556) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332689952801) (lf 96766418878476) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162391) (lf 12751192124) (lf 3162391) (lf 3162391))) (node (node (lf 55528894341157) (lf 8855446056262632734764) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270277) (lf 1022425976460066828) (lf 14564270277) (lf 14564270277)) (node (lf 66527500754985) (lf 91269397528596) (lf 66527500754985) (lf 66527500754985)) (lf 3359063))) (node (node (node (lf 1187973) (lf 837768495663366196) (lf 1187973) (lf 1187973)) (node (lf 16040468647) (lf 125351037141046) (lf 16040468647) (lf 16040468647)) (node (lf 102762974726246480931749908) (lf 990879885596262432) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587536) (lf 104463939911706) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 17046339591) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930803) (lf 1144037463137452090) (lf 34638441930803) (lf 34638441930803)) (node (lf 12765570287955624935450) (lf 15235268670) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 113643491687329514818043960) (lf 11140562982) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14832377997) (lf 1144013272941756460) (lf 14832377997) (lf 14832377997)) (node (lf 12349472928) (lf 1144037465016500310) (lf 12349472928) (lf 12349472928)) (node (lf 123709890896033) (lf 675618013457858574) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309863) (lf 8191291221909447508030) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113556504708) (lf 1008905279020384308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624713357) (lf 124804099702798) (lf 13624713357) (lf 13624713357)) (node (lf 136904835899561) (lf 118757188632596) (lf 136904835899561) (lf 136904835899561)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 1008905279020630068) (lf 11342766245) (lf 11342766245)) (node (lf 61028331806735) (lf 1022438071625023508) (lf 61028331806735) (lf 61028331806735)) (node (lf 2056429) (lf 91269531746326) (lf 2056429) (lf 2056429))) (node (node (lf 11476787339) (lf 126452763508790) (lf 11476787339) (lf 11476787339)) (node (lf 1450153) (lf 1080987063388209206) (lf 1450153) (lf 1450153)) (node (lf 122609976631447) (lf 1022418281623388198) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056439) (lf 101165807632416) (lf 2056439) (lf 2056439))) (node (node (lf 83573018345606) (lf 1026943867054456839) (lf 83573018345606) (lf 83573018345606)) (node (lf 11511308765289750265880) (lf 1026940568519524430) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1843421) (lf 16846028880) (lf 1843421) (lf 1843421)) (node (lf 1711431637323710524) (lf 108863462883376) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6375563287) (lf 1144016571476688940) (lf 6375563287) (lf 6375563287)) (node (lf 56630687899719) (lf 8855464099248444571744) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132901) (lf 999877188910546958) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391803) (lf 122059079008326) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155205) (lf 3424633) (lf 1155205) (lf 1155205)) (node (lf 1400995) (lf 8855446060660679245876) (lf 1400995) (lf 1400995)) (node (lf 15101206673) (lf 990874388038123542) (lf 15101206673) (lf 15101206673)) (node (lf 7584194605) (lf 7969885235038023893014) (lf 7584194605) (lf 7584194605))) (node (node (lf 79174434898054) (lf 1035930177802911802) (lf 79174434898054) (lf 79174434898054)) (node (lf 12148170915) (lf 1008908577555464250) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332425) (lf 1044959919931719728) (lf 53332287332425) (lf 53332287332425)) (node (lf 958565) (lf 118757993938976) (lf 958565) (lf 958565))) (node (node (lf 10805780631) (lf 139653278638180) (lf 10805780631) (lf 10805780631)) (node (lf 11584825526706189451290) (lf 1008926169741606996) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1144037465621479638) (lf 15571116136) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326217) (lf 108863999754296) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 8043744281021662281772) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 1022395190134030348) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 6789077440436839301140) (lf 131407143297191) (lf 131407143297191)) (lf 3293511))) (node (node (node (lf 598023) (lf 810742499852582956) (lf 598023) (lf 598023)) (node (lf 130304007577765) (lf 139650459451446) (lf 130304007577765) (lf 130304007577765)) (node (lf 51133264076883) (lf 1044959918455324698) (lf 51133264076883) (lf 51133264076883)) (node (lf 1974511) (lf 87971265249306) (lf 1974511) (lf 1974511))) (node (node (lf 10805715085) (lf 17046290439) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 8855401027962940342330) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930329) (lf 118753900298300) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114800375) (lf 8191246171619522560036) (lf 17114800375) (lf 17114800375))) (node (node (lf 12550627467) (lf 139654620708871) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 1117019159478976596) (lf 17114325179) (lf 17114325179)) (node (lf 53332287299617) (lf 8191210129628363997196) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 999913472794427452) (lf 3293463) (lf 3293463))) (node (node (lf 88255274414894044026257412) (lf 8855464070661142249516) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15638143177) (lf 1022439170599796748) (lf 15638143177) (lf 15638143177)) (node (lf 108807751456828358694338600) (lf 7010591491709087449108) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490135))) (node (node (node (lf 1253521) (lf 1026919677798285319) (lf 1253521) (lf 1253521)) (node (lf 11476983951) (lf 17046339638) (lf 11476983951) (lf 11476983951)) (node (lf 52232775721031) (lf 10738229280) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367650955440) (lf 118757591285786) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161207443) (lf 1008923973335646294) (lf 14161207443) (lf 14161207443)) (node (lf 65425170178103) (lf 8855473085556978401338) (lf 65425170178103) (lf 65425170178103)) (node (lf 122610245066907) (lf 16845930564) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905641238713) (lf 7969885243834116915238) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 120957017735316) (lf 963864884029079596) (lf 120957017735316) (lf 120957017735316)) (node (lf 13624713411) (lf 1144040763551432790) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714764448) (lf 8191029986742780477454) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211569) (lf 118760007204926) (lf 3211569) (lf 3211569))) (node (node (lf 10847144904496058220550) (lf 139650056765492) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15906611409) (lf 1022438071222370318) (lf 15906611409) (lf 15906611409)) (node (lf 9150666052579048063144) (lf 5903651740395191353366) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p28869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c43848675217a3fb239dc73b00d54016860810d0e9b1f8c3a0c8490e990a663a090050531265e1a88996a18725dc1a8899ea1830f0c26850bf99fe1cda3f2c7e5107242e63b381b4a163110433a85fb0c66189c85c90b12177014485d50b9a17242f631380510c6642ee02a828aa1731c4c388808b09b642d629f8d3d0e2242d485bd0b70a46149458d50b7965614bc5bb50b58e261c445c787130e2242ce5b78529164903e607c8740a163137c222c44501151e36420878c906721044198692a07f20e43f24d418db2121c81f85b48f8f1f1c67fc8490e8125c60a6888181ca022a434c869117a189c33c86771102010c0228d411936165467f485f86a60d4442f488181d21a5c34f8707045a42cc38886a70c4e022c80780570b8a253c6a08caf0b66343a434c8bd0d4e1a7c3138697216a21a42f786790cee16a438385ab045a03a4022808b004a08b419382ab03e121a645e862710d2220411685fb0cf122f634f86270d2e17e433b88bb87b61c12440c86911761c5467782af110122ee43490b50c66189c38a867d19de22040718267064e22ec8588a0a91770d444b84881864e22047f688bb06a221f2440c8bd06a22202856c0e7011521a685a869f0d2e1c1c2fd85f919de42b41a88868a15b189c38a88bd117642b485b808a90d31aac319869712e221a417750b78cfa039c1bb486986a6010485b886901160ab40dd8376a16f18cc155837702e6099a4b8c88110fa0d4c04582ad12e202d413350b58d561a7c38a8697216617bc677832d0e1233640a6814905de30941688a0b06ee0d4c1558970a1671a7c34b8705029e1c1a858c35513312d062888b40a15f1f3c23a50ad917a22ec156473b8e7604344118750a05701ac81587e6a15342a439c50ab8fca42a641c87c88edb20e43b650a781ba022a852c14f01150dd61518374855b0abc156808aa14708d41a9833ca1430a7484fc65f051942767e086c12137183438b5099a0ee142431b845b08b208f484bc2390069425616282c320994156388866520a9424e15c81591fae13d43d3c7a70f5a1fda848c7110dca1984391430f8dba0c3a837d06f0e45423e3f8848d0fb721043ed47c5900a1f12846c0e90115422e3d687a6a1130a6c1444817905a205a843c2b906b60ce2842c7ff0ac5420e7f1884aa103114429184f2a0ff056429384f6a0fb213c3ff507b82c60d2283cc1631f8d41062c49040a0ef18b43568508861f046c1875051874216d27ddc0db017d3ee61ec808a86971c547dc834b1f760b0c1629050a0eb40ac0354fb98e2a18d412282471f711e5e3b388390f2d1fa63f4879b8ff61e6a839c451091141c62de8602a0df1a941a248218cbe19f230cc8210c3141b632e8720a0d7046c72850698dce1c82833c3a11f3d413e38a86b105860b14827850aa0cb1c5428d81630a0e141431a86b106991cbe397884c8e671ccc831c84b0e310d2638a824106ba0d22830c2410c6d417e38a824106c619941a286a50e513f2e3288fcaa0bb08ec7e5505b90b21fb282cc65d0e4d200e3608a268e631cc4401502d80d640b4190505781f60492272c7150691138625b84888963138404384e4895712c435184aa8b6f16242db505586c61c8a40fc733103e18623fac7310fe9414e38a834aa0971c5482547ef909e1fba828c3ef209f0fb401a504d87d60f9c01a503b8ca240ea825c15b069541262c785910069411e3368827909a213c41350118ca24042822c2410519410e3158627068941061d085b6a07f205c41687dca07b18643f9882d104140ee05c8268a073050c08f50378896121a81ac7ed10b2212a819c663040d40c60798116a05f0c7c035902d8f3240ae411873aa0530df41d742f58086087c0e381f485d70bac34e82f481f321243b240f781f203dc3595027857a0d12812c48f092a1aca811c10309fe1172810c041028e022a801c5bd07a6400a80fc58d0b7e18da80ec1c703e607c436782eea037071c0f9501780ae405a80cc221043e098a80bc383075940562ff83b320270f341e7840aa0231c5411d8636a0070154801500f80aa088c045500d84320c6a000c00d000208540ec500b8a0218da804c2370ca2401e1f48636a00b21243bf5003840e00cc1d85001879e111a7ffc05707a6022a7fecec90cd23af27fdc3651d2d3fe60b982f29fef0d9c1b58f188ed721243b54ff380aa3fca7fac21f00aa071c1034ff3840e007404547b9801e000c000806b07461cd43cfc8470f711d8e38886df1fdd10e621c808a835b0d040d6879f109e1d8a19dcff109ee0cec3f686890e66212c38f4ff18f3a1e94399873110961fd427a84f70d0e183438f4fef8cca0d843914fed86560cb40454feb87ba022a7f4cfe90e3e212c399879d105e0ce430a86929fd3182c307869306723f9e41988410f413f9603f84e29fc721643ce4fb79f6e142a7e3c7151f8d3f86188836c9f9f161c36386431f9d3f7e25b85609fbb162c2d44fcd8e263f327edc32705dd3f661eb87049faf05641a04fd5872e00d27e9c1b703d2022a7e8c6c30c8a0d5438c4fcf83ae166a7e6c3e90a113f2e05c82669f931c541a24fc784760d227e2c2b9067d3f0e16182069f83113428984f29f7f0df41e686cb07353ef60ac833c9f771424358834a9f7314247dbc45908b600d22ffc383076917f62fe80890bfd) (ReplayFast.packedGroup 6 0x17447da50f9a06a1c5a87bc7c30fe515960c48564a1eb124c2744fdf8a2a3f7a879c4530a36140a878cd9503223602876c53d14d6435454a502f843240ba872c22f0c01435622690cb87c613ca152c2a9054a022a84cc4710fa61fc2849c0fb023d41be35d84c10de141462608a7a88af12ac2548457023d408e2298502a03b1b2c3005015897a1bc27fdc22f0c093ede289909c9a830df41d848818a6a29aa42cc4b90de1213e01b90ca90931c4c84c48478b123502420c35b212520fe3898fb69073010c80e45a98b1616a241bc6d920a120d6388906e905f015c80a482d8d4643b2415c64b21a9208e11688809027123c811480986ce3fea2cbc5870b2d042e01c810a8b6b16242da41df8076077a0edc03b03b5077601d81dc83b300ec0ec4391807a0e421c7c03d071d0e4e01e8392815f00dc05740ab806e02aa056c037015902c601b80b0823b012c08e410f8072043a0ffc04d03fd0806026820083fb01340fe4111807204421cac03d0729078601d81e084070134101410d807204321d2c04f07490e8e02783a28fa3213c3e84805909e202239ec8590e791f5e42c88128f9721643eb47b590461ed23bac8230ee91dbe411876e8e8b208c3a2478390461e0a3dec8230f95005e41c80168f6720e43d9475b90721d6a3a7c8390e9d1eb641c87bc8f231eb43c8477d8f5a1df23efc8050fbd1f5640287d48c3320b430c480b905a20aa3fdc841107d1e2642087888fa721043e947f99082202a3d5c7ab0ff11ede3d587b68fd71eac3f547cd8f561f323e0c7ab0f811e163fd87848eef1fec3bb47718ff61dc23d8c8490f611cae423872a8ee7211c3b94693906e1a4a39fc8350d251cf6417869280d71cfc03547378e7a01aa39ac73700d51cb639a806a802f1cb400b459b83a2166a2ccc5870b31166e2c3859a8707015c1c1485f80a2217a2f3c58f0bcd40e60299038a1931c448644fbb80a23eea858c58d21614176328905ca1af192487250a1846e428282cc71120b141b6388906ca0d31c44834503380aa40ca818c041206140a602b9028a0af014c82b50278e2a409a80dc21f2035400e11290029fdf1c447f7420780aa081a1d8c05707610ed602b83b4875f015c1d743ad80ae0eb21d9c057076517fe02b85fe8e4b1c4439247238e221c8a393c7110e4d1c8638887208e531c4439441f3808607ca283c7130a0d14163898504869b1c541a6450b8e26142a281c7130a0514263898508870f163c1c345cb8b1a172a090c0530241049602981248247014c09140bf80a202fa08bc041022d047e029811e8b57162c2d545af8b1616ba2e4c58d0b91171e2c685c68b8b16342e245c38b1a170a0f8c04303e107e602181f883eb010c0fa41f7808607da1cdc04507350d1e38a83468b5b162c2d645b18b1616c2434c05110d10abe02182aea0ef1c4c83b4fbf808a3efa6a8c253049e3542869c3a11f411cae3958016a18f028431b50bd80d6042c3a087369ccb399474781891b3141f625e8e4aa00b3cbc79486ef1e213f663178247048a1acc7e1c45508ae00d26e4ceab1ec2157c7b240a78c5e029a43bc135007a4012053c62d014e4122434c0dd10bd0e0e1c183ae90c31a64350870490bf028405f479d8c86075c12b470f80ae12aa2d4c6cb1fb216a2386c70d0d2a1c3a3bcc4f10b09179e1e883d7070d13c626e90bc868b3a246e482d31d390abe039802503e901b6157807b008601b40208be50bce0d1427890d310bd13c6020804321a60abc3b1804510d2218449f807700f601e45f285e700fa3fcc03682a30cbe0d142e6876310ee0a241198635119a1afc2c38645115a221c4a582b30db6075c2cc877910162164420879d105e21447e286930e3e054c27884490a1a142448c48778d7e191432f876306b22334443823503ae0ad4863877890c3435c3b1886c868b0a8c32f824106ba0a247e18344909b41f4426485f807e010c86a885f10ee0d5443050ef826640ba876c69b09221c22875c8571fa11e1e35f86410b0e201c3c3884b0b360b6c236871ea1d31afc32087188ef3161c40387790b32095c2e682930cf11dee416877aa1cf3b6c6f682d31e69439601f8045087a1052871c3e31f81438632d86788f8720b43e150df803600642808164a1bb010401f801b003206140bd90db89fa0592399c7330f3940162359004858f0b1c35950d98082010c869480d85ae1e2e406882d0f15435e01f804321ab0a7411b8264a1a70c9c17550d18c5619f27f3cfe70d25433e2ca8d3ea19b082c65550bfa17e01aa865c06b217e02c2864c65d0e45431e42c879d067142d621e8676a163196c2e247ed8fda21643fe856097cb197c151867890d3162c36585ef0b510abe157803f008621a43888633216219d4132886d007e010c5f24c9b905a20325f2ccc5193609445f250b1855e00fc0228631081d1ce641c873900d542a6854806a9a1f202c4208850917b050404542af90d242c468786270cfa22f438987110d3e1a5c15782ad1fda1c2426d84df216943164b888810e111d5e4238756a17b137c045488182962202687c05100ae42f438190c51a1e431a418c84f10621a4a687cd1f1a1e106c60350c78d52014c02b869f095e234469684831a1d43160298c4aa17b014c38888af189642f41808cd8a17b015465750b190d222f4220869f0d2e)) (q (ReplayFast.packedGroup 6 0x112c8c851bf868e1394352862b0e4546f625b8562a3771d143a851b9a0ea46e28a9c36322a546e63f384cca36f12f425b8b62a36b03ec09047fd8ac61f2c3fe51b385660c2a8d8c1d70d8e16628d7c6d3106546b611b828ca357032c05851a982b20cfa8cac6410c8a277a813c44d09e93f6615e8fd9204d410e2c983908fa31f448ca905f1731210626a91988fa3143405e90430fa22c1c5b281590d82113442084f50c1e43e28cbc6e90d651f4628f87d0a2db19344aac6cf1fb91f4682187d1066202f45d68bbd0d6e465c2868b65089a1304212895506260c5c8b690d48fa3410c3e88a530a1a2d9459990d50fea21548c1d073228e27a28bfc61309e541ce361864523051f4682180bd0a3e2eb415e86cd064e0bbc083895b12ae14345b286c1089a45fc5c1811b0dba12dc83984750fa21f62821d19522111c9e39287270d4a410a8d3c099006946963328720a34702e40f7826aa343191438b519f8db61b5c5dc519d86ba45e28cdc35d05360dca8ccc6e32315465e36b8bbca32b147c8b051938dbe462a8c8c11b231f12e4244518d8dba1b5c5c0518b8d9a0c9c384518982360e842465187827a047a8b0d1610a8946160f785aa92ab14348b48bbd16ca25544ac86d7213a130421287ff107a15843788563062a0c5c06983c90869460e1aa871ea303162436d8832a2ff1c5437186cd064e0af47ec82ef02de414a8bec2bd068d45ee1ad8b06a2f309048135177846a0d4c84351758172194411b91738536099a8b8c187031638c28b7c60b0e2d45b63f887f50fa6215423a871b0e2e182c322883306ae0aec3d4874f021545ae092905701fa0d1a8b4c6b70d822d8a8b3c73d1095459615c830ea2c7022404284eaa2c33fbc3738540a2bf1b5c212515d910212228adc11b0dba138622584e09fb71b347ed51598c6a099a8abc143024538de08d8e36a2ab13dc1f18b30a2a719941208834a2a309147e448458e6221128a7c2bd05dd453609f811ea29701fc27551498c9a0e6a8a3c29b20b945161f48eb6a287058c89e5141846a0ad419f513f84763f2289ec3e90a3a142289dc2bd0d6544ae4268562a2431f4c3fd883308ea0b3437a4435a15210d288ec72f0e2d443e32086bf0e2d43f62f18704a1f71b9433087209f830d748924eb78ca202e42084aad8b9a0e742e140bd817a2ad2544c6e10bc61c142498a7b8cc6170a535c1cb03e122960b1834a8fab1f5442a48a386fa0eb2440c7df0d251eee35b86d5225e12e47e0839d0fe244ec2e143b587be170a1ccc6610dca172c2e182250c0d0de675e8eb70836365205ec0bd05970d84848411986f60e943dd87b1072102f605e8119059622040438a6b073214d45448ab508a6134c83486e70c520de21ccca6b017a04641658881155a0e6454483a11f3e0f441da45a988d637ea1ccc0bd02320b2c440808708a6134c1cc90fb0a32140c2bd862107aa0f3c1ee8fdd0d2a115a1dac3cf0a3615ea05eca6b152a2ab429985a9017a2a221ccc1191102137416580870dc6115c1e781bd0b05046654f90fd059622041da8119152a43ec326839907d21474281840b0d360f7487943b594d62a7c87e82cb11022ab408c8a9507d20ed454483a11f3e0f447d684b714f50ed604386e309b2114c1bcc4ad2126142a08ccaad14d6196454f90fd059622041db80870b12228c45285a91512048c36c83a11ca207147cf8119106e16dc1e883cf076a0f341088fad1f4e0de47c884b7085e440e1c790518f6e01aa2d4d10f059744ac2d4911d1102148453582cb14f51f5e41b86f10fae20ea2d6c64d1fb90b2e5568a89074219645598a9f097a1adc36985890a2a112c89084b1090e211c31c864522061f643ef85cd13120e642d6872f106221140f790510e360b2c4fd513b8ff617343785139864e1c32876cebf1d6e120c70a45a9955a2a7c8768a890db214844408a6b0a8e0e8436f85a914f6448625b85150d82112c24387170e5e1f62876c52111021b8c53d86c10b52145438b884b20b643b455a45a98c72190455385f50b5144460de8584a1e719341cc8fdc91032ad488890f31101442e397883ca1e74444885912120d218a4535853321e62a52440c881151144de07d91358282047a899c14f09d544468889121a24244ae556912b15122ad42908539152a02f4535508584621802828c6b720a21bd23e2c23b20a512ee84e9084884b1adc28884c1213a20f437a40bd9146229405e8a7a838b0f8c228881510321fbc3e287df09f610a40cd848c817b0e8432c83e308a21b642c486c11f821fcc3f887c3102e1f6c4198429084a20dc2db8487017a0f2410881c509761cdc3bb81fca2630a34147823f040d44be22884b91f8244b624387db0fe11e1639b8785052d44ae29d8ab4a25340d438f51278a3e1612892c2411f91442e54f90fd223a442c890d11d22422a2454f8ab3097a2ab453583b3074212c47cd51238a3a102a84ec7ef0e5e4272890d11d0ec6151a88fc11d0eae1cb288ed0ff15694076371808509b61c3480e8708a237146488cc3e90a05445e04e8fbaa22b027405f511385420a7c0455111a216443e55a910d8cca41a2885ca6b155a2a241d99066a2130d84883c6650e4d44160ac8e7ea2072acc5568aa70bfa17447d751018a3a3eaa87fc6e71fdd43f62968a6aa1f72acc5568aa70bfa) (ReplayFast.packedGroup 6 0x34942418c4291df162c2c68087010a180243fc3dd0cea03a4223485d82c2057401a47e98d9e4612087c04b021e360237fd02b099516fe18f87e90999169e30d8623051916863278fdc8b07050c90544a787a2139a087c4a7009e36b42df84991b66160c4778d71021e36a47df837d110a1b3c2d085a71b75043e4778d710b06013c6d685bf093236cc2518db908f6129c0268d9908d62174087887911e621fc2c982f51b2e16541698dbb1b3a1bfc92548f380a615542a98d951b6204fc073808b201e087c6ce82d31b2d043e2358009000a016c02f82c9249a043a477c583009e36b42df84991b66129c0268d9920620ba417386cd0d9e365c6ce88851b5223bc6dd822520e123be3778595127922161be839a8b07013c6d685bf093236cc2518db908f6129c0268d9907520f4c1e783cd1fea36ec6d88da91b2e154c2ca887f08d6119c6b88db7206205d43678583123d21fe004805b00be132c1c985c18f6a1f9a2dfc5bf010e048a2dfc5c11b66013c6d6804d1b32400c6dd85bf024204f40a08d711b3a1c3437788f308d6228c6d445bf894e013c6d68031005e03cc1d88d710b7e169c367839b1b5211ac47988ef0dde16546ce82e51b2d169e253804d1b32492c6ce86ef11e6221423582d31b52365c2d3839a8b7f013c6d6804d1b3216fc34a86cd1f7e1b2c9538da91b2e11ac2ca88ee8b83013c6d6804d1b32400c6dd84a702860f4409084e701e61b347df87010d9635c46d48d9d05ea365c169859510fd129e0268d99009e36b46038c051202050c24c83d1024200c492d85c10761128625084a70d6524060268d99009e36b46038c051202128425386b324b6073c4af8207010a047a4afc04f1b5a128c6028c07094e496c6d9804d1b3216f495690fb1b76257c37791351b394ac63b28741021524060268d99009e36b448085c1180a301c6a0d25b024924066d9804d1b32013c6d68d411b524ac47fa90031b2e16bc6dd859511de240425c893ca563400c95881410e194ac60909003005e1c34957c223040d4ab62de85c10e0940c609e9030a557071c0f852a9844208bc2e452a783ea0bd411585c4a2a30b0c8a852a58b6208ac7ee52a38c9a0e5c2d852a18ca209a2938c6b924e14a7e07380e906e5413e07080e9081d0d2e0b1851d069520fe358904e848b18d41228247107d4a761af9058a5373fb404585fb0e191a0615586788977144426084ba8cff1a0430d867ea16b192485a52998b1220da94bc717206a432a3f6c7ed2195159638b910b0de1109e21683e30cae18f4288871710a6212c42a87c320b61cc4213856509ed4a562da86f1073a12d425447298a7a1ca2414c8290cd51f5e32b85890baa1f5a949c1410245413e28583ef209d4a4622984a8a1731ce485c528f8bb21bc2946c5d90de516a67c885a91f594a2e0ac8e08a51314dc88d477f819a0a540558cff0efd201640286f088c71e243fd883305b2118c37a48298ff620a2943c6e90b854a162f0865b0ced4a0e32e9068a50314e4390527f845607e293ec2b30e7949ee0ac84f48d071a2434186870d6a1e343ed830b09120c4425a8708a4f308d419c52778d4a0bb293ac1ef0c9e098a939c5d90b32201437952718bb2165a402c805107949be160811305dd49b636183510e31166e1c4859aa4d716cc7d9526982c6499e229913ca30b193c8c24fd98e2a3f62932c51524c71b0438b5261a4c2145428889b280db17ec036808aa4c326d428989caa4bf0b4c0ec525d8242496e07f80fd0d6549663318288a4af11ac076810e882b186c314840e881b1054310840ca4ab042c929c31b24a31e6c3a9524f87720dec086924da4560e3a0ffc5b303fd492e0a08223065d49263b981fc8b7316e41d752478c4618d4208524585c6045a921c6470c051d863e08760a48311ac91fc37b071d48f63308728a477157c7d65239871e1d263db8748a46f0214274523580fe13a2919c0e3088d48c600881fca45f48ac086522d8a3a45124ddc61b0c5210424d8c9bb098212f44d849bb937612dc4e3522b8f6e1d52914c14d09d1489e3348fb4a44b02240408446a08f18f48235223877e1ce2910c11b239e392a90fc6210c6a098a90ec3f3080618da90dc2150076012c0969074a43304d407684830239485e12481f282030404359521581da0432909c1cb03e948462b984e2a41f1694303520d8216002c055520b89320482904c76d0e8602c23a3c7710e8d481e8dd810ca40b16941cd520381de0432900c4a3075947fe3a0810ca3fb002c05651fb8ee21d4a8fcc37d1a82178c1cd51f7a37602b28fac6e70e4547ce67f80aca3e3026406b80bea3df089c0fa5047a08e1c5a8f6c2ef05e608a40f94fb9808a3ee27aec51f1d6d2e265c48b4d0a222d0a5c4c5150a262e22753cf631eba155c75351eb8e7a20ea8f4cd0f0b2d374601c803d007637428f3c3c71a3147966818ca70b66349a8f1c4690219478632286c10e31477e885871aa3bb3f0c25651db8d4a1ac425651d98a3e102a6a0c3cd1a81475e0df81d8a3ab09740f951d38c8219144e147d1808a00fc20742b78a3a1f420e9c2b703a60b6a8e8c44b08e9473e09f81228eb3042c3a087589b1b066c6c65181856646028e6c7310ac5472e2c488808ffb12dc3fe84e0a393085c83a51c78d6e1c6a8e2d1a1139d470e1af91bea383))) (q (q (ReplayFast.packedGroup 6 0x400a9cbc131021949061de9240a4af04bc92b41ff842207fa92fc21524bd47e61ec91f8856f148415b509d8a2642729c4c22b272d4c8609e9320a41f08ac907533f84624cfa99ec2252679475e10591d6a4e318ec93852f18c3a4bc2922c147248916e61e985b8a533196494c52858c8e4a12900c3cf2401475611391d4a32b18f48ca48138702204a087c049021d22161e68884a5470f5c926523d8dca48f21c1c3cf070540a61e69028a037010c80d509585824e22825d04d212a412a3a6c1350e99425e05c858b07d22124209863702ba05841cb9096a34717c4879423d8d9e07bc81d92a3047a08e401a82c102260bca41bc3e90a3a141a304c6090c8a26d2304c63d169e2d4c32e8609159e08ec41ac35f1069182630487a30c822d2c31e8b4f055618e430791a3210e29d2304c63d169e19045a5863905562d4c32e86790bc22d3458785cd0c16182440b883721fe2ce28d1c3512346287a9d6c2ab20b94eae1ef84eaa7531a8c28450a5845a42929d3c22703e1181e1ee8675045e181a2e0c12f06f6120c1c985c109994d869b0839aa74b0f1c06a872ca7470f6c27353a18dde0c7a2e4c6e90b914e7e025812f0e7125560f8895503e54e760df81daa7371b2c2d5474980d2018c058874907210a161218285218d4e6606e9114a72f16940fa51e381de04d48f1539582761ce29c9d01b25561b3c879539182761bbc2684009807a1ecc39c8009071d4e3e67f936281f303e40da538d873217f29c5c02707354bfe0a680e71f71029611792fe8147029405186369aef065c6bb5389857e00d29c3c6490c6d42b609f90aca6834d041c753858dce432289dc71522754e0e0af815b20914e0626085150dea1a2c238482d89561b8c41684a8a6ff163c2c686ad0d4212a4147c3cf075d0a1e147862b050d4df62c48655103d4dee283850908a6151a8a4d14908214de68248fbf06fa1acc1618034a6ef036488a537588a614f4281509f8546427a9b9c6d909721f5a9b8c649045e19d47dc840aa6df18f4936536d874217444235215825248529b5c4a302414da683a87e7099d4d9e06990b8a6cb33fc9964b3b8b2a2cea080c10302014d8e04780c301594d8632685aaa6bf00f41e09074a6bb0f44045535b8dfa1c0407b5359809e42e29a3c031268d4d5e048932ea6ab0f440a684930ade138a9a9d22326a31d0c056534f8122033c85f932ea69b037405f534b8aea4d260a684ea84d70f7c9a1426184c2188c135534789320eb23b0c11d0ec20e929a2c03124094d0e0a6930ea3ff13348ff87e2a563157c95881b4a6831704265533f829e1c0c197533d8b7a081a99dc5bd07a60eba99cc3d907354cde0f885a103e94cd60a7870307be139a999c46b249d4cc61eb84e2a65f033c056532d812202b2995c23101154ca606c80bea64f01141eb808aa64b17bc3238678a6471d940da532181e6048298fc23106ed488e0279222a63b006c011808a85cb0064010808a85bb0b9416e86b2a41b33fc9065251a4a2044298dc831102a16da98cc6e30dc20ec298bc04f06f6440a173c11705be0b9c3595311892e4c4298ac039036a1d943b387410e720014086520587b24812955c21f25551cee01c873aa627023c0555311828646d2987c03f01be022a138c27104fa18da3a3c0ef08da493a057c0af0e8e475a986c0ef05a6042a985c085010e16f4302520f87b2483a984c143092e04823bbc7370f360c6a100c77704014c1e0428089073600c408b5305806600bc1cd8087022d4c0e077813508d21d36086874d0995127e24f80ff02413f960418fe483bb082c0df81dca603111c324841291470f3445152ff81d23faa97ec03d078641d297dcc110b66306297cc4831889406680c8206a5ef027482452f598b6157c62c52f18c5e4bc23f6c44d0fd94bce2af8cd0998f4b6c6438cc705aa3052978c26923de099a977cc0d026a31d25aac5d516a94bb606780b0a5b30b44099810a9493162c2c68a45948a29242ea8a46a19b4b648668c96a5d70b548eb52e9827204c460e52e7808600fc13452e5a0ea1bbc3cc8320a5c7032c970c091015547be2c5859123dd4b7e0a484eaa58703540638bfa949f4b0c52752dd85aa288296dd2db182e0b3c60752db85a20b4c64452d9842e084464252d5a5aa1cd296bc0cb01a62f62906c74124194b563a08110a5a70b8c95f52d19a32157c6934cbfa5a232fc1068caaa5a3086c1088c9ca4970f4492552cf9a2a31d463d855318e534569678d110aaa3452967c55f0aae3492966cc1d0abe306a965c14f07a213aa964cc1909063022963c0ef10ed4b1630c87a3067d2d7e5ac85cf16bd4b0e2e78a50a583030c83a52bf8b16164449e52bda57a2e742ec8ba4a57b17442ea8b9e98df165463752bb8d421ab42c6858f075e12ba95cc46d14414ade69f8d2b0dde335a95ad2b50abe157469152b59a26156c68852b38c2e13e2956ccfd08d634aa953cc6f08d631d2926c58b0b1e0e6a925c58d0b1e124c1d852359a5634742af8c80854f0a9c1188678a4170c046145185992e30841698cd4a0e30f6c91a8446a057162c2c6807500e61802801c03f2005332e64385951995400e31680450825310e103828885eb0bd4144495f8bf219da45dc6a10d320f7445d493d845207d248fc6c70b2a0b5a480cc6918c60b4c60648f39a0e) (ReplayFast.packedGroup 6 0x161c66d8b8706a608f44e554398d760ae45728af30a2618f4a1c8716a4f7113491e852124f5527e1ad82b9089a0564a4e84fb1fcf185c3098fe71fad33c615c84b908961b5c35d835b232233c4440549d86b60ae40ac8de4a8631aec2259430a93716342fe8d3ea843112ca10541f8e7a1f3c41d941e8f17075c8d8878b05b520861518820a15f1aec22584b90e7a42baa4cc7290c524dd2a4ac5e10cf13ef60ac85131f7a1e9484587f510ae5252a4bc2ab06e5525638f860d08b9524e1518286a92318ac133548f8a3a4462a46c4b91efd522e3258266a9130a6c13391f1235951be155864b214208dca375487a2ea276a84dc7ef0e5e426c22e5485890e1fc2a41c48710a10e660418398a9031484243547f8bb22e72556c3d511460e62243c6d50972112c3ed87fb090e2ab442c547d8a3a1f12a3dc35323c1337e9ea82d119bd44be1d0912ea06b40d4a095479822a0baaa3bcfe323514f360bf8185013605929e5c1f127964f32a1cc84b20b650e2a3ac16502f551ce8f8817aa32b465438b5471a3e20a2aa37d1f104cd51b69ba862920d151ae7b28f6d0dde3cd2a34c53d2505519e84190a2a007163c2c8907720062172a32c4530a7a142aa31c6350a115186021804105e5517e23187a08e531b9c394545d88c621427c7cdf91f5611ac7c7545b8bb249c423386f0a8b31c4c32f900889530f5c2545457971e14cc59554559b42065c75550618cbe4182a29cf651eb211ac6f653b18cbe4ec2a28c3d709d5513e05c8180a89b028c0b2544b8e221994830544987d214749ba544795b62afc9b98af0a88b1b9c29e8724a8873afc6d9818f1c955106289943fa1f25012834c53d20d150f67b58da1035238baa1dc23d170d50e65729405157d11661f4851d07df44f483b845908b60fbc31b47d180fa011401f807726021f42a1bc2bd28690a7614e82371f9550d61b19124a4fb1b5c93e50d58a1e4352a19c6610b8550c636a91eb10b150be290923c8b63011402185b0a1ab149486a542d88b644f29f8c44b27e150ae225918ea8530fa420854278dae297aa12c3e91eb9508e37884670b2d46be2c491aea84312e4a0fc859281f503c23844a180ae3f0c2508104a83b40d4887541b8c5a1acaa0cc6c108963782a0bc52f21c550562ca839082fb00fc020817ca827144c813445d8a261172952c6cb254950461e48738a81f17341c48fdca81b1b842e1540b826611d29bec69d0d4a1c2a19bd05b0c7a144c97383e3066e4df21f6c44b07d95026378846124e1501e02a80570b9550162899400a807118c428871aa80314cc86a52e7889a4b9a231c6d70566118a3e3c7c708654ffe88a828ca5231b9c9484477807200f423b53fd8baa1b4c379483f82b220fa9fdc6570cd937862c48de0858f00c401982c687df090c11f803487db1b7441941e387de0fb484a803503c60bb28d1c6cf23454fe63218596a48f02e49238fca907320e417553f780660e5c95248598d7621629fac61706794f5635d93d4a7e70e6c20648598daa21622ccc63f03ae176493985990d1a203227cc7a109f2184c4194de18db220ca0f4c51f017237840f445c58cc21b942e253f1897211d29f7c0f5022d37963f887f71066422c30a834088c71aec23141c58742071494c4de1837204549f14d9f9b3e37846f252e787c613e20f4c6510c5626ec95092e703d210e29f6d1f103014f1e9e38164a7d7010c01f8260a7d307ec2e2518f8daa463a9f3c03102c94f960808164a00f19248034f3b9b16382c0d48ea89b3f3794234846d1e7536466c88e1103523b026bbcd9f1aee38b26cfc193031e367a6f1c1e905d537866f084671bc54f8e28f93e18172061241fc44d0a660f8c27d440984821392122c245107e414a0f3c6cf03cd0fde1fb84090c6d49ce31d9272a7bf186c9eec62908154f6e1eb839aa7b31b842e241e78c9a3f740f385aaa7af01ac3e68432a7ab1b5425c86f4a7a7052408b4bb18bb22ec27a3c057075600d21dac4e7094e0ed279ed115050d2ec62ea8bb09bcb3d1c6f2846b1e79117622684f8870b0e1422e53d196662e642978b82a79f00b405f53cd8c0a16aa9e5d2a501120f640f885aaa7931034208804520994f1e016845ca6e71aec9b9531b848a20fc1a64fd58dba16241d0931b0d260c1c3ef848c83cf079c7ea52a58b624a940f845b7902e16da412c81f10494f16155864b0cf949de34a9276a7870d6c53f53c19936202c2cc824f0cd94efe9498123027a0bba886c53b22194ef632086bf0b314eee28d93b9a7722174282850708b60fbc01a53b988b20fb428147c587d202e432884128b370af43e2443f887a02e4923840d0b3640ea21cc43f08714ede9db86b10a054ede28385030d36116417681e310b94ed638c9083210d4ece36f8722a76308dc3258636a5131b1c2ec93ae888b114c94444438886111293cc2b5069e49e25aac5d916a94ebe18986d70de54c6e2c4931aa62b04c498a45bf827616fa036c5f900d94d061e19340a3ff04d48ff531787724c5a057c20b015d0b9e0a382e6a4ab04cc92a47d78db21f5a0e2c533038944be36a912ea3231b748c845c1877a17029d0c13b2741109e2968426a3831b748e0501d810e407241cc21f10714e4e0219392a7230f2c9c850ad80a642b2986c13326194bae10592ea854f192c15350038c3a)) (q (ReplayFast.packedGroup 6 0x2e47e587c5105608e49c447278f120b5a1ccc6490fa10cde57b89db057249c2153c3990e7e27dc19b8a8f0a26113448982a70d761bac4ea84b1150612e436a8a2d10a21f4c3fd912119be1c9a516d1a10e2e260c31e93ad0179275628986e714ce432454f89a78c7a50fa489c39915451c9e35d93f08b33186c48943998b320a9c1cc8726926718f438b49139376104c1ea84468b6301c408b4399854e16c47e3815f1226166489f86a521920b1411d91510dd6199414d8289051a47c41cc8ff504c10e66332829b051a4fac2a09489222a3d1c327839892270a9c83c85b1866e24cc39f82a722a21664375943520be0d2434e86a5058a14840a9815f0b621aec48989a7232a214442587fb20b6504c51a9289170d269e36b86bb0a26498451a8b870626075c9394933854e166494e93852386058c2a0492f845a4082489cb8b0a2640d48ca47ef864a0c8c156808b088219f23eec58722ce443a2ccc2a7233a290c18982a71f821a9434e834902b6057c8a8919d14861aec37591750fde16c44ed8bad17460d542cc45b1a2ea19349fb87dd0b62198ca0380348fdf0a9c7e086af22a20904151865f2176090438a86491262412c83047dd8c9a16c49e593f700e600d239fd19d054d1a3638a8fc10d5e418219bc2a702c60d1c3589142860b12e435d941e86070a6c4ea42f788a6465a153c6bb054e0bdc18283030d1a2a3c289873f153e18f438b884b20b649ec54e833714cd1cfe547905921224e142908a9d1506299c349c3e3225d1a36153835b05ed0cd6428884b1066416c8bf43058d761bac182833506b62a0c22584b90daa1a3454f863d0d2651ec38b89830a1a28f44d3468da0b242442908a9d14ce19641d0936d108e2a6c2e685b78c8e2f9219acaa30dd60c1425886bb0dae0ae45bb844b09720cd45d68d290c7a20cca1888510b9a1764a3d926d1746276c3f48a42866b0a8c19a947b290d0cd633384b9089624cc49782b90dae1aec42988510ef61f6c3fd883327aa21642c386150c1632e417e8317062a0c4c2e68ba30916290c3f48647077e1b3c4ed87850b560d4c06681d104b10c16a22830386b62a8a17bc2a714b62bdc17b8ae5089a0c0c82c8913270a14841828adb231e1f643f7873e86070a9c57b82f715ca296c36b943917390bde3888a5b0dae1aec375944509622b6c22584b906062bcca23858d247a1b94290811b23221f643e5883b27aa216418982f70bb228244188aef18761b3c6a043038896296c36b86bb20b242442908af1157e19641d08fd523220c0c2db87dc854f0a9c34682a7066a511457b49cb8cbe2f9414382252261270688e883c924747c49cc8410854f0a9c19a48978c8e5252153c8970dd60a9c2588f7f09722dda153c89712460a9c4e589c10a1a1f148a283d5253e111a4e0c51d1f090a9e4e0865b0dd2501c4e5864b0556525c9e2836f27d60a9c33c49cba4e2276a4e0d27119ee1c4c4ed82ab1459225e49188970dd651142588f7f24e2272c25c946f1381225e3759445112d28b632f93b1046e487c7fa828893af08cc32f9006939749c451f89cb13ae1474375923d0a7a28f24ebd271147e272ca24851d0dd612c435d8f531ef60d4425c8b7316e228b42ea8655208e3e0c14985fd13ab08dc93a49cb8d76275c31e871710a22ab44ea923d0a4214f44e54aada83251144e04a3f8dd61434a4c89a7247a14844e58a3d8dca1984a03871307d219443e291450fa2425c55649cb8dd612c467889c0934f14348ba89d513ae269c1f4937326ea2702491c2b912465114551492385721bac44bc4b1291a2a0a349c85310a2205c3fd8693153a48f433086e50a7a520454146938d76175432a88590b6a1bc4541839d096a14f49484335866a225c3498ae515ee244e22686d70d76424457891af0fe22e749c28adb0e7f505c55f469399ea225c36b83350d7649c4349873f089a144c7f483511262290c5d289da8e7f1a4c5cf88968d270cd49388cf5112e1b5c35d873f089a144c34988330fea21447db852120b2248c51e473f912e245448989cb0e7e192c15594970cba0dbc33c867d054f06dc0dd82a71fd5225e19a8a5b151e11342898899112e1aec93889831eae0d444fb823d1536443c42891af153a42445514335866a50e419a82b90d1a4e1451f468d8dd612c4a468ada866b336c52d82b513ee144c44c88970d1a1aec7c28f5706a60cd44c18e77213608f40b5883d1536525c1b88a9f06224a32959d2b30681336e57282b9151d2e96419893510a2443c11e8ba2973f28fc572927122ea272a51fc2b915ed28f622686bb1fd20d4451f863d0e2e214442591af20b649ec51e4b9d889a1aec57985130c7a1c5c428884b106646bc82d861315e250bc2794923889a1aec9388b9f0c7a1c5c428884b106646bc82d858724f62e744ea8923124a08f25cfc44d0d76275c5cf8851109646bc82d927b17492e7e4938929221e08f45cf473fa8721b5c5728b8b0c7a1cfc51a831306a249b466d945c8e7f49c44e58b8b0c7a244c48a86bb0e7e1c5c429885119361feca5088332876502635d85d928111cfe93889cb1226245435d94a1047a1cfc5c3845f294711944025271846a0d4ca3d9083067120162ec880524e11cfe31e8913122a1aec39f88331062326c428883d28f6272c11e8b870bb2508aa50c913122a) (ReplayFast.packedGroup 6 0x147c0bf49c598fe4d9c68d490d8d760ae436b8399060a12d425c84c1054e487c3ee88331062214441e871b23421c5c1a8863d037a241c32e90b50b9a1bcc18883770cea449a483cb791212241c4e2823d145d184e3238c7688cb17542e88a4688c71b94a42430587320c1422592870892118c15c948f0a3a0d6c93889c9228a10f42a3430588c619241cc86bb0dae1bac15c8ce3121a2dec2a584b114ce0c1428e8d20860b1aec8ef83050c16184c932885110961f4c3fd905b173e420494643058d761b5c15c83050d9e119451d4a6788c6338c4868b7b14ce14748884a678d761b5c15c87dd14ce2e42888c6eb0732152c25886bb0dae0ae4690cd2110621f64857c52b23212dee1cc86d70dd60ae4153843d0a3e06f47d58fa51a663b0c88d84e701a650c48578131029e050c0da83c900723d347278767062a012c39c490d8732118c67182b90d761b5c48689110fba477c5bd8a33047a275c4e44ce3896a13041538c3f887a147c8884463873230fc9438463066e130437584b1220131de36784c10d7620c48f54c3f8dd60e6423184b1066e1aec36b82b9187e20cc42887dd19c530fe2608d288917013c025848a88c706f493d851b07321aec36b82b90fa230fc2258b83121a244431e8a3d151e118c5bd89c9047a28ca61fc6bb0dae0ae43ee8ce310a2212c4198fe30c2a31dc61f82b906b6061c1a0528d8d9e28ea671c7170e36468431e835119c54a1e226844b16dd487e28f8d32a217442c887445fa0d218a428d93748733117ca2483988e7f0aac7e5862b0e7d2e1e1a88b868733117c1cc8445239b145419b43998732473419b84c122ea487a8e6d28708bd0e668e6845f0dd60e642228337098233c428e91a309d63eaa678c1b719e10e6622f8399250f114c29b81bd0a36160476185031f6221a40cb8db6a43f1aec15c91df12ee420e1ad927093af19145474399866e13048e6845f08a614741f483991f9a523c0a9816102ba148490f89d7046a0d4ca3d90831f89275e38982b913c621bc1ad910f2092212c7f189d70681487e28e8249228a10ac2b087ff0e5e443c90f527388ce37c2885c5d12215452e041914aa39b0d6c22f9273066e4a1c36b82b90a2a114ca4785210a3a44f41f484c11f56125c7278a3d251a19344918db70c7a499442a818f23994a36938921ea50f0ae41ad9285a4e249d68ba89e8a4e7111422f48298caa175441451b38cae10b433548058caa19aa22fc45f0dce201458fc3612191201622f86e7100a145493982a6939f1aeca5191b2900b117c40286bb0dae0ae493a83370982477c4e7863d147a1c5c42887fb20de173431e871710aa1cc437391a50a4215842168b1f142a1fa454789a4939f20144e7510ba21641ba4e7c2b906b6273a93ad10d08bd49ce29d91a489f3144c27c4829905241ba8efc6d706260d448ef86f488bf117c402829d85720d6c938829d13a1487e8ba89e294cf1b5c35d844d243d2016289844d0d76119636b84f888bf299c5cc863d123a246422f8587172249cc4258fe324e9117e5338b990c7a247448c86bb0dae0ae493d8adb08be11944028b9124e6214442587fb1fc61bd41898a3b22ee4a0a939c91d123249b4a3d927295b718f448e89190d7620c439e883d100e212c56d926d28f649cc5c85283847a274293dca67173218f435d871710963f8c36b82b9147a2e4448e891924eb45dc231927393a208f451d4a678d761b5c2268a67066e487e28784f986b613e2671cce31769299e28f851314cd2cb67f1833e94cf1aec53382b9089a1b5c5964a678a26299c22686bb0dae0ae41a8835319c618f438b8851109620cc82d861302b21172671c95b12ae294c11e89e8965b338c39e884b0e35299e28982b90dae1aec90f8a671659487e22687dca3d71cf441e87cf281e41ba8d9c58723d61ae28d7c53b2505299e2268a66a32f2cfc25e8b36a32b192c32f8680a31f094c3bf50098e2616343319008a2ff10f49425167a2ea26e2897c6bd275d1ae635c928ea23b139c88dc649087a0f7c1eb93dd216933c61928cf0a10f08dc1315079887a3f1a830c6210c5219e265cc08100fe0cba12fc5192236097c2bf869b0d6232e2825c1bd06e13fae0de837284bf15fc9d1858084b7096c12f86369bc7059c6f1808a9fab0b8c0c24fd38cda19ac9d286f09f8f19244104fb786ee09cc1b84f8381ea4f4a7bdc43d0cfd350632d85c6939f49c48ba89ce99ef147c67ac43d0b0133c6151837699bf23ec47e8b69047a26fa66dc0b307d610421cbc64d209a0e5c01a4cb9864a05241774397872e102a5cfc6bb28410a9e1538361173d2e96229948e973f0cdc5514b9d862646ca5c3c31308c6183c305945f210d2dc608382ea85ef163417b4aef8cc64a1a56dc6bb28b50cde19b835d054d2afe1f4851d26f516c601185b0955b197451644f985720564a4e84f925652a7e1558fcb0c5628b254ec0fd02491cfe32482ab145a1cfa541ca8306712a3e1a991771507420c38f48978cb6225a533d49d107d28fe298949e945b192c1558679278a0f7405c84410fde20ac7e98376866f28b48ba82a706b20cda231c6bb06260d4493693b510a218542314a3d8c7a1aec38b87dd10a6214464d87fb281128b61b082a693ab198437293e89227392c3e8c12520ae50b23e2c5d927811cfe33c82ab0a3a)))) (q (q (q (ReplayFast.packedGroup 6 0x435459a4ab78d36450c52386cd15a2190435a8b0906a608d49da8ab683d31b3452381e9175d337e2998cde862f14643668445062d07a683c81e899ef054c1f0845c99e314442898b5099bf438c2899128887f147c21f4c7f887a449a51fc6dd147d2ede2258bb68eb303b40948758976f12dc23849c7a2ea271a1f6c44b096e0fb25c3c44d0a264a5a0f4ca4703d1213611a83532769182e2169265109a3f7a1f6c2b902361b748ae41c58db207120f4c6cd03d2467458441e98d9a0fb41a989eb06622b445de863b12c225745b386990d2e0b745cd81590c1607a45d742e9a06a499216ec0b90d361a6434b869528fa44f491682e907aa0b741928b8687db1b3455b83ed22ea27aa1f6c2b906b61b345b38ad10b0e1ad434d823513ae45dc7de85150f422e6ca478baf0a6e0fb45c24ba58a265072568c6cf15a21b345238bb696bf1a6c89e42e98a3a02e4916947d07aa2d7c0c282e9022a2e1e152826096bf06dc0dd8de295a31b3c5688a4716b52d7631e926496af519ca3d46718ce218da5aac51321352c0e290948e960300e401e84788c174994293903483d307a43054aff8ac6158409b8af981a61dda578c51f017219441cc4ae78cba4a02568cad10d9e2b9c8bc8a3c95cf1a5456ec6650e452b46367919d06c228f2561c5191f99297632f82a30cf5291e34a8fee947b2aac12f8afc93371b5c54c48c196ae2d8c2e88b5c8e7f2d545af43058a720c1231cc63915e228f4460863915e22c0c561842d15fe197439f8add20d2291c573473f8e7e23042158ad10c722bc428a86c1188e1ffc9e2872f2342266a39fc8c115a218e4578873f0abe1f6457c83e90a3a2c0c9ba8add14ba112c5c386dd09112be65818ae71586291e568844d118210ac31c8af10a2a1b04213929715fe191432e93c513352306568863915e2145439f87ff0ac213045808a471096416c4608ae721aa2b0a460cad10c722bc439f87ff1fbe2b741f4851d26ea2c0a39fc63915e22b4428a86c1117e2304397909d0e2e4684573863d13361cfc57f4a3d8a42149c2958ae7174a2b7231ccb03147a2b7431c8535158518e651e8add0c722b9c2ba853908b604948358a5c8c732b4451e8add08961b04289909d107a2b0c94b86390c7a190457f8af9087a197433b85cd0bde21645804a3d95a21b042228a3d15ce113458191af15862bfc299863d252d31de1e883b0988f14ac8de4b9f8dc61c2a5c8c2ab2915028e05193e4970f046c52e4b7b813a05925bcc41b1c8d2dae755818916d347c46d04adb87ba4caa547cdb9031e3942533c42d0c7a15844268716948f14543609265221e468431e8af913362bfc1558fcb0c564c9251ec513088a2b9a4e0c6bb0c7a144c4e08858945f3ca46ee846b1e3528b675a8ebf08d6372a515c2c5069928564e4844513a11c9e839835503ae1c9c42849cf88a214bc86546f7a77a343c88743378c920cda23ec47d0ded2716076873a937f162ca4d49bb878a5052486c713200d241e10e93a085ef1c4c17b49038c8646c247ec6bd224123ee02b9378853b0c8c14e48818536421a406c6432362075c40648338c9219e23e7c1310e751a3e94086a30a0513e622684f88c1706f428f80b90ca24f8c0c080f5289915ee3729432873310f4208840d13760f9c99c90b4866f10f433e4317837a10f4678911d0b090c1621e851f19ee15ec0dc911c853b08ac175425f862e0e6422586bb0dae0ae430583370c260c14289839904be0a7429a8a1487330cdc12f83050732144c5c38a2b0c2714e48844337866e112c35d86d70572184c305c31327aa20f439788310c1649b2309c33704be286429a829c866f097c1cc8b871465097e12f8317866e1454182425f84be44242908317053b12e422583990d761b5c15c829c862f0ae41cc830504be0cc4375850d037a442486e85390a261c4447e835b24e226fc66f8a9f047a07a405c865127c62dac0c081130bb20594a4d80a284bf0c1412f91cc853b046c18b425f87320a7412f82b906b649c48ba89c8853b0c1428983990dae0ae49438b6f0972184c14e8b988c27144c48c891d15b6273c6758b9106a64a0a18bd1c10fb220c46949157188d097e08d86eb037a112c1cc86bb0dae0ae412f87d10a42311c44091c0860b0c5c225868f089a0e643098a2b08921f3c18246138c260c5c224830507321f3e3758575066e12c426091008c270c5c225844d060a0e6437588fb11fa1f3c19b84b10982184c7b2865d06a628b44df47cf8a3e06f418b844b089a0c141cc82b91ed20d4c4df87cf16d60d84a4b47cf91fa23ec36b8a3d047a2da2347c3170d1e1aec18983512805184e18b844b089a0e6435d86d705722dac31e8a3d0e2e2da442887fb20de17343f48a8f137d15d629c948e88ef19749e2431787321aec36b86eb121a184c305871710a21f4c3ed87fb08ee11c437a86f1078a0c5c18a87cf091634a469984b10aea15cc2a589c48f9f1aec36b860b0e2e21443fd86f5062a0c5c37883c50b120c141cc86eb1a5234cc25885670aea15cc2a590fb18fe346c48193668c271aec48691df0dae0ae41828399106620c439e87a110a21f6441e87cf0e2e1bd437884750c1e17345178337215e1aec41988510e2e18f431c91a10fba241c32e86790556474c309896a945f041c18882b9037a0dc41ac834102a6) (ReplayFast.packedGroup 6 0x1be48038aff0a5a2cca0e0c1e903861b5c2388ad10c820c5c4298c9b03d221443fd8859277a202c42585870cda19ac149842b057646cc15381c10a1a144c1f0881f0496491c50a43e185762b44320885310160c5c335842b0d6a326c2cb83890382143420691f103d221443fd84670df2144c8d982a70cda03549de821303861b5c42c82c907c2105c2058651142a1f1455b81bd1b1507060f4885310160c5c5688641057646cc153866d0cd6035464d93bd0426070c36b868b0d6a165c1c6803b10a21fec42c884b20b61f4c2c382c908c20f9439b87710382207c1f18a99088a2a320e0c213049607040ec43e5921e1114a00891a857707a40e186d70d160c5c42887fb10b21f4c429880b19362b4416486b507ca118446f86410cda19ac06a93bd0426165c1c6803b0e721f2421984c105761be2230c4c728161be21f2c1e90a2614541538b1b088a2c9215dc6410cda19ac06a93bd04261b3c2cb41c395a2190418b86b510a6326c2cb838b071a4ef401d81e910a21fec405884b0b0e0b24a1186f10de641bc2638461200e1f740e186950c22411c33580d50576186437884c71bc6216434b83e5088a243a15dc6410cd6401c00282bb0d9f4d7c3cc906a8d2f1bc4263905b07ca501448d43e58cd6035401d8fd30e6e1cac3b883e503b2092c40f46198866237c85446118d2a1864308469583d221443fd86b5062e1bc46f188591096416c0dc841e8c3307a412f8657233a2b22308c1b9062e1ad40f488510ff61bc46f188591096416c20f84718cae29ba20fcb83088a11c45cc424d8da6145488541b983d206e4126838912922b4418b86b51605093618b81e915a21ad412682a70c8247a4932424d837210f422284ed062e07a456886b50d3619042cb87f91936214442190e910b2450c9168ae306a628520dcc24d0c6a18ac324831703d22b4435a841f123a190430885970ff2326c428884324ca443c42c82a70a1a2dbc21e90b508220cdc05b937109ae06e463f4611849a18d4324831703d22b4435a8389160610f48ec443f8c822e1a20fc24d0c6a192418b81e915a21ad43208b0320f210f44298c9b1f7a165a126c649062e07a456886b50d3a1a6c34c86970d2a25341268b250a2641e442988511096205c3fd905b10b22c6c20f845d28260f8430885210c6e196c49186d32529107e0a9815920a62b22126cad10c821ad40f48317129a2c0c2c386cf0d3a093482994410a3e10f43248aed15e20e644e891f128f608d41a98da110a63d8420b841f0c3109360a98ad10c821ad40f48317129a2c0c21e86490b0e147c4cd8843107a326c3978b55277a165c21f910f21d20e2423689d10816103412683e123e205b430c8df5083e35c24cdc6b515a207a418b894d1606147c21e86490d9e2d7c403905b280a0e640b48585096a266c3784b5f8a3e190421e93bd0b2e07441c4840d02da05a417583110df212d463f494d8d320c5c0f48ad10d6a243432d894d1607378c153864124ca1454429885119361f4c3fd93bd20de1be40e8868b06222dc423a494d862e07a456886b5088a25241c486410b2e326c421885916fe1b4c67186f09293192421e883892472cbca008b9490730fa428c840a8d0341e4576444f8c961a021d5c63508150c5e18b8ad103d217641d5844f16ca2e645d68d211096416c86a8b32889f07a449183ab062e113c5a4825f233a2bb2227cad1089e2d4c288910f10963f8c41c9175137920e68ce917715ad113e0f486d715a219042e885cd0d6a1a7434c8695054e378c226851304be4994428884b0fa61fec82d84750dea43540838311165e2b2432d90b1089e20e2491c3ab062e2a64568864103d229fc15392651096416c86a8a6e875717341d58d3303d22b442ec8b65233a1b32238d4051665113e2cd8cf720210eae18b8ad103d217445ca8b610a265074a008b2e862f07a456885d10bb20eac5dd83170d36523c568864103d217441d58b611752499442a873110a21fec3e985151bc6248c2ec8bbb0c9225244a683e90bba176c16486b50a42158421580d316be13f42058389270211c423c8137089e42f2491cad103d217441d58b6107d2190434d89231f9a142c561850d0a42426c5d4492383d22b442e883ab16c2190434d89231752378c28a926510aa1cc45818562924707a456885d90ba20eac5dd864907d21a6c222843d0a32248c4178411165e450ca1281690c7227941a98d8b1d4a106c75143ab83d22b442ec86950b9a0eac2e1865b16ca1a6c80f43ab83d22b442ec869b0756407c5b2509b9bc644ac932501fa2861b36583825f15690eae367888507d2192489186950b9a42c41f486970c92407c0e680570d3610ac21e909b075642bc47a86cca15f2b4432081e90d360a9c6f1851524ca21543988b030ac1426e34d851d087a0fa42a38502a10f14b4592508187d220f441d872f0f96443c28685030a4250ac08d834b94be22bc456834aa0f3144c887506ba00e0c6a81ac259019a095a803c5dd042a4ef27dec38923b1378e26082a69a67196c85a4ab7826e06d43cb831a8d9b217489e41e98d9a291c0f48b671a662cd455b89eb1096416c86a8b9b12c2257416e4d33948e1b340f48b6715a234863209264956f07a43668a4716ce2b443208ab724c9346e25b91d0956f212c82d8a470d9a2d9c0f48ab71736)) (q (ReplayFast.packedGroup 6 0x32824a4c4fd0a8924b67e8926d133d24ae9c19052925331bc631492785a64952491c6af0d320bba34bc62d0c3a1a5a42cc5910b1e216248dc2d31921243e15a835105ad225e609846b1965217664c8cc304a22f8a300c58b0b1a020c040860090b3217483b48498cd2330a41fc22703e520d60eb89e8901f18b430e83d508211fe600593968fef1c241ef90e48fdf03ec97b47dda2961f261ed84468f2f1e5c1f747c587ba1a2a3d2c6230c5619e2392c1b928c23f6229dc53b0e491e5e1538b528f1f0f6c8534781854e0fba3b8cec31f4a155c7d8476d9d863eac2af8fa48e670a9c474472b8aba156c7d1471b9bc61bd238cc5f90bf6022a37ccdb108463e52379cfa71f3e106c6dc46cf88a6446235ac6e309d51856038807509c517fe36f8b1e8b0701c403a84e688bf1984372940686c70f449a385828683014c02b84b2861f0c3c1a0852112b6255c1b14341960e0c3e1878615061e2b1429a845f15bd0c3e1af85ff0682058c18746918aa63ab21a0c521068214b429a906516e50d061a0852b162d0d063488521124e24a41a046918a4241922ffc5ff288a2b7a30acac50a5a2bca2ffc5351589166e23f84831ca1140e0799186847b015c9ae41ad835a2c1411e8b9712a6254428182b71149140e0d68b05047a2e5c4a9895106c7058c122434182c64c6a0d6c1ad17790c3ea3286290e5106b611e8b970cca41a45c08ab305720d6c59881ad03f60c3c3c7881709ea166a0d6cb31047a2e5c0d680bb0682054c28e823d172e0d84332872305221a8ca31434186c608f45cb866520d22e042958ab3231a0ae41ad836121220a445dc82330742140c1a041ad835a18541b1823d172e19948348b810a562acc5b1916907d9166e1658bb8835b08f45cb866520d22e04559811b05720d6c1b1852b035a054c11e8b97227a142e3518fee8a071e843ed836316c646dc81b4347828246d211ec363047a1494598423d8a1608f45288bbd0d860d8c288907310a23fbc37386e515662e045dc82b308a2378211ec363047a279c3228503160a0af45de835f068e054c1748b628a0708f44f3850306b62aca281c353046a0d8c28886cf1096416c7f183390d22432c598423d847a054c2cd815916090cee9fa833a847b17fc1b1851112a6254411e8bb30d7e45541b1851121f10d8e5988bbd06c643fc5c0436387de140c5cb853307c60d8c5828bbd15660ae41ad815908a213ec3f887f70f1a422c35a8fd703f608d41b0848b13cd0d8e5de83ef06be44248488ab30a4214ec8cf8b8102360d8c2818b9708a2470c848815317722cc41f183a1211e13ea2ffc95312a219042ff45038a36140c5de45ff847a2eca281c503166218a429c928128da43ec3518b81177217fc2828ab30742415c29a811b1c81140e29c85030d461994940442987c610a2367d1690e351ad61ad91648b2f0f8c4e790f70851142e8ba89e68a0f0f3c1d8437586c20dd227ac6d909e9116e389941b0a150fbe35a8b8d0a3a2ebc1f7859715ea45d44ec83530d6a2e340ae8665154241a45ba81250893046c71743ef8d6a2e341f486b5171a0fbc3ef892d1256141c28485210892114c5ba845b13b22a8408d86dd091a2ebc59483a10ca22e9c330884888b7092422d86b524ce2e3222dc6cf13b2116c37944898c8a213222dc6b5171a116c2248b750c8a165c57a83531542049408d86dd18661222379c6b5227a2e32367c6c116a113de29984f68d6b2ca42cb8af507de1fd441f8b508d2f02cc20946958e660cfa345c58d0b16180a05ac0b504c1192e3cb81b487df165c57a83ef06a6192a1f7c68b13b20fbc5d588550b2e2bd4874936f17420c0c520468b90aa47845a846818c7a1c621f7c64b0f4a0fbc5c6859715ea08d41a981590b2e2bd47e28aa08c9745d44ec43ef8546197c42a880f0b2e2bd4496892b0e26192c4ec864907d220845f2843b088217343408ba10c86240c52087ef06ee0d4c35f871f27f214341c483ef02d24c02340c64917ca173459482a30cbe206444b8ba725322dd48348bae8c97197c9e2919507ba08dc32582a328b240242c5860304560894a3882648c330fa4285448b846e122a2cbc5970691184611581f28b2f165c0b18b8c8bb738bc0c78da08b2f45d44ec8baf0c8a2d44360943714820d5466f8b2889eb196482044c78cba20d2245c6652111026e04d803489130ae439e906288e306e4021804105e1118685b90b2883f155c7ba441793020d4c52c42958a520a521f2cd8f034e383a17cc5230a52299214ac44b0daa12e43208d210a2a1f74429885110aa326c3e987db0ff61cc41f28b010916122442c93d50bba0be457f41d99b3a389c0c78e9e800f084c14a87810eda1ce400381d887cb0e342ed859687c305648d4869109e90d2e9da8a74862f11440ac84fa8373291c0dc42dd82c6470a0dcd175037226f435a8ad1037219048ce8ad706a608d49da8a7e85772b5c1a989bc84971b5480a41e984be070e1a9898c838306c40d9877683730c5c0f48ad10d3619040dc9265054e070412f81c3088a092c8a18ae28497420442c41c3a33a1a020e0cad1037241e454c8ad1037243a41a58353115a22bc16e898c83732b4432081b9062e07a416486b510a62144425885519361fec82d8731277a165c42c803b071a070c36b81c112b2107c5d68de30a2a) (ReplayFast.packedGroup 6 0x32c01b8d8f16a23a8c9ac8ccc901f2cc421a80cb006e1a8434c870b1b1e33f4645858b101e2df460e88851a06488c3a18b7e96fb1bbc48dc51f07dd203e598843501521a8434c870b1b1e33f464583f916a23a8c48d86ef101e0fba48dc91b1a052cc621a8d8f19fa322c1fc8b510b164b4462d92cd1662334448d88851a05246e10e8435019600dc67e804f24461d0c01b87350e82162c2c8924d011202b4427800b0492042c0f9891a966310d467e8c8b07f24b4462d92cd1a2a152c06580370d421a643858d8f16a20114356858d0abe333c377821d1a2613f47e98d01009e488c03587430fd63f6425b8ce9249a2fec03a80890fde2e842578b3116f93f66266847b0a813f4e7518cfc9a2710d467e8c8b07f2032c2c692f51a26024401b935298b710d406580371b1e33f464583f90b1622140b792f5012202b43a18c5b2446340c2af8d0098b73f4c10e92f296ff02b49b1809117fa2dfc62d4fd797924b4c5e74fd3843a085c66792d3191d3f162c5858d0bb2175449c477580a61dd267bc3c7086642ac2654c8b99fa162c2c7933919fa322c67b4fbd81a2032c5e64f5d827204ac61e4eb7830e2f12756c4830dfd33de21a81af0b0a10d495a86250c3a33da651c04f009a328a644cc891a0933de43083ef0cee33dc69f4d8f8272341e09b8cd099932d342e88b4a986f0fbc1538a1e974316342c88206963b349c97c8d0a949f327c5d08cc8949b026404e8182949316345248a4f1756176452641ff98da318c13a8c65037e03ac6068c29060e4924635874b03fd23ce066884e886b10d44798c80958308c481048f399fa4a8c67e8bd1163a301447981bd1581293e2c68a4f14912b0606c91150d422b047f7854491e706f430e86250cee218469f88f31b1d2c766458cfc961b01441564ac18a3a41da21ac43519fa49341ea858d2052343420d8d1c935708348c749a58602495221accfd0b1a2c3421a902918e110d667e8c8b19fa2f4458e8eb70c5a1ab431786af0b1616347518d0b183226940bb81690172142462b8cdd20a62b0421a863906a626aa560c9a906a62b0221ac0390792032402485cf0ba610d40948135186e340c0d18d070ade3ab24d2cea31a163adc1e480c913493ade2c68d13a0523402586ccfd161a344a58ec17302ea2c72689cc8b1a3933a62348d13080e4d8c5ec49c582522712672c1a106d22f4a33ac58b0b1a19d2649c3bd2729322e1ea924c8ceb19d48724b0d961a32025e8c58b0b1e4ce2586cb0d17a233f2644cd2309063102627c3530e3d2f4621583bb0192324c4d2c6af163a05ac31790530a3a05d4951858b0b22163c92693390112313c0f98bd118162f0460b8c0f04aa26940ac898e989f18bc357869925e23f2c1b582ee97a300e4024858b0b2207cc6278c5317a233846748c89012e02b409a8217217d313e34c86af05e618bc8298967198e0b5462781a106ce322a649c62d0c5e1abc2c585910d3205a40bb817320a6339460f8eb723da162c2c881f71f7a324a586c62d08560eec064804919fa18742868b0d19022c740b481731816336c75b8f5d24993ef616a896794020d4c4b34f5d808a162c2c8858f00ea02241ec83d7006a07cc62f8c5b01d6313c09a8469042e1cea58ec62d0c3a1042586c50d0c5a1ab40a98509163a144428a8b0c9d5b125c2a04b1d8a1a1ab431681530a1210ac31786af19da414c58e8abd0a262ae258ec15906a62c747ae89a49d47163481448499a7e212468e48f39a3a34ec2a98d2a88ff23cc751847f090230da751cd03090a30f2720c13f2369026e02980fb0135378635086ad00a6015c2574d8b8c5a18746c54d8f99ee0fba6c5c173082534ce02891a699f70f6c96f4cf78b16163495e477581e641220fec12d060207f418f87750f312dfe0288b7e8a0f16342c7850699c7132c6f184ce813716442c7803f013532ce04880cd015532860b5841283ff0b54085401583fe16cc00a83a498df15b42714c3384621c0c3e24c27809a084439a4bd5801a02aa5dec6af0d320bbc8f74bb984aa475a0fec20f060207f25d9c0c501a22fca5b9cb730c3a2f944108baf844a1f125b9c6a10d322c945b98706975717442e781ac97032e040c3818917d12ea6312862f174f014402a8290904f09443bf466d8cda209c3404ba1860e30c25cbc6a10d321c1c38481490e312e56312861d0cfa039c03647f78d42162c2c686990fee1c1a5c6c58d0b2208841034b6396c631a25c0cc2903362fb25bfc0410b22163c04e80f500692dd6048877e950708d45414b738b1a16445b8c225040d2dbe6168c450b6630da5b1d20b18c92d7e97d8c2096632cc46804b29965231c25a8cb5107960f246884b51a3ce349a598cd190b663292594cc650b6631f257fcaff1a7d2c962c68591255d2c162419368960733ec2ca8c8c96032f545ed846b17812bfe65685b31a192bd69538c0c95e734fc67e859519312bc64948c7c912f225c65d4ad198464b1c6304ab3a58e314241acbb5106a294a495c62f0d5e24aa0f4c9eb133e07a44de4aa187be294252cc2310f892946117868a907f162c2c8883e948f430c1aa835314212906312861d0cf9203e926851f101d28569568c2293cf309c5f5818f189927661ef868a89ef0f8c27b499b8d421a6438449538cea0dda4a8cc9f0b6633324a6cc850b2a))) (q (q (ReplayFast.packedGroup 6 0x21cc33a84591a4e30746488ce11a46165416a92b890e7066c62c44598b2200442c591d500ce1a9c283867508b2307c60792c91842119c59d445980ce0e242c5846b08b2342c66e8c8d16064b7222cc0ed08b121663f787bf970231323b0c5910b16475403383890d321fbc357816918ea30346318bed18d60bcc235857785aa03245108c730cea2bc20ffc5910022162c8ea87ef00c2018c35686af08e204140b4827903fd08063f7820118ce31d460680d501da31cc5ed845918e10806008862d0d5a1abc0bb81690a12041423882010aee2ff424187608aef11ec06480c7196e32ec28384831969080603285770ec203240638cb70d4e08023b0cbf317f2269496145778d5a0194350839d095e08040638be701da11645fe4471807e16442c78d3288b3018499980668403019c1c48cbb1826225c65e80ed0e9a144459b40118fde0184033838908b2033423885770d4e141c0088cb518ce30bc5d981751826225c076924e8023116406187ef10b200445c6836b18522fb4632830704f231b2008c85908b2030c3f7801104ea0dac5f6401190b215dc33a84710d4e141c3f7806100ca018c033887306d631d46328b2918e20dec24183a50ec21efc008820090e721643f7836b185121662bb867508e21a9c283845901861fbc06086a10b1a1a643858b8d10e6220c42c8c3d188a30c45b7887c91071a8434c870b110631a242ccb8d0d4219d434c870b0d4e141c42c92b70b1616345548aaf15162fec58e48838b1a31d463e8b2910fb1bbc5574859977a2e3435086750d321c2c35385070b1a4adc5578a8b23ca120c23f885917f121ce5c68b6310e631241808cac90e72e341b48a4e8d4f1a8435686a7095d15de22c80cf1a3911c622c80cf1a3a15dc22c80cd018603041ed8bc1029a11c45f98051088e4d244398019017d21ce312861d0e3219e2238cbc10aee11640618bdb06d6220c33a8b8d16de11c45868c0317f216cc5f84471971a1abc2c58043008211c44398bfb12a24b6c43e48738d5e11c402080431956461466a830110e5220e33a83db0d5e162c2c68b8d06d62f0c5868043008224dc238889f1106461403383890b2a2534665830118552c36028814d07b625c458692249787019c2c5858d17d2300c5f88bf506022284552889f0b2a25c41138bee97831fbc64045778fde2efc03383890c5a1874209857719012efe0338389160318b430e840e934b141c353c3cf2575116622c8bd717861fbc5e38067071218b430e86a719422f12353c19d03362f4c5df8bdb17b2035413c8bcc88b32f0c22c80c1033e06a45e29115177d11666008bc317922efc22c8bd901aa2f3413a8bcb178203b43f78bc700c60dac5de8bcf198e269222ccbdf0fde2f1c5e48bbf00a2300403080c10d421894353861d0ae24e6405f801916020f6c2238b1f08b21512580cbc3178203b403383891602493a5e4cc011782019c1bd8bc30fde2f1c03280c9018e2f645e6867517c2302c5ee8c110b2a2f241b58bbc9823019c23683930f6e1d5490a4c0b8fde2f1c0638bcd02d633945e24c018fde2f1c0ba8bb380ce0e245a8c62d0c3a104a42cc0510082019c1c486a10c5a1ab42b88175260221641ed8b508fdf032c0628c0125ae2efc3f78bc327323ada3f7c0cb18022ecc96b867517c203145df827517962f6c5eb85b3182201443f78c0a9823019c2c5858d008624dc2ca8bc89817032c6008bc51802032c5d980c5177e09e40c58bd2980303148f88c0497f7019c1c48b030b6625325edc58d0b1e0a3a33ac3dd0ce90e8e1bd83a297673ef48f88bb28ff333fc3a087f901592f465fc924b18012dfe8dd932c92370eec83a480f877e41d23dcc1110e824c8a033ccfd254633f45e8880f0f72019c6938211164a329a033ccfd1916101c03344358b16164465f91d52199019e3dc891b04222f6c4078cfd19160fe421a8b7f194a157c0334b7f964a203a033c06700c608242c58591164a30445e590cd257e07cc164824917f5246e5ed87b900ce018c104880f19fa322c1fc84350b1616449688c2116fe4afc0f982c90492246c5f08bfba41a4c8a5edc7b9101e4b4c5bfcb2521991ee66958cfd19160fe421a81af246a1ee25a8c4af0a812cc69b287348f7333f464583f9086a2dfc6458cfd07f22d444078b311fa61ee45d0843502720c445fd8c5b17b62f8c39a806b19fe1f349968c0b183205bc62b4c0b87f2302c0b78c609817306c6058437083619a45f391171825316e2038cfc97f7322c67e83f916a2203c7e98ba1086a04e401c87390ece06d421a47b9974210d409c831119fa0fe4022924d00ea101c96b8bdb0e6a01ac67f87cd086634045ec932d18b202b49b187b917f6120c3f78c3897b700e401d80371fae2f025d0cb2519452dfe20392d6966333f42c69029086a33f464583f91a32034c09c8b511a16013c48d8be1006e1cd467f924d010602b49b1808d017e300a48dccfd080e322a407ccfd19162cc4407891b080e2f825bec0ef0e75246e67e8c8b1662203c35086990e1610d41fc840717b62f645e786ef0abe246a598c62f0b1618742c6859104122cc410e82170422321c64f901903e52cc6104858d0b22335410782071955203e59884351b1e33f464583f916a2203c21a80cb006e33f42c5888526b2342a407ccfd19160fe44078b31086a) (ReplayFast.packedGroup 6 0x1c9e3618726927f1b045c344f98d8213e222ad2a308a924de3228c4e838b19640e249318d822d52007c129001d24b607792d887470ee41d1453b8dce14ea245c3610915246e0dc914e923306e489d491783724c1a487c1b924dd0bce0dc82f285df06e4177490b8096394247bc63b278120a63698828873319241cc45998c52166247ac1b9277d23c623d922091d306e47fc480d9bc6465a363c6c71019239e35e927c91cb00f498b460b80320f7c1178970801f03b4085400980121d0c0568003001e182a471c0d3123523767278db7031e3b0a46bc6e9280d2336288851511cd22f645e88c9126922f64708051117a36da464c51511f122fe23680ed0252493a45ec0571f4a106c7ce48b78dc612ba45ac195032235fa238c1bf08e10bc60dc82f09163125c8ab48ad8282047c09184a524b517a62f490e09153094c659489f80323fb244bc869017e111c04f865f270d225600c8ada87270dec1dc839291270f0401e80d3026e1cd2448c37b08da0e3a446c149022e06e492283d709ce4cd437e936107020b9a22ac14907ae13ac27187010dfa1c0c9ad82e7248a11549b0488b829a15bc27584e30dfa4d6c24782e6910f00dc441c73910fb1d0c9b148118106020430248078d6e1b045a348038d6e1b0c40140af84aa02ba3c5c0cb26591df63fd878d0dae0c4c89783090b9a275212bcb5b03ae1b1c32182b5046a0d3c12b89030f162034403881102663f8c3be833f206a09645bf920284af2d6c3218249066223dc496834f046a0ad40eb86c70c86214c428884b19361dec3c48fe31f9e095c81a890f05b60cfc1e2821902662df2176c1b905d921ee1e1838e90e700ec8e4486d826a034c95847c783720b0417944799bc61e0425b8ae081f303e4971447388f21a1c23947bf8032022c852822f0e0d1cce00c80e9014a4294383471d8032014c45e46838d82144c894845c8c1700f41e091028b8718d4207446f9da6355c12a8f1487db41cc6878fce87c30d741b943b18096271216bc28d20660a1a0bec31305660b5a03ec04b223d01ee0eb86f680f319245f240778c7a1c72022d07f0c2e0f82021c1a30336384a020cd93033e35d200dce571b1a383200cc0190ec6006a01fc6c10c7a2e1a00fc63d0c15007634187f0803723d400d8887003201e400e893f003e246401f851b008206f40be404183ae0d540a98163119a0ad411a8b2d0f0d00fe03b803f008a01f428e83e91115007e03c81d70c8a0d5436485130e3e214c4258c9b20b63f3c481801f1262435446e401f8b9a010400f804300fa147c86b8dd30f8e11ac33186e10b863b8426a83ac803b01e4124801d008a193495240798f7e21b200dd0d9003321ec439887b00f6199403c801b003201f443e83b1119222a408f816520d2139c48583ed0c261e021f6c11b0082011429584b71876370471d846f07d90ec643e8665003600640b29069076201f403c8665003600640b2906909ce21f403b803f008a184c399888321be13f4445d3010819220e2958041008a16a243ec66500f2006c00c807d116a22440b2835b20d2139c47188830c2623a203dc87b00f622d443e88e900f201f4275889106b6220c87f88e2910701e400d811f112223c425e811b06c238c243ec89100f2006c886812111c6046c309928b11c901ee03d887d119222a41f7910d12161b7436084f90c26245a43ec07b00f201f4153910d09ce220c12f887c910701e400d81210082011444588b70972046c6e08e3b08da147c724487d808201144458893097239fc7c68df708da3e3c28d8159112901ee03c801f00fa152c275807b10fa11ec1d6889704be223444182cb113d220e2608882912f01f400f847b075a13044588361212222fc441c3a11f3521f643e90ff116d21f6260866504be224c834910511290ec6449825f116d01ee454807900ee006c00f807b00fa0d847f790910dce3fcc4a283b10242242c25b88d707423bfc71f83071ee1182e294860a90f7454c456895d11ea4674443831300f601e41978041007e011403e887b1b3e06140de84ea90f70d2403d8079233a0cbc1ae816b06e121ce45688f512ba097c46648598c8a2a0a3e3c9570b9e252a3dfc29b27d51d8602a80510c6a18a414845bfa6c6106c3e34577806e01249604471a4be47ec98644598cd20f243c242018a2a299a030c31322bd00463f780670d5a1abc2c585910d3200440308c2902ee05cc0b48c411812041461a846d08e22fa40638201185e31148ea8c2b1ff2165496e420180c203240638c390cea30ba0ffc6ef0b7d018600880610fde05cc640406180221fbc033806102d205c46068c7908da07fc63380c723e22fb20ffc7ef18d63034008806707121abc2c585910d3247540ff8c6305e615dc5f6406180221fbc35686af020a11c43df86ad0d5e04141008011007e0184316858b0b221a640bb850908b2032406388730af21d848ea8675171a3fe442c819b18b9216603383890b1a2e2434b904900ae2d7c02b806701da11b4927887b19ba0b5464647618336314222cc17700ce11c40308be717fe2fac076846d249e067c5e84201802200fc03386ad0d5e162c2c8858f0d3208048ea81ff0ec2041442c8ff908b22ff45f38bf717de11ac16a887b016600d222cc6af002208040ff876110b205dc34c85910b1647547fc80670192)) (q (ReplayFast.packedGroup 6 0x2752163c58f058d010e0ce8e548037006c0218d83034e37fa672c5910d6530e61688c3899bf16cc4fc4cdd80aa08840454cd599aa385c16a8e2299ab0b441698e18999b33347334cd19fb61a948c54ccf9b36399c0cd8e20999b3a5c0c38e209997155c2af8f26936f25346d38eb3031e38e2423c847136d08fe311823f046e255265ec133026a3d2a65bc0cf018636c265ac03925a9302610e8c08996738140c88e7298af315c1f74cab805600bc0b24ca79d0a36e40d08f8698b3034c62c4ca19aca4c4c6d849e180a22782649c055011532363a8874526c52fae0218beb032a06446b94c8b8376111a18ec30106391f260dd81bd0f91321e113822d05d50ca60dc83290e15145e9b18d9a89df13bc28b4015877e0052638ce5f1b2a066c70a4c6d9b62063c7234c5b80a2035c0454c59818a36c262bc5d528fd313e2ae8f248cdb18f435b866c987b366c74b818f1c412d8e15f82c1165a2d8c1c34c3b86021dda618ce7d18623af261cc13324a20c82145c243218e0a2a618c1871c8d30be0e78ff505e5306e109884e9833094c0584c1181da04724aec04b12b9303e729818f1b75302e2c8861d0d5e2554178480f809e203a3dcc1310f7130261e592e491271d044494bfd894604924e2c90f023d1aa6099925302211a7e32786338d963f72254c4a917f9189e2418904895b053499844a989521c4c388854b08c234f2254ccef1812302c0ba8c09181612a425686271812302c0bb84a9095a1aa434f83410e221aac38a82ef181e0a9452346278c66189c1b589c489531aa434f81770c620f3425446318c62187c20749c583760d9c4e28288981f18cc30f82670e221aac38a82ef148d302e6058d36895b1aa434f813f029a12b2605c54f1a79302668b87130e223006293908697fb347c64185571a792fee1e0934e97ef1c44389854297af0f041bd8bd685c306e417086b297eb3bcc1068f108a030b4416a8ed4814718dc28080a297e748ac1c94bf1843a50425f7c23d07be29ea5f6ceaf1b46063c7184beb9c06395c0c78d848087010c0d0818b033a35d2021c01b0312061c6bc40418026010c0c3818d1afd004e00980430081004e6c18dff03523972005c87708d6002c0098bd697d304cc39d441d8de6107420c8dac949f085410c8ed292af393c2368e3c80130f04004446f88de35444ab409980a20264527838700692f56228912d139d1e3e52790108d1f052c07388948c6b08dc2c5864f0c6d078631a862b0a721a3a0efc0510f1d018e00787510e8a1dbc0f081df00c62f521d6c0d9279e0eb25d3c05707a62b0200ac7730f3e005212dc1c704ee01542d2901b149e096a58dc14d09c5292e05e83130359010e0c480429477112c36e9188839f073c1034a33856a0ae44ff49d193a2148c4e449e3878e13424f0c0db0115277e74f8f4b0abe3d124eec5a524fd274e02a8225011527360fc927f06561c324e1ca431476148c51946c98d8a1b2452549b7a4763e9a325c64b064126a612a8595003926667338e7d0cd23a1a12bca29137a095c56b498595460d6c57b48478aae15547d148198c46186c5d347df8a5a14ac58d4461a16e11823ebc089010a138a230c461171d1a1e52f82b314210a0614088690c6d13ee76c8f3105a637a2270c2bf03e5076e82b8e38803b00744f14079837e082c0ed91fb2429007687f91090a42270c00e89cd0a72274c4d4807913be195c3b189e1097a3fbc37289dd07421f5c2ea8687108d01e65f489c3130a442400e89cd135214e44e986dd0a4201e42e6929910321f7c27089b6891b086485c401d88a226a41f18533003a13ec0a981590692266200ec9850fe21f6c00e89e10daa1144299811b091a0e845f4c2cb13b90076332845107c614cc36f93b320aa0d644cc898502b20ae408d86dd09f600746f2490382d63a5a38dc5cf12051aee35d871a97cf0c4c36b86f497c308ac11882f092db25b41a98a06928f501c4a34bdd87b20e041cd492781de249a5edc0ed25b12f6601b80cd20e92f5e91c932e97a7162c36586b297a3193c9cd4459843611625e7c1492661138608d84e0979709041ae828c95070d743708fc10d3a1c1c1b8836f0bda17ac5414bc98dc2178c5e2c6cb0e0d21fe074887f21e6111a5e1c1bb036e1c625e0c0f727a516de2f785b69767033410690bf19652e5e97582d50ede2df63a8800e803300645cb477580321dd23c7c0190f1d24ae00c892a8e33006438c423d803208f254fc019153d2ab600c8aac872f00641cb424580320912250c01909412dbe00c93ba83c700640f14b6380323d1a0f3c01903cd10e600c843896bf00649dc44438032110a5aac019276d2cee00c90ac965b006484a4b0d80324292581c019212d23ee00c88fa914b006445240a580320292578c01925352b6e00c91dc955f00647e14a8b8032444a053c019014d0a9600c82a48ef300643bc44f1803213c2541c019218925c600c89709047006441142ad80320ab2527c0192099275600c9048938b006480749a580323ffa01ac0190069022e00c808a92bb04bc75649579aba094476d48e7a25e239c41d495180320f6c846494da1e2069c0ca8e14852b1aec14a48e3809e238a07cc0cb01f11fe606587f89297013c64941fd841e07f2392c2bd0e49165e297859688c3152c23049458d82337a21fc6c5087d) (ReplayFast.packedGroup 6 0x5fa0f1c15d02fe151c11c854702ba078c70988370d29265e99081871c5908e69908d8283c7513c0aec15d08c2151c7b582391c2645d47ee8327121e05742a381e30d2b49841a98996847345d40ae81531c2625bc11c8af71386274415a8235067e422c87542399c2645d44b785471d523d8c7b3815d02a61a542348deb01ea4c845bd8d7683c74f3407a8b7b1af90576709815d02a62d4c4c289db16ae2bda0aec5471c261e5c11c832702ba078c5aa42398a8e2d7c11c8b2b03ca40ea595c0b928fa4c140c24ae596ee14d4595499795ca144c567496f92de0d544cb496f94120d4c4b74fdd8f022b3c1a989b48d2b2b3c4da82350c122b3c50f8fdd0d860ad434a4fed88da37da7eecacf06a2287a7ecc07f088d097612e8bd086533f6c14e86a5065135f69908d7c8c5318a40d64fd7931a0d6c4cf4fd3a2f602f27e6c191032a35ea604c13b18113f0e120835d213d0e1e1ea83cf070d3ef61a98355140539363228e4c9c27151c2a8476d9a6a34ac2ad8c808e571cac3b645518aa2384a7d9d37d05d93e9634d86a30e093b0e220843b0115384e7618fab0aaa3ec2282c5470a09382610d90748e571cac75f85591d7915462a88ec70ab63eb26c9c5f91c1115462a685511d7d30166408d35189215740c78d1d27323012366cd93034e384a314c6cd16c90bde0dc845305ed188631086290cf93e760338389193232b46638af303b93e4e033838901722d4244bc0dd112d3e2e0a494509ee30f7c1ed867e99570f5c6554f4780ce0f141dc8d0a9e7714748014f099f3a49ac7844b218a4e14b459045258a1e1492798c44d21324352726c641003938262f7938b0e3136d657f89389b23217c13843e787ce10423dfc0510f7d1dc617e8de687cf0f9c9f945cb84f609cc2e5454f8ee2153c75e85511f4d153e2a7855d1d8d35f66c88d7d1c9a063c6da4b6396c638240ce81a11b0138266c481a71c112d8e6d38e39033639da17bcb6305ed35d61bd83b907492a3e3cf83a48fdb199c91245258a4a1fb2379cd750de62a3a3eec6670fb93c3e2298fcc9dff06747414ef19f0a393c0d38db69cf739ec0c58f768013033c004488da54622322dfc3bb0b7d28ce6bb8f3a8d0f28cc3434ee18c7a46ca448c3b9112130460948c109dab082c9ce41eb8bee07aa581c0c3110d128601784a08e670f6c39940078076001a327c64f1605011629380448b7f033c2df445981aa11620f1c1b903c523ee38a88fa9afb064c0cb8d7c9c3338647bc4c019802515a762c08b165a2f8275bc66724652f7636585f70e0d24563718eb70e0e17dc5ee8ec4919b2334476851312293b3e1ed8c8a9d9b1adc3404ec5910a12ca75bc6e30d363efc2594dd99f26376478d4e1d85fa0bec70e4ead87be1bec2734b7f819e2dfa743cfa7244e3cb24e8c9d113b5186e30d86230511396e7628e950cd23aea5e8c22703f107ae0f58bd09c2300e48774e078c7618fc00e41f989c207e26c1ce111b0606340c98e069c23396c708819f1d812e065c08187031a3942724c16d18e1379619383769b9b00c41cd46f988de4b82379c19703263602042c0852211107620e86f90de535fe0de84b09aeb385476381a91b29345e06680cf1e492f169ed92051789010609881371bcd004e0098041170338240c98e84810b3924042816d1c9202140b781491702139c9d18e8697033924042816f01ea052408b8b81179e138c655c3db08192e0636f85390ada137420683eb1afe204c48c81648bb7176c75540858cce1d8c04282cb1ae903865c08d16810b39246f281711bca1d8c7248dcd0a7215bc7568583010a0d841b880e122a635cc1eb93cd195645b40f987c69d5b02e46f2c7631d46199c6f2856d20e13a8e28f84b09bcb39243b181851bca05ac743c3d70819303e6078ec89d0338840c88f189cfb03140658d429caf13fc9e34c6d98da3af272ac3670e0d39266e6856f0ace39249f6932118e1394e74f8e1506023a3a724cdcd0ace15bc0bf4d13a122344a6ecc6691f1537363b184b09af305dc9ef4b819af237641678dcc93cf2e044f34e3f8ca2099a71dc12b026e389a711ce531c4219a47234e198cd23e2270bc30706023ce2706ce391c3e0bec7134e03864e0bb26ffc70701ee0b9a070c37306e203845864df59b6239f40cd8e46986336144cc8187186233343348e529adf355c6b786691ac937a603a807109d1376e6ed8ddc9bcb15bc9144ddb9bfa19a46fa4dd38312369a6e0cfa51e5619a47d94d8f9e5637742368f1a98e331c46c78d89031e38226c7c189030e36023dfc0db0f7d36362f6808a9b0b3ff474b4d839d02061c72645c38c46170a6bfd2a308150fae206802d07d64522580c40b02f22c02178cff5039e0bc2205c61d0c5a102a270c2ef09c20baa082c6af0d5a0412543cb2d05dd1b4e36a86d70da62a1a6bccd1705aa0b447664085811202126bac3df0c0a021604284e687030f5c1c093609ae7053c1974d3d811248da4f0c22f13c134de09b902c84d3187431782689a6718848ac4d238c3652421d9c3d10765346611a92c49a2f3b3c78782d31bb5345605f8c438056027c6214d138cca44c24c7c35106aa263a672d33724263392687c223039d340629e816499fb00b49f34ce9832239325f5c3d121e9275617e83071de1006e5f5801a8757188c1d54105820a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e9c38e8de111fe233464440a78136141c0bc81470d421a64382865b014e225407980dd13cd196e029878a8c030c9c4b740a7912a0374053450780ce0e24316861d081e026c033838902f2102a23fcd310ab6349a04dc65b0eda2bd4300800b030a162c35086990e0a19d42c8809b0d4e1e14283847f1f26184223fc09b0c5e1abc30e82f304c625bc0b1892b0a8211fc47f465b8cb632023c2cc1710ee03b461a465b8b161a8434c87050b1a180445d90850cce19d43f78af502e2371c033803d0c5e18742c882670c22330c1968b25195a3214849804d0d4e141c32d878495eb05fc300840102f52ace9bf84608c03019c1c48601081523be233846d183918063008067071218b430e8171081d180600586eb0c5e1abc300832720a648d457a829b12dd1f9e03383890c3a164411489548c03304c5208d110dd61a8434c8705246a08c4477860123162c944d292bf17422acc3f34c138fde31cc06a8c668017002c4cd4bc7864e4fba005c00b0d421a6438288bb0b16163421e90848f1701444f3465b8cb6019a005c6a10d321c24005878b02de16123c5cc130016152c19392d31a2216342c89031002230a49578ca5178e2f343c58365185606440c38c54985730ac1058c2c978f019c01e8735217233fc6398c4d26ae2f1a609c00b02f216125e6cc63041631923c5c067007a06d485c8765190a33fc5e6878b18a12b46635813919c1002e2a5800b0b0a05c456848778dd6019c6708877182d2b46375854b00ce2b446954af580ce338460b92c718a51f9e6e386eb00ce00f483a90b90fce31d457a90c09567019c6428cbb1566304a614cf5d185131a66348d0718e92fe6027804917f1344603383c1078634426e3d2e925dd002e0338d2b07861bac0338d2b1a3a308c0058be295eb019c1c48af4999308ac1764c69827604e46344c2998ea04bc6144ca5809a012c6164c8f994a082c6474c8584260834642492587de0a9c66444e99ee213a2482c5b31209001e128800692430fbc49085d1124936ae579885d0039360e312861d1b0619e26d2c07500e61a2a6c1ca590cf9272e92c809f2651169e2d389ca9a0719746814671a4ae48ac920466f8cde19c2674ce0d05fa33a25fac12d026e3852323c65d0c8d0a4614f8290944f1c4c80542a9944e2fd20cac2a9032a062c6c44d7d8a8a3c3c2a34cfd81ce4002589cb1319fa01f2021cd7d1b06010c7054da39dfa385c71c4d8d9ed23d942ac8f609b0f021c044832e9b0706440c58e009afb3a8471481871cd5340e33f92430cf9196e1dc83c31a05180e33f865b0c0516ee2dd85fc8523081c1484d7b9a7a35ca6bbd1f50a81351680983ae94cb29945764b4396863e8a697c211101d349601c803d1be133f679c8ce9860e3bca659c9bf198e29225afce7d13c635325a1c6691f5d2c4e0968b128c47188c86849d593aa38747124adb9d4e2d0c5af44ab8956015c56d4b1385fa01f2503ca071471270e2a98e929023270c2de881092eb2c4c564496592ca25a44ba825f12c531ee09981371b8d2fa62f593d897370f1c21990ab17352f9e26d84d9011517ae2f58d8c8a0314046e782cf1bbd2e6e1e384ce968715542a98ea49447053c271425983ae190c12c49f9944618e412f89f8940f2874503825f13e92a4e5a1825f15252d7e7af855f1d512cde35e8be6966b0ab41b746478c8e19f205dc52f0cb202ea540ca81166e097c5b64a659736097c54c49cf9646097c53245ed9f6237ec2368f90840b08142f693d88b2f1adc37842338282497205dc3a10b1211448658597139e1fcc05d8233102e2d7c1484b13966a2c4c12f8a6e8efb0acc3be4b778d4a1c224e7c3e3207a273a27ac2a309ea4a640fd85cd0c362f925afc1fb09e919b62ea866c96ab197c9e24077a116215c03b4b2b83720bbc352870695cb19a47d04a358d361a8c3834a339c323c624d5c08f1355289e10782191ddd278e73e80c31b29274610c80c717d1270e1e9930b13a5040e0818e56932f00e401b8d449153021c7ec484795aa12f456546958d2a130425b8a308d2b286c25e8a26847308e472c8eaf033a383a33dc91b19fa2a1a31ac67b0c6a38c40cd8da28c6b06740d08d7a868f0d1c34a42f58c6a08dc17a483784321dfa1a3c847068d1a564238ebe8be708ac0fc45f18be617c404540978122025c6a1467b9b0e39cc0d38e048ce721a433982708533094c14c88a88c57013c0248daa8b330f644e943e59f9a0f921f3c6230c5619ea1a3cec70aa63af2085c13502150aa672f8d9503423aca11cd1711965078e7c381911ca105760f1815d125608e4230854319ce34bc7c98694847305740f184610a8634bc63d855b1a49078e801815d82ba078c452846083c705741a4815d0a8e078c760835d1f0245ac67441e382ba46740f141e5855216620f1c15d04724c840af815b114a1c542a38e1303ca0d747e086a50d620b9c930836d1f76078c51943199b4a38d40c78eb083cb08e40b6815d04762e440ad905d0ca24a841548117010e111c1f381e5279108e62a38e13030a20dc11c8f631d5237ac23483191ebe038c82b911514650c6609c80d3078e1ee40da93150eca1d9c3a0903f242a278c7168319068e3cca41bd19d02b908e60ae88a51c264f8493081e386aa28d42898a1e82bb384c572854703c63aa40ae8e6f132e) (ReplayFast.packedGroup 6 0x15c02a8053003216346988ca91a0a3224482426384d2051c132817904c6187431286790fce0f6c1568149177a2e343534263803218b430e858d0b1e35142b686a10032002c03383890d5a098c2368c2302924e8c25986970ee909a617681478032051a132c0190b0a10f403381790e3a098e00587cc82f334d400cc0190a3e002c038807509d605e20efc06f00ea111a0bcc01901c737840058da500ae0154029858d1a56312457f86271a19029e6f0800b1b4a015c029858b0b1a242449d894317562c7200cc6af0d321ab405386a103be05bc22d817502f2099428f800b003233ec33a800b0d42189439082630cea4b4c1348ab301c5098e95b853f07dd077e31781df04c6141c1b587848a0f098c391862e84c705dc0efc50704c61c8c3c2872300ce00f46408c231a7e2f8c3f78131078a077c8f7883f059209249068c27164a32b23c2cbbd03bd1a9e033803d190234fc6568f9d0fde1a9c1e2876b184d1c8e33a8bbe8a7f34ec64085551a55141e200851f014e098c2c5859123aa141c29f86778c4a187433b453f8b1616448ea85070b1616448ea88488a0f1abc179800b154219d49678507186d0bb6005858b0b1a1f142fe40a784ca0064053817502ee0dac5de82690cea1e12053c2650032029c0bc867503be0a6c41f40a7814e09945de8923003219d420087f6814f099400c86750a7e1a84132862506ca1c8c00c851f080225240bd401984ca002c31286af0c3a00640ba836b177a0bbc66380a70cee292469f40a78016162c2c682a30bf9006603383890a3e099449580191602029c5de89230f7d029e00586250d5e162c2c68aa10bfa294491a8667278a2dcc1e9883f014e0bb44b7878a8033099428f87970a7e189430e86770b16164400c88499a7e002c03383890d5e162c2c68af305e6141c522479780161a842c5858d154217f491a836521921e5a3c5cc6b0fde1e2a3dfc00b0c4a18743df47f7a5e21e123f3c0e907b62c32132c62f02ea099204dc09b193a086464f426586ee18bc0bc886125a609923e2ca5912a518be3fb851f04c605dc0a6800b177e11961ed84ea84c70ddc3e2862f0fce187431782630f0a1874312867906e61194200884888cb0d8400581ad0d5e0bcc2c5858d1776141c2328d3e8d170f7c8b1868a8fcf3f2c3f347f78c4a18743fb87c59256187400586250c5e1abc2c5858d0bfa19f46c187c505de08ac1318cc710c205dc42e896490c3002c2c6858b0bfa360c312861d12a619f23fbc6790fed1e2e6888ad10f151fde0058067071228543e6c413137d1efe33b8cb28827002c2c5858d0e7e104a3c5c78b179a06d43b487bd086e323a3c5c067007a01ac85c87cd086e31ca209c00b0b161634460400b8c5a019c1c4861d0f16104c430800b0f7e15e43c587f700a2014c43b478b8fee1a84312862f0d321e2c44987070cea42ea42cc35310b1224e00581770f162184619836b0c3a1fdc039862f0b16164413381f30f0921de0b49077119a3174620819b17fd21863fb86a10d321c1443086750c5e189485d48618016187434c87f70d421c1481587090c4a0dac33e47f78fee002c430814d0f7e039c1ed85790d421a643998707172a111a430c99b0fef002c3df80e70fee0f6c44f47f78016052c3df80e7112a2182071c0e319cd1efe0a3878b801605dc5df471d88ce34aa32dc46712b9038e033858b1a722f7c4d48c9480db23bc0334019a3aa2efa009c2151a6d002e071858b0b22004c357800b05da475431787f7172220fa005c0e30d421a6400987070cea019c1c48b0101c647bc350869900261c1c33a800b00ce0e242058067071218b430e840f008e196a005c0e30d421a6400987070cea051c07186a10d32004c38386750fee18740058067071218b4827840f003201b40a180b302e20412009c0e300161a8434c814f0e0608b400992d30e3a03a45928733047a019c1c4858b0b1a2bcc6da471d828e004c00587030a7f4b4c0bc81df84d21e12009c61d0016038c116814f00ce0e243168013209e102c1ed81df05cb1c741b289b68027038c116800b029e019c1c4862d0c5e1abc30e904f00260f6c200931d05ca0d947e4851d28e9004e00580e3045a019c1c4862d0c3a413c3508bbf02e23fbc1b28ba900263cec5f384610a7e34ea3c2c0670b1633b469f8be313523262009c00b01c608b40a786a10d3213742b387bf0e3a004a283cced18460b5464c40e386ee0c9c00580670712141c20583db16a2038c3c285b1113d1e1600587030a0e1874312867900ce0e242058b5107b648cc0058703164a32fc2c6858f0a96135463b8ba11e8e32043c28c228a0f0ddc317861d0a0e1004133800b0e061e2a283c06707121abc283887716020bba43bc507177e002c381887701721f9a43bc06707121abc58082f28a0f141c1bb465b82e2196a283c06707122c0495f800b0e0621245208bbf0b16147c05980b702e221dc1958be70a0e24ea43bc61522ae04123c5c7e704c91e16033803d0fde04c485c46a7826204dc60a465b80ce320468e8c991846318466b821511264c32132c62f0c3a099403383890b1636aa283c067219e32620a3c0670712102a005c00b1335029e5fc82751945026e107820d1961002e04d8147178e029c0c080a70136141c0719077028e002c35086990e0a22ec3b68231112a)) (q (ReplayFast.packedGroup 6 0x2dc6c9441d87321c5c2fd841d016e13c220ec5ff07321c5c2fd85f909be316c26a843d0a92238402b841c8e7f014c63843998e2e17bc28f83988e53147c3bc41c58c722b2c56681c515711c5e21e864914b91c3e5b892af0e151a2e23484ca8ce73fd40e390332819198623580088c13198c81445bb87be0a7404545959b320c046c0457f8a7210a422280848a1b0f54a3e447f88fe40e2263c1891ce1122e39f8c0e88fb098c3ec872f16b9112608a84e08853147c2bf43ef9d1e3c2c0cb86ad1b310e761f7834b854e0792181cbc31ca908ee4b6835506a226520fdc0530e1d07965a981fb159e1d8c120907b20be131c5a781e50a8107ee5a981fb0ec60d2a0fdc9b50ec607ec50f8a7506b608ec5a790ff1fde0d84181848b167209943728c570b7638da186c085232508ee5a990ff16a607ec50f88ed04ca08ec1a98aad136908ee53a8449167107ee5a990ff14ea2ce41ad81fb169e29d408d823b136a49e43d0878d0ec619cc1f7423b8e221a2a0fdc76303f60fbc15a8fef21fe1b443728b3914ea2d342c485d508fa4a6458741fb86b629d20f2c3ef054e29d41f782a706be2c3c32b88ed0dce1c9461b86b70cce1b5c159831303ca214c42887c30f1a1fec89793fd0b9a2d342e2857b0cc248f43be81fb073a1ca4290830d167e069c21441e5a2a218244768fd10e2e26d4286913f04760b147e580b903ca16521a5c3530c8a08d41f786b7054e0d2a3bac6cb15111a2e1b0868a8afb147c2be40458a22011223ec8171086206c3c888150d7a0c4c339847d10611db62ea81c489b7136426d8b348e470dac4db471d8cae207a1f8c3fb07e210d237fc4d309ae0ab22b2c6b70ac91ace1a981e88d5f088c79e46ad86e209e41bb43e195160f82353cf871d66064c71c40678742019a350c5310a66298a34cc94515911a5e7de899106a225a2345cb550a5e21a48504677968a2ba40d6825f152919d64e78abc8ce71b5c5ce466f82b21b0415a83510e3e1a0c425861728ed196e1938cd11bca1c3408a80a48c9f1b0435f8b588c6f4e6484986f28c5f0d947e4462d8ff21f8a005c00b144d189e005866e8467002c1194625801619ca170c00b05c118760058dfe8147002c051459580161e3a145c00b05150a06005828084b7002c12d459180162f022c7c00b11590fde00583f68b1b002c44b458b8016222a250c00b0941160e005944a8a7f002c486452f80164ec2142c00b0509143e005891884e3002c138410180160402173c00b05cd141e005935a88ff002c92d44658016487207bc00b01ed116e0059024886b002c31b441380161aca205c533127d0ebe5408ad887030dec1d243418d6e1b045b3431d824a048c014807f017d0a461af90910cca0904148904485db415c4db40db8016036c6c842998d3a2dda0cac359032909a62878f3084cb2a7447a40e38e26038a054c0a913c501b6043806c808f04b402342638a56456a102c13b18f5075634d838082f3198c102404980922c0a0a3c0371765049e6219130820b00e45fd40e38a3a193a036c08917dd019e2978bd4808f083c18e40198a6a28ea008c215124d002e005801100ea01c402384eb01c600460088019029a011c005846500da019c33b406d828e004400c80471d9d019e023800b0d160066093810502f201b400c9003008e00440058067071218b42c5861d0b1a163c5c48b5102d23514132892504c60752132c0671a4e308462f8d0b026a1d1a093c0190022019c1c48d8a820b05e403680192006011c008800b00ce0e24357858b0b223e4c2058b510c2229644748cc7186e029e2888a1c8137033414c4047837a004600c800b00ce0e242c5858d0b22026c039805500ae36940088b2918fa24e44948f9303e5004604d800b1b4a01c40398075014e006403383890b1618742c68591008e2484008855b1f262554275800b1b4a015c02a80670b16163464891e50b2a24e2008c09b014e002c132801108f637a2023c00b013636940298051188a063c60140118016369402b8f4700a6004402a80470032019c01e8c4119523414698812b04220dec2d98a8f0e59026e05380190016019c1c4858b0c3a164404d812708160f6c7c992df020a458c2758c0d04d225540a7846d18fa302c49489011441041600c806707121a5c04d840b07b6049c053800b0b161634176892509d6050c602810485db002c033916309d609a40a18c21188a064c45f8d392496342a093c01918f21fbc04d80a70016019c1c484b12296458c23d812701160f6c205412780ce00641348d31078a00f42c68591024e05240a78143183e334c62080ed043a01f41808207195109a600589d884c717445a041d58032002c6789003168d026e00c80a7001616342c5809b0eda249204dc09b0032029c033803d0b1618742c68d3118fa349c3f7847f0786119c09c8b4b11d6400c7c9926103aa1bfc472847b105e342a0eac58b0b2208240ea81f3192d026e00c80a70016019c1c4858b0b1a163c2fe840b087619d452c8baf075e1db4634809b07de0a9c5a68b0f1a1a0dec47283a10fde4d0463a40a780161a843568263028e029c2b683410b05029e2a5843d04ca00640058da500ae0154029806707121a8431280a716a210d413484131f8a119c8f2894684d33d1c0088067007a349c622865b1a1509966f0800b1b4a) (ReplayFast.packedGroup 6 0xec61688da085a7014c6c080571b5a120c6d9847b00aa16546cc820f025a01c403a82d30f32139c375831e85cb48146d442d380ae36b46d883bb00aa014c2ca885b1b0212146dc84831b663664107812d021e238c83a8d950ade2264217888e83bb01546cc820b00a63604096859505a635c42d882c903ba1dac3ca831a85a70b4c085c759182103a6104810b041a367404983dd01d20b92085c3bd1b2a04c40548037021e083c83a87350ea233fc1d8846b1b52108c6cb82d323fa042a211c22b0b4a48140199217109d0ec608780a91b2a04c401b87f90e69047e107830100f90306235846d1b6636dc0a787030ae64eaa053c2d5001d018e12a82d500c5025617786a514f60bc2049c09501263a5c0538e210182399c667819d033e036478c8f2d10be047c0ba812386c24dec2a2411f9bba024c74b80a701823884733819d1e320d9c78880f11e2a0b44091811f24a9048e0498e97014e03046678e211cce067478c83671e220c043e6411f81263a5c05380c1199e3884733819d1e320d9c3df40c181263a5c0538e2101823cb40d493771b3503060498e9702d2355c78a80a71c42059c6ee80c12732366c0d3808f01863fdc78891f717b503060498e97036e108c794812302ce047c6c783d7037605a46ab80a71c42377409480c11e3e3c941dd93771b36069c0248ff70412324c154411f88463ca40498e97037606dc0b48d57014e38840b38ddd0252047c0608f1f021a1d443a287b508663c9468b83bb26c648fc1d88d9b1e36082402893268867024c74b80a71c42059c6ee8129023e04343a8874502d2355c9cc85168847024c74b81691aae029c71081671bba04a40918f2b023e030478f83bd090611a43a691ff021a15643a587511e4a1d5c9cc92191b36069c2bb8ff7062a3c4208fc093023e3a5a060c0931d2e048c08f80c08247024c48140c181263a5c0608f2b01263a5c9bb8d9b02ce377421184691e52124c091442381263a5c0538e2102520e6a091c0931d2e02542568d8e823f029c71080f101da10cc73340a7827e424c2818ddd014e04cc08f40a7814e047e7888e6706ce1e12053c5031bba399c07787a11e4a0c4405383b707b60f741ea8f29145e40148ff847b239d029e73387bd0e961e7c3d08f2501ce04fc0298095198a022c0918f1b014e1f5c23d8499092e3c7c79683a3084616346cd40a782463c6c09f80530f423c94073808b1cce1ef43aa87eb0ea61e6c18885031bba03bc04a8f29145e0f0c3c5811f239e00c401480ff08f6338c8ff9005062608ac4e98ec51da63bbc238846f02ee3cac89e80a6824704fc32b81228f1700444838ed304563cba32bc78f1cce11ec794813f00a61e8479280e7011608243de87510ede0c442818ddd01de00e43e1878b09463c7c02790750cae3cac23491ff200a08ac4e98ed31dde0b4c0ee85931b9a047a32bccc50ad205dc32b8d9a8f873ca404a8f2d0f860e742a683f91e551f0e37187091f7e20b23c7c13f00a61e8479280e70116082473387bd0ea61e6c2818ddd012a13ac375878f06411ef62818ddd125a3c523d0c7a10a0637740d788091e223c5433d8e67125a473c3de84971e521d543f584a31e3e0ef423d80950266338c2ac8f2b0ea21d140bb93571aad1ef609f867b1cce047c0148f2d03464ca46cd47a18cf6399c3c2c13f023e00a478c81bb0f0908a60dc8229127a1b2c1974785834202fc6cd467b827e424a17ac2611a4634cc17a46578186355a31fc3dd13a510de10e880e812b06f404a443382ce37721cdd20726c503060b48d56812b3a5c049c1af0736333461e87c51c42064c79693991e4a1e8404e80c100963a043c28cc10cf63cac62790b90f8606d43f38d570eca1da467f87bd235602b421984370c7e025404993fb0cae209233dc1af0736333433d81711aad19ee1cd8e21035e333461e81931e5a05bc6ee8e811e2a1f149cc8f250f420274060804b0f0a19ec79787e720ea1d440078355109d19ee1cd8e21035e333461e81931e5a05bc6ee80ed1e2a19ec9cc8f250fde1fdc7948a2f10da0b2416a8ed3240a00cc9c447f7829e159c38193aa8fdf19ec0d7839b187a333471081931e5a4e64792809d01821e1407692150e821d940da854b0abe3ca40a7870317d6514478f924f1e351f9e10887cd85063bba3e1c39b035e47c461e467b835e0e6c66687c50f863c440d7839b199a30f43e28e2103263cb49cc8f250f420274060805100961e148f88c4f1aae3cac0b784fd1bba19ec78a8bdb0ea21d1490d90751da60aa4955824925d91f1601c80371bba05b46ab47c3873638840c98f2d035e30f4666809d01821e149cc8f250f42012c74090b90f7f0a0c15447a1878e0eec1e08f291e3e3c6c3cbc49311450e6e1cd8f2d032e06346cd8e67035e1ab607d91350d590e6e1cd81af226a0dda3c8ccb5098234da2b4c56907aa16323c7c2d11e291e2e1e183bd1e363c7c1be9200873703ec73381891b3603cc6ee80ff01fa03ac01480310f163ca466280bf010601fc06e8f250abe0f1c091847b094a4c0c3a68f2b145e147c1cd8bd307391e2e458878a8183030405f478b82863cb40c690931ccd1e1609581311c42140c6ee477d996e4bb465045fb8ab23eb22fcc55f1e91137e2ab85551e8110762158fde873330fc1cc8717087a192426f841d1072))) (q (q (ReplayFast.packedGroup 6 0x24d4199891d0a2201544a0910f1096416c2104055926a0ccc48e88f900e610ac22f89350666247428881df00aa23e4039806f00ea13044b085ef088d015602b80550b923c244a741df88e20e04444893500e610ac4ad83f90c7a23e493288530866202c8b681df0b9a20144a74381926a0ccc48e851100e610ac361843303be253c238895b07f224cc31e865511f2214c414880b12c219ac2e6838088e310cc199807308f211c41fc838112c111e6199843300e617bc4b08471923a24d421588f91bc6117e29288e083bf015c02a81df0bc235020efc1df00e510ce49a8333123a14444a0910f1096416c47c8421a1aa238208fc12d023d0de625b85150c2a3eaa199c93500e601bc03a88e1088e1474199852d11923ec2199c3e90c9223843898051004e2afc2a3815302c6233c32f852f11ae21bc4a785890cb211c45f283590b9a22bc851864506a61b6c15c87a31a32205c21085b480e73f1c039895b00e60ccc45e805100a624d41bc816b1bea10b4470437980a2014c37989b718e20d74219433380e606f41bc88e080e73f1c199807308be223c08d90ff11a1117e02983611c710cce7e3807300ae0144013836108fd01ce1ac80730ec220642c1407380e6117c03a835915ba1b7c30287610cca1c4440c8435046e1b9c02b805100aa0a1c14985170666231c31c88cb11721754869433386b2014402a82870ec219943888819086a08dc56e86df0dce0a4c22f833306b622aa199c479066619642ab43338b120ccc1a9886b10ce1754a18886488f3228423c83070909155e336835b114d145e46a88d311b222cc431865506a619b2242c051004e015c0298b791c8511fe7bc841b1ee511e6028802700ae0154781841b1e090de6028805706f2009c0298c6d031e106c721411d8eae1dcc918811c88e3015402894928867008c01090da885f15149348546807f256c48e803f11f1108e32694288763197422f805100e60a8c1b0913087031934319433983023e0c0c242e5a8aa3daa171c5e10b890b4e23c88468583155c4e142af90ae4dba108c1b9165a104a03bc23506a601dc19c420b8cba14fa0f9c503030507c61a9896283b7076c51c8a5503e2283c87f836113fa28c408d835b0fa238e20edca5503e2283c87f836113fa28c40ac835b0236076c73b41f1a2a629520eec8210d1a21a47e1410b826e034424640e99d66374c73b40c1851602fa058c47f0936455a057c53d010902a62e684b5173d025e193891b02ce45f2038c2c105dd018e2c2858108b64cd2013cda1004e3654031816900e23674029836716c5018e0138d9500c6059c6c480971a8601c46ce80551b3202a416482e3015e365a054c5b100c7350c0138d9500e2367402a8d9900a6360401280731ae204a40548d9700c602c40f882af0492042c07440b180a6360402a8d991ae202a46cb80271b2a01c46ce802500e60b2400787510e8a03040f982490162042e066810a818335c40298d810592003c3a880551b3202a46cb80711b3a04a40138d9500ae36b408785a51b7608441df8bd90215018e6a180271b2a01c46ce806305920304129810b86d6024a031c0531b0201546cc80a91b2e018c15740c180ae36b46d480531b02350c007874b0ea21e7c3a2877d018219c46d940c180ae36b40298d81025203b42bc924f00ae36b41dc80711b3a01546cc80c10c2a36ec23d85b3070102a612a8b9680c736a40298d81025203b40138d9500e2367402b8dad004a01cc03a859300c6365c0f880a708da11ac6db8db326961c0c34f40a797e60432013c0571b5a014c6c0802500e604ac01380a71b2e07c415782490b2602a46a18e7d01d236a41bd874900ae36b46d483b90492014c6c0812b021e213a074c0571b5a01546cc810f0b4a36ec10883bf109d02a601380a71b2e01cc01280b903e1029e0298d810256015c6d680551b3200ec10580a91b5203a40858d71014e1d441fe88e31b61042e0298d8102da0b4a074c0551b32009c0298d811a8609545cb85b11ae102a602a8d990416014c6c0812b00ae36b408783b90152350c73e8255109d02a6054810b1ae102a602a8d99041600ec0298d810256015c6d680a70ea2238c0748db0804f015c6d680531b0202a46b880271cfa077462c40e9880203a20eec3fd080236a4074c8bf1b6d009e16480531b0202a46b8800f0ea21ed43a28741007204ac0d780571b5a01546cc8027021e34bc6dd81dd1b2e0b9439a92051b520dec82180551b32083404980711b3a015c6d6802500e607cc8ea82491a861df407486070e0636ca172c0571b5a009c1dc82e483bb0b240298d81015235c400787510ede00e409580571b5a01546cc810f04162ee447190751a8636c41dc83fd1b5102a616480711b3a01546cc82e31b2e02a40858d4304aa48245dc410b80a606bc72440a9835e39f40b6873e80e301540298d810b2a01c41d880a9021635c2054c0531b0202a40b9816d05a63652054cd43006e01c402b8dad004e108c054842f077e0ee46dd8da9240a4ce46cb859303b910be1d8805500a616546cc820f1b0204b4087877688470ec4038805500a616546c0812d02ce3624078811d0ebe1e6c8068422876310bc1d88d70885f0b242d84423833a024c1b48da685a7061c6c4407180a6360402b8dad00e201d423d8483090a36cc6dc8c6f05a5) (ReplayFast.packedGroup 6 0xb3478a84b5077e00dc21b879f0fc21334a3585dd0e5a032c1b58eaa886f0b3478a83bf006e35d42d985d10ba63bdc8dc831f84ea030c6d042cd877e00dc066821b0e6a1cb48dc87b10f3e0e4c2e88d7483fb3cd43b78d5d006e039c6778093019a086421b90751eda0ee41de8f591eca15e40a683790b3208ac77b8edb08de3b548eb85930592439c48b8f8b179e1b8c2c8400d820e439c79a82cd1c5e012c01c8eab026e33ac0c885db1eae09e49cc80931ec2034410c841b18220a0c77b84591eda50c41ef822b063e07f462d8795001a47cc6ae441b8602096e1418ef683a73cd4677820f0432087477b8f151eda4d1412d411f91463d6a078c12d0096085401d81d10ade059c0b98e711aba03c41ff811f0e6a3bdc67f81d30df10ffe67780cf01863d84163c58d1b41045e094804b03a201cc04981690426357423788f2802700ec1eb83ff1d56106c677804b058e052427386eb030e39c407a888d022e3cd4164801288bf27842ed42c79bda0f5c1ff8eab0256012c0e8841b19de10f40a7933509ce3db40ea86fd0e0221cc9b084130ea206440c3800f1eae39c41648343058d10f66f681d11e6a439c90d8b7c8837034c0658f6107fa35721ffc56f16350fb67b5839582ce067c738438f82d639c21c6d3771b410e2e1de83c31eb60df47ac41f5871607d41b58f34871703cc07a827504e62d8a0fac4471eca04ec18883c301d600a401881c70712089c6f6848128a607d42c9922f07290e0e06983bb27ae47c420d8da0866f2dfc90142ff86f60ee41c740f984a203e203ac22700e90b6e1ed8579163509662b8858c84af1b8437484e6845f1ad42714221838e4cf20e6c37d0b720fec99e85bd039a0e0c21a41fb8fca1a2a0eec22f03f5075e1ed921083a7088403a41c987ae111c9c489dd0456072422f8e3e82af04a401c804b077a2c120aac3ff01b5042637181b9064e136c38440ad9a92350c0c78d4c80f711ec08d905719aa36fc1678dbc802f005c28f8257087a164c27681bd0b0a446c03d8f7b263e0b6a03dc51f087a06f42c28cf50aee152200bc1dd0a2611342c986c909da300417f83371432237c46d815902ae05543208ac9228e26bc1aa907303ae01ec1f6885310a2212c1c6838b0ef61e2482d84f30c2e09643ce9035015a086c3a18739002e04240e9433783ba13b4600843e85ff07742768c01174a409a16dc43d0732180c19b425784ae077416d8b070c7645d4523869885b7451c32082db03ba0d240a9858713d226bc23c82fe8b0f054c289864104820d54839868310a6185c1f18c9b0ef61e74599871b05262cbc331835d14de0a3415993771fc21c9a17fc3e30a261a0c97383550fea27ac42a8b5d05fe276a23cc44d0b0e1764473898d0a2601ea17fc51f06ba06f41b98371053e0a8419683b101150b6e529863b0b26077436482db170e286216dc5331431095e0ee917504ae294c4bb82350c760cc42c986c90b0e291c289871f109628641f1871c84af45d40ee844d0b261b242c382b504ae27a441a89590c860d3c11a85130e3e01ec1f6872710b217ac4298851071a087439e877b0f121bb417f90351c220b6a12bc63b09ca07760ee859322ea095a0eec4790c92077223cca29228e29fc15989bd06aa11e403d86c70a220c445a9835d209511e65b28a29228e29fc15989bd06aa173c2ec8b6116ce3f44429885119361e247e7891f062211e22f5c2b506a21e1a272c5130cdd0c5e2988316848f091c0af84e48b93149c2968abc8b8b0c3c57445bb8a5a299a2c1c51324c50406290893e81ef03dc080817a804f009c74d8e990aa63a72169c54b05a5025e193809706e115ce0de8de5053e0a8403b85730b0516d62fb81ed2735166e53985b522ea201c4d986450b36213456645b58ec62d222d8c6230aae1e922cdcfc10d4a3fbc5a442118abe154c72d401b803608422c4c01b0b75160e00d87288607006c18144db8036136a1f0c01b07c115de00d86fe8ae7006c32d455780361a3a297c01b17d1145e00d85ea89e3006c5f344df803617c2260c01b125d0bde00d82f682bb006c0ae448580363b0a156c01b0559120600d8a8688ff006c5e1447980362a0a238c01b12a1117e00d9342888f006c305444380361cca21cc01b158110ce00d87188843006c54f439780360e5a122c01b0489107e00d8b6e83cf006c0f343b1803610e21c0c01b08850de600d92fe8667006c59640e38036038a160c01b261d09ae00d826a854b006c45240a580360292148c01b15e107ee00d8fb883bf006c55741a980362a2a0b2c01b0549022e00d877880ef006c2784075803625c2039c01b104500d600d803480af006c04540558036227a029c01b0e4901466658f20807f332c791402789be17e47a14025804a3df42af8f76804b155420f4023857201da010ce9505823a4200dc055004e06f40118021004a014402983610522442429c81650035009e028802700e601540d4856d0a4201d447c805700a610f4470803f0a6e2444638894d21da054c0b1818f119e390c5ab83a110de40244a741a9835201d602a80730af215c40fd891100ae014c03a859b1c8612047cf41a980a2014c379407580a2009c02a807300a615c42bc8e4b03523eb2037c5151f2d015602a807300de01d41d8844680ab24d40ef88f900aa0de4488405591f2)) (q (ReplayFast.packedGroup 6 0x15b47b08567078200f475584370a960044717812b009633bc6ae8181067203d40dc81910bb63d5c13c809302163cd416f8063248a3db4237821b109d03ce0088e2f1d5604e409f81e50f02052407780111c5e3aac095804b19de051c7b080d303ea1a6c351848f09c62f3c1db83d107be3d647ad8f6d0e0e00f41bd80f31db6085c82889ba83eb04fc0f2878119de07d479a85070dfa0b9a0faceab028e3d8409f81e50f0205240088e2f0256012c0fa822f0df6020c1eb83d11eda3d647ad821d007a0e0c2ed9115030107d60a38f61027e07943c08149002238bc755812b009633bc0fa84e3179e0f441ef8f591eb63db430e803d043a06e41c1833883eb3aac0a38f6101a604fc0f28781029203bc0088e2f0256012c677849309b2061c7ad8e71077605b46ae8339006e06e4246861d08be3c520a3c13f03ca1e04153814901de00447178eab025633bc1ed84e3045e123c0fb8f35028e052416481b905c2110c0498a4f01a2192a09fc14901de3aac677813f1ed215747b083db09c608bc275848f03ea07de28382e683eb0524755813f1ed215747b083db045e13ac0fa8d5d03020ce49cc81b908860b920fac0111c5e3aac0c6c16d0241051e9e980f5024104fe75580111c5e04e60b78121830e39c2079c507248903be0088e2f1d56064c7b540eb886e3aaa032c13901a633dc1538b9a8023004475580651ed651540c686ad1ce101ae3718ded1eca514c2348f6900d622148148fbf21f901ae7b58f5b08320fe47b040118a0606f40358f651bda04d40088f61078e01947b58553024211ec67187e319fe03ac738816926ee35749b18da081d73d946f6813508f63d841e38f6b0aa6338c3f18cff02a603ac0bb93571ab90046079867b1ce2048423d806b1eca04fc0328f6b02ea05dc6f68d5d026a03bc8a680fd07f23d64a29920304fa0f0c8ff87511e6a07d4177801128d60c4c052887917b2024a008c06b1eca03cc09f81751bda04d40bb89971aba19ec73880e7024211ec79a84c700223b6c0a38b3b076e0f741ea8f6d28a607fa0a3cf351eca087c113822b1dee024c7b6946b009a03341e5902e81e719ec03580650a0603ae6f68e711eca3dac7b4854d08d2478c3aa87ab09dd031e1068ef680d706f409f8cef0242126424d84911eb6013c33d8e7100d60f6c0738b3b04124534018802f005203ac07e80f300360bfc6f68f591a4a0ee418f8f350266068c1b48093018e4c340868edb08da087c2758f691dee2f4c0bb81f71aba09240a340c781260ee4027875120ea07f40638b6883473d5c0d1836e863f19ec73880651ed609f61b3827c83473d6c1168447190e337403a92a91e6a3db477b90e705f6337a035c0651ed6048424c8f5b1ec210641dd867b009e124424d847b027e33bc81c8503006203f46f6803903460da404980d505fe3d641d187c106ce3cd40fa813300d50bfe1eb93db17a613aa0d1c1a31ed509f60d28f5683473d5c0d28e70824304fc0d1812083f708ac87341a39c8239c40328f6b00524ca40d18da080cb22c403241f59e6a083c10c821d042a074c77b8f151eda3b6c0fa8f58814f04142568f5880cb11e40fd813f093e33bc05380651aba030c06780cd1b423d8478a886904fa15c40aa83690a1235dc2a24065814e0bfc0328f5a85ff07ec09f91f126d6368401880c9063d01960328f5903f60bfc79a847902ee05cc7388ded1eca3da409d874680cb07ec17f8f3508f2029c0bb81731ce237b40778f651ed211a40328f1523c61d543f5813f07fa3d846c680c9272236847b683d913c101966f6805900ca27446d08a4d2651029e7b281fb099a35740b981fb02ee3da46f6846908f239c46f680ef05fe3cd409d83931eb6013c1de873b043208540e98f151db63d6412e8593014d0e4e23c8e7101de07ec06f82ff1e6a04ec09f91f10726043c39d8209043a26947b644cd85fe3cd47b2813b08f239c40fd813f099a3d6c251936b264200c46f692011ec20cdc26dc8a328a5133623c8e71012200dc17f8f351eca13344a59350899b11e4738809105fe3cd40fd813f0432087428181d31e2a3db41fa80a51ec1131e104821d00ae0f747b642ff83f60d9c7ab82ff1b4211e40d08e7089030dac78a44798cf607ea1facf5928a62f5a17fc1fb265200a489a41fb83f6415c0fd93211d5639c40c494731b41074e79a821503a507ee755843708f6125c2518f651eb604e402783bd0a0637b401c84791e6a12046ae82ff021607ec78a83f51ed1074e0e98eda87eb37b47b283bd19de131ca2983f9080a0fd47b085bf04e23682263c1390c5a132a17fcf65077a013c7558cef1b92156c7b484c702aa36841fc93631eb2514c3a187b305fd131e7558f650ab63da46e48f351bda04e4677809305ca08645ec856927321d44a2992031ce1120628184971eca128c7ad8eab086e12042ad91f11ed236840b884c6890337b47b283bd1d5604e423d81fb1ed21204203945289031d3407781711ce111e623c91371ce111e65b58503226e05ea21bc0cb018a2da46ae4393878e0e2c18fd2011ec10b966d08eab1e6a06242ed82e51ce203ec9848f651d56024c01b821901a22ff47ad894b10f90b3609784831eb23db41df803700960b3478a8437072617043d787b70f3e35d42d985d71dee0c7c035443780963db47ac8483025e) (ReplayFast.packedGroup 6 0x3da41fc8f61078e101c6ae812919c605ac3f193651ce1019600980470092514c7b28ded08d23da41fc8f61080e0f341be801119de3aac28f839d0a3a05ec03288a31f7e4c642ed806b01ee151404e849d11f63402024c0471eca004471780131bda03b40948cef0e9a04341e383c307960ef41c5874b1ec23d647b68f5b07f61d5c2dc8c11039a3bdc18383011eae3cd414085570bb5003e0238f65002238bc0098ded01da04a4025847b09063d6c03a810d0ea2003c97e80ee801f004471780131bda03b40948075021a1d543f580471eca120c7ad847b19de01a426886eb00923aac0078f3528d6086410783d31e2a3bdc80b881104da189a007c209001e3db410d8480801f052c0088e2f002637b4076812907a60eb4160800e80fb0c5479a836b0126083410d82131dee3db41108eda80eb011c7b280111c5e120c7ad847b0026136a024c1af002238bc2ed8191018e3d5a023c00d00923aac21b854b002238bc0098ded025200e402585db03223d5c13c809300e642e40248eab002238bc0c38e71008e3d840c98f6b07760f047ad87971eb101ce106825a80c705a46ae4049837a0032007cda107363572006c00d00c63d840088e2f002637b407681290096003c0248e71033606746d08f5706d20d9c14180931e6a3bdc15480d506021cec08686a9076e02443a84049801e05a46ae80111c5e004c6f680ed025200341cd838c801f00340318f610022176c0088e2f002637b475580d301da04a4025810d0ea21d040c887830eca3d5c0da82790506024c77b820d0f9e10c414b400d80c60044717801300923aac2ed8187032606447388f6b1eae01cc7f280d7092606147ad807f04f2024c7558f61002238bc0098ded025200e402580c708b2238c7b687510eba1fdc006800e80e700447178eab0bb6061c88a8e70809305340318f61002637b40538f6908da3d641eb8b1b09d601cc02480d503523c52039c3d7029a0044a1e80d900ae015448a4049802637b40538f6908da3d641eb8b1b08f6053427580631ec2004471780ed025200e49aa8f5b07760124608807d0eba01cc0e9404980c63d849aa8f5b0776004c6f680a71ed211b47ac83d7029a08bc27580111c5e037c0b48d5d00923b6c08b843c80930eec1eb80111c5e004c6f681290072012c03a809300923d5c17e84591e6a1c0c7b6404986ce004471780131bda04a479a81d3083601246d040df829a004c0088e2f1ce2060c0cd80df058201540d18da108363cd2053c0631ec2004471780131bda04a401c804b02d605dc7388d5d033e066c0ce80cf1ed636847ab935506d20d9c7ad80931e6a0eec10c9075014e1d7423d841b182101ce0088e2f002637b40948039009601cc38180931eda03541e48e0881230b240088e2f002637b4094803900963cd487380750126035410c907526be0f247ac81c91ed9018e1ed80631ce200447178cef028d018e02381691aba018c1ed80e7029a015c10480111c5e004c6f6812900724ddc6d0943d0186069c9b184931eae1d0c7ad83670e9e488c00781fb1ed9018e16d8047a732018a009c0130302004c0238f6101ce00447178153033e066c0ce8f6b1b423d5c2b88122808f011c2158091002605d407a856f02e62f3c2064047802605d40858f65078e35740678f69085636340c68e71265a1d0c81f80111c5e3d940978013037a07946718467008e3d62063c2790506031c04940918026059c0088e2f1ce207dc73881391eb202447b283c3002238bc097847b002604fc2a5856b1ed2119c265810b0fc6357467f8120827f04fc73840f580260604078cf6b0022067c717409182723d6407883d11eb60dec1ef8f6d07b63d8426c83b70026059c738847b02e63574048932f0e861eb43d983a507222eac1518f7081e3004c0b38e7102723d6401e847b002238bc0258cef02e635740cf8f6b0ade162c07a83ff1e6a03c4996812d1db61d0c39c80750432024a09cc013002238bc09c81671ce207d42b781f7833e3daa0faccef002604e41eb81751ed2059c0a280111c5e3e2c22a822f07da05cc24781f500620dfc9e9850903720b8430e844704c211bc93041f582e60f5c0ba93db178a1b2c5ee93610b220de41f5801a8273004409c8f6b00260e54717418d82ce004a0c0c1671ce104fe00980111c5e054c0cd819d1b4204fc7ab414783360b1a09cc01302ce39c40858d5d006e00447178f65025e012c0cd819d1b423d5c09c81470ae204847b082790e86033c1418093018e1ce20a3c013027f0364091c17510be048a09cccef076e0f1c12c8f60824302442b8932f1ec1047e0b48e70821705cc00940f587860ee47b284931eb503ce9cc812081df228c7ac40638022176a009c0111c5e3aac0098120808f3d940088e2f08f6120c08f401380263d940088e2f1d5604ac02580f502de3da42ad816d1aba00dc06581910bb63d5c9cc82791ec2024c1e3810b1e6a491476d846f1835004e75580111c5e04840318f5907ae03bc079856d1ec23aac21b856702920044717812b009633bc0b680f51026357419c8037059204e444684e71e6a074c37580131d5a095c93b8f6d1fea0f2477b87370f36011a009c3d70292139c0dc80111c5e33bc30e82e123f23b6c7ad83bb002504e607780f50022125429b850f16f6176a031ceab002238bc0c680ef01e6)))) (q (q (q (ReplayFast.packedGroup 6 0x2aa20a5c147154e2aac32e814b15224a043518574829729dc289853109721b540a38aa7155619745348067280a118c5524147955644240a38a9b1556052c25a80850a7a2a44534842d0a4a29da0a5caab06c2051c54d8aab0cce4244552814b155217f42ea8faf097a054e87f8a8482971d8c555414795560d840a38a91155614ec3508a690c7a24fc53b41478c262aaa09fc4d5085104e673d8eba825f02240408be100ae10e46644123822a015a090c3250646015a075c16701d5047e79e8408822f10cc33f40e9832a03a2088c21b041a3c32086c6671151042e121828b050a0a3200bcb99002e2ed2082c249255503d68f8828681e7020435740f1846e099c30f82f481df40cc5e540ed8dc23fd2075c16f02b9039633d85030309037e532859a804b009475786911d61035e7c7846924e5035606a80cd1ac9034e05682530125011611a83530a4e05647f88045067e1fd43448855126d033e0ac8527238e3fc4425905b0089031e28c81e08187046c725929306e9029e09a868a814b0d94391409d8d7a05f204ac21f0ce5024632e844e80fb15c467e406d810601b2008c01106dd01d64e5828680e300a425040478b2a3672008c37100130dac02381b900c6243c0db919d0536004400481bd01ca01f404880750a22105c038816702c2321c17582ef17a2015c15f91a310fe0e5a038c07101ca0da45b1885f27523fba03ac09106d6011c031890f233a01c4072836900ea3bc47f7911710be4ea2048c36b008e01c40ba82ef0d4a3fba03eca5b06a6260a03acf851de2393c5bd8efe808f0a6c0388011001206f41b5836900fa01948a891bf05ba4e9c0b3816902d601d4288804680cb01941aa835112f101f64c1835513ed01d64fa8355130101ce1d384ae808f011c6b58ee704aa258a038c071228e01c48ce8011001206f41b58073001227fa039c35513060d2483d816702d62604288804680e30044004829b0386297a035c511047501960f889ec8093145456b40479bf20b447a640098012140c0b3836b06d2011c13a8b62808f33a46d14009801206dc0d4829f00e601c4072836b06d2004479c813305a2019402381db00c638e40248bdb05e21d4c2f2879b1f12087419040479e7233e42fa86cb008e02c41eb823d009219cc2d7406580e60dac1b48011053e0a6c00484e1012a0192004c1b703520a7c039807101ca0dac1b4807d00d60f5c11e847100223ce47bc8f6f1ee604cc18a82d1009e00242368f8502d605dc73b81051ac10026088800900e901f60db829f00e601c40de80e506d60da422380a503ba26940088f39197a3dfc7bc8f6f1ee60c541688de30cc2044403acd610ea205dc3da88911f0901965e884e100ca076a039c00f00ea0dac0398063012101ce14d807500e20dac03e82d51dae01cc9d38ef3005e0c1c8a68e26812b0a6c1b58763148e3f0414c869d0d4a111c383407d86d601f4048ce27060e3bcc13a81a71b3901d6038836b06d20bf414d800f05a201f403a891b22a20d248a993a702d225dc70d82551a9101d61b58071001e0b4403e82a305fa06f403a90ff0ec63fbc35282ef03b60d6c5048a0d140a021483e407586d601c400782d100fa0a6c14f82fd037a261403a82ef05d613840e5835b01221a9414f836b06d2383413b8207179206dc1da82d31c95024614d800f00e20b4403a829f06d6138417582ef039601f417e83691c1a081c0db81a90752179404a407d8cf6473c031834921fe01d61ad8a1080e301c403a836b05f6379a038cdd706d237bc038867b1b8a068413a8d7080eb0da46f7407385364aaa038c3691bde370c1b58770802727540094049809238e2035cf391efe1bbc7c440658a0213ea031c50300e24532024c3011df9011e2fa870c80273be44ea8e3306023cda007c00f01d6004600780111c5e004c6d080c30336047c6ae4013a6ee47c4007801319de35740c180cf019a3d840aa8f14801f011c00780631b1a37240248da1002238bc0cd838e80c7012400885db00ca01246d080111c5e004c6f680ed025204340cd87511ce21d149b1806280cb011c7b280131bda514c23483f91ed10126007854b008e3d946778049076e0f1c2c68f608093003c02380491eb601947b08dc901b2011c7b280111c5e120c0098ded265247c40468d5d07ea01ac039820903a6052c02b407380724e7c9a8406b802238bc0098ded01da04a401c804b07b23db422c8f1506d609e413a81d316263d5a032c0471eca0044717854b002633bc8f8858d1aba0f541ee9453059901260078047002238bc0248eab01e63722024c00f0a9633bc06c91f126ee4ca442f8d5d1ce2027c02483cf0b190126007804719de3d846c680490c12101421a4049808e004471780131bda04a4a298336801f011c7b280651eb6004c6f6800f009211a47b480111c5e01ac75585db03223d5c13c809300e6055c28f8de280d7011c7b280131bda003c02484691ed20e3c0328f5b008e3d940098ded001e01242348f6928a6004471780f10ad6378c0ab819d03a60d9c7ab4065808e3d940098ded001e01242348f6928a6004471783f9080e3d846ae83c700ca01ac2b58f6b033e39c403a874326c60e3203ac0471eca004471780131bda04a401c875b207e4e7c608807d099d01ae00780111c5e004c6f680471eca0194024945308d2) (ReplayFast.packedGroup 6 0x240f98367050e06ec11e8aef028a30ba0f9c2310376030a0ead02903aa12ca0f8d17502ba27aa0f1cd79082907860dc82a31ee237940a6822f060507160db81bb00ad065619380108307060c353418d8896166a0bec96f001d042e342916e807f083c01f40e981d22b840ae89c681d3454c5c2408386c2006600c910721221c4415180830b4e07842b8810b269a0dd430d802b255d02ee4cc819d1c45006656e81cd0da2441c28f85390a4219949d990910a7603a40be8085017606342cd83af100e19d42258195038a2a5c5c982b9003107162cd93731525065631c937315d5063631e818d032a2b542058ac6832b18e431e85d5038a27042058194831b056473b8e8306b6144c53c8a7d14c21db4538417d8da206b405e9169031a078c12f817d1679078e31c8ac515be1a4c56940838cca424404180891a2a344a0f0c6652766424433e8d030cfe089430d41dd8012024a074c53b037a03a20e9d137145644d2074c2ed01d10736352943483973ce49498e388387144428a859a8383020414f93fe833f104c2d08a6b0b5d066e5908b8b0a662c9a0a2c0e30022051426c8054828b05d40b98f8b0819038e0de80e282033a14728819b1b71038e0a2817302ea32ac27140458a220112063c11709d101a603482d1187213243dc404995c6031c0248af715ae144c08040c781c62b5c6f180c681c72b8c0718101888a2bb2071cac90d6e24cc425905b28022b5a063cae30d6e038c0638aec81c72b2435b8513134d031e222851d0d9e2bdc29082011591030e1ef814f00ad02461628034803f070c06181c903b6097c4f980c70696067c00f865d020204c40e0947b12ca038c17c80908383070c06181c903b6097c4f980c70696145436a887510e21adc42888550fa61fec3988bb704961aec1e2821d0a2a07046234101852a27ba063c1db0386030c12f89ef039227cc29a81db0386030c12f89ef033e007c0e489f3018e04045038ae70a721b944fc83b320cd040625c843f0a26019c098917f13f1031e0ed819f03860724061825f13e612e47d6851f0a723eac2898a06803f070c0ed81c90186097c4f984b9033e27ec042863d003e27dc4f78535127e3eb429c8a06803f007c4f740c38392070c0ed8a0501862834063834b003e2802063c0c3141a18f40ed819f039202140e18a05097227b4478857f085228040808a068187072450280c30a6a2802061c1db018628244f681c9140a046c0e1942b0fb2076c0cf81c3213a031c50340c393da0724502811b0386076c25c86d7033e152c295851509621ff40d780c28393070c0ed819f0d6e1b9c0e4839d1bc6072c28a81d3141a0734290906c839b072c50081cb03b61adc0e4839d0386378c28a81d3141a067c0e686410c8a282c4b29469140e149421582ab0c8d07360e581db0d6e07241ce81c31bc614540e98a0d033e24fc0e641d38b7628020e5c1db038607246f1839d0d6e097c28a81cb13f616ec4f741cb83b6067c0e581cda8d2281a0e5c1c9073a070c0ed825f0a2a378c0ac8527019e24c417481f10ffe18f405c856113f62e4421582ab0c4507260ed910d033d070e0ed819f03860724886839c8393076c0cf81c30dce46940ed819f03861b9c35b853d140e284c2138b1f1449070e0ed89f10dae280c0cf86b71436046c0be859b03860e7425886951225070e35b89f114061b5c0be86130b35067e50889ff04be28a2063c0c7041502ee9cc93770b0901be05d806f1306070c4c48399033e26344be8513060a26020e1c98d0ec6262c4c6897b03860b2c4c341c3833e25fc9b9897c833f02ec0378983088a2604289897c8177263403789830176184c4c040bb817626244bd915312f2056427b87f3102e01bc4c191af12fe0d8484884f5130d02ee0378983037a18f42bf898112f619941b0910d212225fc05d898680df263403786e703862c7c4c4406f80de070c4c4406f83922604037819e839319744bf85110a4625ec0cf83e3097a25f403389870dca1eea037c97b12fe14a40e4851d00dd072632e897f0dca0724098897d290634820e4c6e5041619744bf85e105c625f4136848707ce200420e406f92fe067c32484bd0dd6152c4c3882f074225f4258806e838725ec332876313161adc213898120d225fc00f897c8347197c21982ad0cf104b609681a31aaa093c6a741a384aa094c768412d9db23c4c1288d5a80a33ec42fd8fa6807f012c0968c3a8043008401f855500a10686295852716d9067e2ff898a830f0ad41a78235030e49e20ccc3d92719065658c8b0b1576097c531418d8dbe19da06bc0d71f1e3fb47c6410b8c4a042c9a640678db2019a0c3c19d067d00668e5801881cb03940f94119877204620c1c18303c63b1a0c1c1ab033238520c0c3dd01ce015a0bec2b906b611447f3831708a252720bdc1ad1372267412f898882af243c0f3415388060fcc138414b802a1cb201fc03f1d29044e089817a825304a422c414795a628941a789b88217197c08541319556054c55581570296152c23d8147154e226c44e8a77096e112c28a86c10bfe2aa425886d51a52024400e8e4d2342159442888550fa61fec47e8731176e11d437a8fdf0ac60f04098821d15f1024636a84b708ee024421585cd1fbe21142cb415d86a6003a0abc14b0a5229a20a5ca9b028e2a9c555814b0bfe)) (q (ReplayFast.packedGroup 6 0xdc6d9802916be00b462c4037828602c48ab89c50d960722018c02f274d00a601c810f181236ec2d28da9078611ac65a400b8536002c004802717ea003c1b282a105460d7413d826f04e609e4018803b006e00a46a68e8f1b2a019410782c906364e3c3ca403796be2fd40c78d43008e366401b8065041e0b2418d8ab7007e1e4c2a58773023a4004101839f1b5900ee5af810f17ea38546c08d491896387c10786f3110e00ec2a5856d036a392c3b492fd07e238f201dcc4b2002390c1f883b91c7900c6004800b04f22d7c08782730542009c5fa8001044e0d940188d811a92387c7238037041e220c1db83c707920f0402b8e4b181e38f40a485a50be500c6004800b04f22d7c087827306ba0a8c150802717ea0004113800f06ca00c40148d4d1d1e36540328037191a083c1648bdb0eee372c1db81228063043c0c78d43008e36646d88037017a019410782c90eee10c455b400b804e003c1b2803104f609bc13982790016011c01d818f018a00246258e4718e205c40b68e4f07ee370c2ae82d112ae1ee201dc18f18961192018c00906ca00a4005c001001e0d94004835d04f609bc13c8065121e1bcc638817102da4f3412e864d001500a61398e5280030024000836500520bac7db80310a06394a018c02900020024007836505d63a2c7db8e8f004e085416780310636140c5fa4031837e49243c94029801e0a6c1b0835d148d000614d800106ba0d84026400180760d9417580310052009c007800904f201040d4850302da0edc000403b86ca51e2000c10f042a00ec09b8735000202b2026ca47001d010613c836500120bac2818c70806309e40048b5f18b20314016cc0704f609bc23240018ed633fc1678255000202aa014c027001e0d941398ecb009a0a8c13c80291b2e063c0188e1b010e04f40a18dd5005a3b9401c82d101f6415c0cb8c091dd23bac2528bfd0b9640747fd402d805a365a018c18f1c36424c016c1891cc100a606282791b2d009e1b280091d3e00c401382791b3a0624734931106ca3d2c0048e9f0052009c018802d1ab209e46ce8171018a3d342ad81b50ece40fc07d90570a062ff423d8de71e7e0ef4053402d86ca33640048e9f06c200b42a58031004e22c44ef8f4b0ab63d340aa8d9d0312252473440279d3e3d3c0cb8026806309e40ec402d86ca002474f80cb005206d43b28cff04f24d8c6ce40298082140c71d402784f23672012c6df15b900865748ac515a610fc57d4007812e1b8c1a4815f22a200440ad81df0656026402a80730069000e016828304ea47c4485800300ba0c740038f171abe463c7aa4007921600b41418025000e453402c40079216140c016828304fe009402f84b504ea47c40018031005e00a407d80fd01fe02fc994834d01020374103857d027248f437489850042157c01384a91a96001c41b801b0209009602f84b5005a09d48f8890b00b6017489b8141226a4a4c2818031005e00a407e827f05064abc05f9329069a48f437480dd08ae15f409c933b004a2614010855f0422352c72e809b15b500960178cf31e2e357c73a8eb1004a01c407c82291db9017e02f802d04ea47c4485800300ba013c03f83631e4e359c04688271dc50236485804f00ba000c01691f104ea017c03f83631e4e359c95582490efd01fe78e8d630efe092412892ab1dbd017e016827523e2242c02781b900be34240588f9880bf242c001805d06c63c9c6b3918f1ec5016613a836c805b013c0268f0123e2016402f9329005a027c05080090c360a2492c8609051e103a02fc04d1d1a016477d805f009a47c46a9800300ba445c776877f04a63bd202fc18b1cc5016602682791dda47c46a9890b00b2398c88a807f2125016602e8b7504a6013477a400780b2016c02f8d4b1d2a0d140038e8881133a7c75f8c091d9101b60668c18801b00340258010801b06f4025808d1afe003403683df146a44f42a0406d837a2c6a006cd7f000a17fc36f81bd029a1c8427187c907ae078a002c0e3037635fc044808d06ba06f4004804b029a003400281770fae0b6c58d826b018e0f5c51a85050a86118403680b90bda051a002c1bd001a00240498d7f0dd60234071804b05b62c6c1db83df07ae34940028f451ea239a46ac821b0cd2026a002c09301aa086405d82d102660c843ca87990e8241d400292d88177024c6e28ddb0136351a04ac99306a225aa046c16b037a05a46558b1a8113012c0a685891655012e0de814d00960f6c073805522c6015a036c54308c23a1a025c08901c600240f983670096424456e86a50dbe48a469e8d7b07ae344c617808c809702242588327001a053400481f306ce012c143861b01b20cac02b811f07ae03d44408a46809702248e786fd0e020534004809301c607cc33f83670622088c07781bb00ae08f403680951a1e0f5c6e880bb1fa6012a077c22322a20d249bb80ee8097072c7bc8f891bde012c09440bb9466388c0d580bb1d0e040c5fb8412811b03d41794089837602340a6809901120cac275409989e235ca046c1f3029a002433f8367064e0c8c8ce8093028a036402b823d07ae2bbc0fa81110c3607dc07a888105e61f1c35882bf013202fc237808d02f61dfc6b740f58c3608fc07a826712aa00ac99441f782ea05cc65541f59a1e30bc7fa88e902ea32aa0a2c323029a) (ReplayFast.packedGroup 6 0x5a421688a3010a454c215802500c2024c6e08559168500960078cd1004a27341b3896700ca038403d8d5113450166044842b245a00b489e8167010a454c1ce8cd102f900b628e842b245a0224042872b073a454c02380118c02003a005c35d000f0d240038011226e445c05240078016001c1a4914706e605a46b08093001e094c0b1816b24c23e12005c02d1fd5001e1208359000e074c008400780160d64003802d8012011c02c851f00590166004804700b20a7c8ce82410e2a35cc28f8585021e054c0c2405986920a848ce816f098200b46c3400780160a7c004919d06b2454c0088fc106924544352816302be001c6b9806901e5001e1a4816300120a848a98007222e042a005c12506b201641b9915106920904094905d233a06ec08f92ab06924544120811700163f04352869d02f20894387800d018207040ea81e280b30d6402c81bb023e04bc1118010825f45441a4824102534ddc16b4059a2a20d248ce824100b104961ac91531fd610ba02cc36d00b232e488a40f38a86060a02cc36d00b20b5a06ed3c320f62b5a017c1bd088a146c017841f005602fc06e8580805f1bcc20f802f0249028607c807281130d8407c808900220dcc050836b01e5048e35b864e823b04d419b411b87ca2fb2085c4610a86042c18c41178cf628ac8a6410f9fd6043c00840178dae0acc59b80171079043e0e980a4821722d43664109a4c621443e98472820b2bdc551848913b5040e6ed807281ff0f742c640fd822a0ec207dc6c116ba1f5468d40a981523b82077c0ef01f6466202fc45b0a85002e02f800a80c3199c03040fb83c2002a07cc2a3001503d60d1800a81e716c400540f1822e002a077c1090015039e2ff800a81cb1c5c00540e38b6e002a06dc399001501f6333807c81b3199c64540d5a0b2002a067c4df0015032e227800a8193188400540c7890a002a062c2ad0015030e836800a8183199c3e440bd88fe002a05dc5e9001502c6419800a815731fc00540a78842002a051c8210015028629f800a813f0e04005409ba78a002a04cc667241d025e4af800a812320ac005408d8cce4002045c65f0015022632e800a810f192400540818882002a03fc43b001501de33e800a80e719fc005407195ca3e52034c5450955017e12382a306e600440dd81b708fe012c2d88291022e41847d28fc9070e017a030c59d0331017e161809080bb47c4078404182b2010202dc511019d016611680f280a708c40614003800618aa020cff1067a183c19d403f833e3392010c0db0181002e007802106a6002c8b3402180160084569800b286e28941aa9147137100860058b64802f1cbc08588308017008455a80210d82002c00b851513ae49d2018c4bb084a06bc01f400b804200c40058b990042451c4f4864508162cca005c00b00632c1c010c0210ec606b2010c0530082512402c8031002e152c6f185150d822ba484e87ff0ac210ac5628021081609a432686450712267405c85c322e5016601880170a4e1714029c25f0179010600b80410a5614b458b4041806202f400b854b1bc6145436086d704be23144618adf04c6046c3ec87db0f961ff43978801107606c40d991c7234215849ea824b166e2fc43d483568063005c2a5803120be0adc15285408063073419880170a9600c405e91a506be073402980170a96378c28a86c10a7a010451b8b37107a451c39791c48083005c0308a170816451c3228972807306f402340178072005a01fc311008d00e60418038802f010401f8b99002e2e0c360919d160e28fc05e4041807e2e64529803b160e144c00b93d11706112c36080bd0dba0acc19a9182807f002c01c803f0ae618a201fcb0714a63f4c15a9284807705642728351056a183c306833f0f4e117200bc05900b601042268513007206f422280bd00761b0401f94010fe21fd442a801714a646048398bbb13d21dd48cd862880b700e40de803b027e18a45298a4b00b6147c2be805d0a0603940bf913707fa367a02ed1db1f81016e01c81bd027e00ec31484d709a60f8202cc041007200ec4208629228e27a4322840b007d011e1bb80010021010601c844500762e6201fcb330077443401cc39d0ec62eb201bc12f030100c6187819a805b0cb4116800100120a8489281a9011601dc34e86a507ba1c1200cc0190a8100a600a800e804f055c2704015873a26c41a982d280170a940b182b70489000613c8029021e00040058273004e003c1b280090536140c0168205002a320c6578c251a5a0314107803a805b050c81c89c500610056000822706ca0a6c005850303f2164c151802904e6009c004802d1b96375c6fb8189032e083c6e28dfb2126415c25184a5010e11ec6f985cb077a40743028dfd0b661bbc00a881d0bbd00b6004800b0a06009c102802905460a6c13d826f005a0004113836503f20d740878273007200dc75f8f070312065c1078e7f1f5a424c82b84a3094a021c23d8f9b0b9640743028faf077e052a01bc00f05a200e42818205021e302401b803b041e39941f78f0d20ae12942cf85a3014500ee168803b00d2131425f864a807700e43c890b8806f00e41028e8f0112083c2d28eb5145a0f0c65a402d818a03245af84651d7900a6000800b04e6089c013800f06ca00246ca8c070536366409b820f06ba140c0fc8d7105a2))) (q (q (ReplayFast.packedGroup 6 0x2942ad808f07fa05b403480d70b5a0bdc245408f9b2a024c7ea80ad01a63a2c04782130efd026602880110fda043419740518036011a027c51d002a1f742a8401b8a3a004406080bf02ce03641ea80d7001e013c83d80da80230054071842d00160044916800f00d60d4c02540118022002c071916101420024743800f003602e4328826704c202642e1401b80123a1c0db8015085a039c00d93ab00a1006e0bb816b02ea4eac6b68e851bf63eb46f1811c80230054071842d002214748b080a122ea002c1a38ea3229611ec007804700a6039c0a792cb1f6a51447cf85d90baa04647c84011802a038c216854f0e564584057802509fe1254389907b245a0fa40b0800f008e004400d85e72265039e4d68353158d038e00a80e30a3a02fc07480e70a9d03a628e81b7037600249bb81690126003c6d8840d1aca023c4d58f050b323ea410d918e81cf009468f80150e56125c636804723e2061422a840c81c745840508fa681c3145401440058a9603e4002832d01e201cc99f81bb0e55003600680ec800b003400240df801a509a06ec00d01b9036e00682ba81ab00340f84049801a0122068c00d0d65031600680ea818700343ef40bf801a2afa05ec00d068102d60068974815f00346be40a7801a3f5a050c00d180102760068686812b00345234089801a4f0a042c00d133d020e0068a7e810300344ff407d801a2ac203cc00d15c501de0068a6e80e30034597406b801a2b22033c00d161101960068a8c80bf003452f405d801a2bb202dc00d1531015e0068a1080ab00344bb404d801a27aa025c00d135d010600689c8807700344f24037801a2bf2018c00d16b500b600689bc8053003456b4021810e022c06280f5010201da00fc00d011603e4043802d0162020403f8121121e011c8a681b7030200dc31f829d0d5600840ba81671afa040200ac00d002a002c57b4015801a007c5c781e5001a005436280290a26275ca434029801a2a8a00fd175001a005400f833103ca1b140824025801a151a00fd07b001a2bda00ac0150739005e15983130dae1e243c6809d05b20c2c03c8308802b005400b91750016003452189db01c62bdc00f927921160aba00fc00d1309005e0068ba2802b00345d1801503ca1b04006800b0209005619381ef0fd207ac17585f5022a015c0b280b4801b0034041801501ce0e7200ac00d01ce454c0068089002a005c5918b11158e29b427c86d11fdd005e00a800d011200a400a8017003e0114012806f04be2682012c00d014d007e55c8a57001a022455e86d7001a02242e48030802f005400680890386020c4018041003e00ec0128ab914ae378c2268016804b0054020801f004a00ee588803b158d010600a800d011200a633a859a804b0d4402d4015a1fe005200cc08700ed005600680890386020c00a80e900322bac16980670c721b942a080c28033003404480150342020c2a080e9001a02240e180191006076c1a882b5018603543688359008206347f44019801a020c2588018802b003404184b1011200542a0804b00333eb40538028802b003404184b101121504025801505a63eb200ac00d010612c40448fad003e0d4400a400d801a003a00ac39d101a016c169400da21200341b090ff003100361b0800d0a7a0c3413280af0c2600948a9804d0376002402a801500ba1fb406c807d00be0f7431a857b02d2059c6178f0703ba36cc4d58d6880bf184c38880bf0cca03fc2bd812680bb3dd405e80e080ab184c916804f8a1a0362026c00d0c2614f4186839d04ca02bc8a99175002a046c11c84fd27321caa025c52b0a4e14b458a400d80ba43fc0064011931e259a006d153001a0194008847d0d2d00fe035896e8023454c041896e801b02541aa83531409001e0068047000e053c008803f07b6036c271403f800e4cd40504011800e053c99a93a30141001e0088ea3029e00440eb808500964cd437e8701007e1c541198007000236147118c3103260d0c0b18e870ace017a01fc0110a3e0c9c19587010dfa053c00881d700964cd451183d7009a147405c86510b8618c407b840f25420e1401f404d864e02140264011810a0044193800b009e288c65580b90099013e193804b00aa02dc19c4011829e4e8c27383d719564f7c0278011010a01c40f88b088023013c0a793a309ce0f5c1d582bd0c5e0042038c0b9266a053c27383d722da381c25384b1010a0c4425a812300e20ed42e386a50d461b449c986f505e620f40b6872f15863b3406f8583057501c609186d317621bd4421883d0e5e3b3415d81e90d6628f431c865511ed013e0a78d8709cd004699a8dc11bb2012c6c2814f081a02dc008854b0aba12c43eb8d1f0dfa1c04193823d046616447ca8e23117e040a008c0b7248e4cd401e804b1b0a053c0088055094e139c1db809300e2034402792931c4604ac85c81110426086c9c98eea80ab137402a40118962288c65580b900160042076c9db0a2a26f2070ce4520ae473c18e8e791d7206246d740bd832206740d38eb91cf24ddc6d7405d8cca0d8414d805d2359001607c8de5032a03bc05e8005227101ee043841080d30f7475b40618fda060202cc0590a2e08947fa81cf1c05016638580ed1f6500b604380a2804b5124285808908560fa4916851d227a00b40b48411081a108c004805902ce) (ReplayFast.packedGroup 5 0x36c0214011800615cc00a800b22ea00440168029008a166c06e8022802306e4001832700260a8414f84f1173e1734149800b22ea1b0482386530caa004400b85e3089214ba00bc6390076122403e401185420a7c00881b900060c9c2788b9f00b2081c08a85e309c10046019802b0021004e0018573002a002c009835900462d74429880b0d82005c012806b0006002c009835900461b042b9801516ba214c4058017004a45d403b8489009500960018573002a0c9c0dc80a90b75005e005801306b2008c0018573002a005c083801a804745d40168083004600a200dd17501f61b0402080790912019200bc003000e3342009c003064e06e4005917506da005c031801305d63f6c35282bf0036001c38583290c2217d40e2401ba2ea002c001832706da005c03180130c3606ec0db80750035004e0ba81670026017c03783531cda3d4c0ce8e2a8037000c19381b91fb61ac400d8b9f0652269445b401b80063f6c158832705d607442b98015001645d425a84f10b6a006c35f86f70b76173c038401b803a00c40989083006d005e001832706da06ec0db81b9002e006c175821f09e2016200dc003064e0db40db81bb002e06e400591750c7a041c0b9817500360e242cc8b9f096a13c4084821f005a00a4044812c8037000c19385730372103406080d907ba2e7a00bc003064e06e400380588023000c193890f066600d40e38e028007002c00d8011017a000c0de806700be037c014851f004e017401280490f9612e441d86b90dea1bc401b83110b9a243c00b4027803600a431e840b0169009601785212382012200dd1750662034400740119006002c008802500ad00468ba800b013a000c00d8803012a1a04428884b0fb61fec7f18011004e017c59b802909720122008c7fb010a029c037825f0021009e93c9177046a061c8a081a52352016c22280652856020a012c081091245d402a401b81aa019a00bc64d0372079c2d580b319b607b407e818480234a2435e801680070054008810d0036458405080250376002400580d9018201840468093076e0f547d68fb500063e7c7c8821b06f6009c0078367007a35b48f88169194d00f6066825300da213c3a184c30f6621ea013c0d907aa3e4401e8009012604340308fb5043606ec0468f9f000603047d683b71e9e04ec0138d6d019a013c4728e8502ce16a2013c10d00c21fb40bb80b902e602cc7d8800f004e00fa027c0cd1661009602380110fda0434197801b014245847638011021a00543ee8551080218dc5c081132269006e00880150e26147405f83e902c24e6400d804f004a1f7402880990372163c007944311ba)) (q (ReplayFast.packedGroup 3 0x7c00140058002022c00081b7000a032c04d8181045602e40484005800206ec0db800501f200540038087018e02c405d80cf003a00ec026824d0059001e0008018800b0004003832b065a03e400281bb018e03c2002c001002a001c196832b0012031c00240098002001c195832d01f21474063916100e61c0c0044007808e06dc0034009800200540638346800f00040458087004201fc04b4001801645d40008003812a003a000c00b22ea000c2b98015000203840ae800c8003000c193800b22ea004c0008009053e00440038265002e3f6c270815126fa17d40d4401784ca000c0038573002a45d408380c50036) (q (ReplayFast.packedGroup 2 0x40de8005000e053c05540078006147c001800101f20014118809f019206f42c28053000202dc03d40058072000e0018005008e0c941918001010e031c05140058016003c8ba80948007000407c80150016000c29080c3014214b4229806b0c3205ac0b4800f20460d4c699804a8007000400282490016) (ReplayFast.packedGroup 0 0x400180e50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28869 : (runProg 6 (evenMask 217) (s28869,get4 s28869 0) p28869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h62 h63 h64 h78 h87 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s28869 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,(R Z5329 u103 103),Z941,Z941⟩,⟨(R u102 Z1965 102),Z6090,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2715,(R Z7178 u94 94),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z169 68),Z4292,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1169 87),(R Z5473 u91 91),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2196,(R (R Z6346 u64 64) u128 128),Z2196,Z2196⟩,⟨(R Z2911 u128 128),Z7392,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4599,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1349,Z5578,Z1349,Z1349⟩,⟨Z2336,Z6630,Z2336,Z2336⟩,⟨Z3094,Z7615,Z3094,Z3094⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5094 u91 91),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1694 65),Z5811,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2504 u128 128),(R (R Z6916 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3547,Z7791,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3806,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z5376 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1990,Z6162,Z1990,Z1990⟩,⟨(R u117 Z2740 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4352 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5491 u91 91),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2230,Z6418,Z2230,Z2230⟩,⟨(R u121 Z2936 121),(R Z7444 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4652,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1420 u32 32),(R Z5728 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2401,Z6673,Z2401,Z2401⟩,⟨(R Z3258 u128 128),Z7673,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z5138 u103 103) u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1782,Z5840,Z1782,Z1782⟩,⟨Z2600,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2600,Z2600⟩,⟨Z3593,(R (R Z7832 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3861,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5400,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u102 Z2072 102),Z6218,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7275,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z334,Z4404,Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z5536 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R (R Z6489 u64 64) u128 128),Z2254,Z2254⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7483,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4692 u63 63),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1473 u61 61),(R Z5762 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z6712 u64 64) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3373,Z7718,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),Z5158,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1831 4),Z5958,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2659,Z7048,Z2659,Z2659⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4134,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1123 u94 94),(R (R (R Z5454 u91 91) u103 103) u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2138,(R (R Z6290 u64 64) u128 128),Z2138,Z2138⟩,⟨(R u117 Z2843 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4552 u63 63) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1322,Z5556,Z1322,Z1322⟩,⟨(R Z2289 u106 106),(R Z6550 u94 94),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3027 121),Z7557,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4728 u63 63),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R (R Z5782 u63 63) u106 106),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R Z2475 u64 64),(R (R Z6855 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3430,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3430,Z3430⟩⟩,⟨⟨Z890,Z5180,Z890,Z890⟩,⟨Z1871,Z6022,Z1871,Z1871⟩,⟨Z2693,Z7120,Z2693,Z2693⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z970,Z5333,Z970,Z970⟩,⟨(R u102 Z1969 102),Z6102,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2721 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4312 u63 63),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1177 87),(R Z5477 u91 91),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2212,(R Z6362 u94 94),Z2212,Z2212⟩,⟨(R u57 Z2918 57),Z7408,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z456,Z4608,Z456,Z456⟩,⟨Z1363,(R Z5585 u63 63),Z1363,Z1363⟩,⟨Z2346,Z6644,Z2346,Z2346⟩,⟨(R Z3101 u128 128),(R (R Z7629 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z707 15),(R Z5098 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1712,Z5818,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6931 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3566,(R (R Z7796 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R (R Z5381 u63 63) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2003,Z6174,Z2003,Z2003⟩,⟨(R u117 Z2744 117),(R Z7248 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z228,(R Z4358 u91 91),Z228,Z228⟩,⟨(R u96 Z1222 96),(R Z5496 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2236,Z6434,Z2236,Z2236⟩,⟨(R u121 Z2940 121),(R Z7450 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4660,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1435,(R Z5735 u103 103),Z1435,Z1435⟩,⟨Z2406,(R (R Z6685 u64 64) u128 128),Z2406,Z2406⟩,⟨Z3263,(R (R Z7681 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z723 15),(R Z5142 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1799,(R Z5846 u63 63),Z1799,Z1799⟩,⟨Z2607,(R (R Z7015 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3601,(R (R Z7842 u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3868,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,Z5405,Z1076,Z1076⟩,⟨Z2083,(R (R Z6230 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7283,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4410,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,(R (R Z5541 u63 63) u103 103),Z1288,Z1288⟩,⟨Z2259,Z6498,Z2259,Z2259⟩,⟨(R u57 Z2956 57),(R (R Z7488 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4705 u63 63),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1497 u94 94),(R (R Z5767 u63 63) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6763 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3380,Z7724,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z843 65),(R Z5164 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1837 4),Z5974,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,Z7079,Z2663,Z2663⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4168,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1127 u94 94),(R (R Z5458 u91 91) u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2149,Z6306,Z2149,Z2149⟩,⟨Z2878,(R (R Z7352 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),(R Z4562 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1334,Z5562,Z1334,Z1334⟩,⟨Z2293,(R Z6562 u94 94),Z2293,Z2293⟩,⟨(R u121 Z3039 121),(R (R Z7565 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z5078 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1640 96),Z5790,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2482,(R (R Z6877 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3472,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3472,Z3472⟩⟩,⟨⟨Z901,(R Z5189 u63 63),Z901,Z901⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6034,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2699,(R Z7128 u94 94),Z2699,Z2699⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R Z5339 u63 63),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z1974 102),Z6118,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u53 Z2728 53),Z7198,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4330 u91 91) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1181 87),(R Z5482 u91 91),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2219,Z6382,Z2219,Z2219⟩,⟨(R u57 Z2928 57),Z7428,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4620 u63 63),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1394,(R (R Z5714 u103 103) u106 106),Z1394,Z1394⟩,⟨(R u62 Z2351 62),Z6654,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7642 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z5105 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1735 u38 38),(R Z5827 u63 63),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6942,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3579,(R (R Z7816 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),Z5387,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2047,Z6190,Z2047,Z2047⟩,⟨(R u117 Z2749 117),Z7260,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4378 u103 103),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1235,(R (R Z5502 u63 63) u91 91),Z1235,Z1235⟩,⟨Z2240,Z6450,Z2240,Z2240⟩,⟨(R u121 Z2944 121),Z7458,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4670 u63 63),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,(R Z5747 u103 103),Z1447,Z1447⟩,⟨(R u15 Z2414 15),Z6694,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3337,(R Z7688 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z765 15),(R Z5148 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1815,(R Z5856 u63 63),Z1815,Z1815⟩,⟨Z2611,(R (R Z7026 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3633,(R (R Z7850 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3876,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,Z5412,Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z6246,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z7291 u64 64) u128 128),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4520 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1300,(R Z5546 u106 106),Z1300,Z1300⟩,⟨Z2268,Z6514,Z2268,Z2268⟩,⟨Z2999,Z7503,Z2999,Z2999⟩⟩,⟨⟨Z595,Z4710,Z595,Z595⟩,⟨(R u62 Z1507 62),(R Z5771 u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2458,(R (R Z6805 u64 64) u128 128),Z2458,Z2458⟩,⟨Z3417,(R (R Z7732 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z864,(R Z5171 u63 63),Z864,Z864⟩,⟨(R u68 Z1853 68),(R Z5990 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,Z7087,Z2668,Z2668⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4253 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1158 87),(R (R Z5464 u91 91) u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2157,Z6322,Z2157,Z2157⟩,⟨Z2898,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z398 1),(R Z4578 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,Z5567,Z1338,Z1338⟩,⟨Z2302,Z6581,Z2302,Z2302⟩,⟨(R Z3073 u64 64),Z7584,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z5082,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5797,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2489,(R (R Z6900 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3495,Z7777,Z3495,Z3495⟩⟩,⟨⟨Z911,(R (R Z5317 u91 91) u106 106),Z911,Z911⟩,⟨(R u102 Z1951 102),Z6050,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2704,(R (R Z7151 u64 64) u128 128),Z2704,Z2704⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3791,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R (R Z5372 u63 63) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1982,Z6142,Z1982,Z1982⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7205 u94 94),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4344 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1208 u32 32),(R (R Z5487 u63 63) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2224,(R (R Z6398 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u121 Z2932 121),Z7438,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4646 u63 63),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1409,(R Z5722 u103 103),Z1409,Z1409⟩,⟨(R u102 Z2376 102),Z6666,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7659 u64 64) u128 128),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z715 15),Z5109,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u102 Z1750 102),(R Z5834 u63 63),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2582,(R (R Z6970 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3585,Z7824,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3854,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),Z5394,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z2067 102),Z6210,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2753,(R (R Z7264 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z4388,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u57 Z1248 57),(R (R Z5532 u103 103) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z6473,Z2245,Z2245⟩,⟨(R u57 Z2948 57),Z7474,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4676,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1469 u61 61),(R Z5754 u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2430,Z6702,Z2430,Z2430⟩,⟨Z3353,(R (R Z7704 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z797 78),(R Z5153 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1822 4),Z5863,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,(R (R Z7035 u64 64) u128 128),Z2645,Z2645⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3881,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1101,(R Z5423 u91 91),Z1101,Z1101⟩,⟨(R u121 Z2126 121),Z6270,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2818 53),Z7302,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4544 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1311,Z5551,Z1311,Z1311⟩,⟨Z2276,(R (R Z6532 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u57 Z3013 57),(R Z7522 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4719 u63 63),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1553,(R Z5776 u106 106),Z1553,Z1553⟩,⟨Z2465,(R (R Z6838 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3424,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z885,Z5175,Z885,Z885⟩,⟨(R u68 Z1860 68),Z6006,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2677,Z7107,Z2677,Z2677⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4275 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1163 87),(R (R Z5468 u91 91) u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2162,Z6334,Z2162,Z2162⟩,⟨(R Z2907 u128 128),Z7383,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4588 u63 63) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1344,Z5572,Z1344,Z1344⟩,⟨(R Z2320 u61 61),(R (R Z6600 u64 64) u128 128),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3078 u64 64),Z7601,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z696 78),(R Z5088 u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1659,Z5803,Z1659,Z1659⟩,⟨Z2498,Z6908,Z2498,Z2498⟩,⟨Z3527,(R (R Z7786 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z916,(R Z5322 u91 91),Z916,Z916⟩,⟨(R u102 Z1961 102),Z6074,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2709,(R (R Z7169 u64 64) u128 128),Z2709,Z2709⟩,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z942 u23 23),(R Z5330 u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u102 Z1966 102),Z6094,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2716,Z7179,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z170 68),Z4294,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1172 87),(R Z5474 u91 91),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2198,(R (R Z6348 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u57 Z2914 57),(R (R Z7394 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4603,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,(R Z5580 u63 63),Z1352,Z1352⟩,⟨Z2342,Z6634,Z2342,Z2342⟩,⟨Z3098,(R (R Z7617 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5095 u91 91),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1698 65),(R Z5813 u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2505 u128 128),Z6917,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3548,Z7792,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z5377 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1995,(R (R Z6166 u64 64) u128 128),Z1995,Z1995⟩,⟨(R u117 Z2741 117),(R Z7238 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4353 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R (R Z5493 u63 63) u91 91),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2233,Z6422,Z2233,Z2233⟩,⟨(R u121 Z2937 121),(R Z7446 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4654,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1431 96),(R Z5729 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2402,Z6674,Z2402,Z2402⟩,⟨(R Z3259 u128 128),Z7675,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z720 15),(R Z5139 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1787,(R Z5842 u63 63),Z1787,Z1787⟩,⟨Z2601,Z7004,Z2601,Z2601⟩,⟨Z3594,(R (R Z7836 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3862,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5402 u63 63),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2073,Z6222,Z2073,Z2073⟩,⟨(R u53 Z2760 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4405,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R Z5537 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,(R (R Z6490 u64 64) u128 128),Z2255,Z2255⟩,⟨(R u62 (R u57 Z2953 57) 62),(R (R Z7485 u64 64) u128 128),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u68 Z581 68),Z4696,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1485,(R Z5763 u106 106),Z1485,Z1485⟩,⟨(R Z2450 u79 79),(R (R Z6730 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3375,Z7720,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z819 1),Z5159,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1833 4),Z5962,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,(R (R Z7052 u64 64) u128 128),Z2660,Z2660⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4148 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1124 u94 94),(R (R Z5455 u91 91) u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2140,Z6294,Z2140,Z2140⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7329,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4554 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,(R Z5558 u63 63),Z1328,Z1328⟩,⟨(R Z2290 u106 106),(R Z6553 u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3028 121),Z7558,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z5073 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u87 Z1594 87),(R Z5783 u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R Z2477 u64 64),Z6866,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3462,(R Z7760 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z895,(R Z5182 u63 63),Z895,Z895⟩,⟨(R u53 Z1885 53),(R (R Z6026 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2694,Z7123,Z2694,Z2694⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),Z5334,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1971 102),Z6106,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u53 Z2722 53),(R Z7192 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4314 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1178 87),(R Z5478 u91 91),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2213,Z6366,Z2213,Z2213⟩,⟨(R u57 Z2921 57),(R (R Z7410 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4610,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1364,(R (R Z5708 u103 103) u106 106),Z1364,Z1364⟩,⟨Z2347,Z6646,Z2347,Z2347⟩,⟨Z3102,(R (R Z7631 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u15 Z708 15),(R Z5099 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1720,Z5819,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6936 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3568,(R (R Z7807 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),Z5382,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2030,Z6178,Z2030,Z2030⟩,⟨(R u117 Z2745 117),(R Z7253 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4360 u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1223 96),(R (R Z5498 u63 63) u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2237,Z6442,Z2237,Z2237⟩,⟨(R u121 Z2941 121),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4662,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1438 96),(R (R Z5737 u63 63) u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u15 Z2408 15),(R (R Z6686 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3317,(R (R Z7684 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z724 15),(R Z5143 u103 103),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1805,Z5847,Z1805,Z1805⟩,⟨Z2608,Z7019,Z2608,Z2608⟩,⟨Z3613,(R (R Z7845 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3873,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1077,(R Z5407 u63 63),Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R (R Z6232 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2783 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4412,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1289,(R Z5542 u106 106),Z1289,Z1289⟩,⟨Z2264,Z6502,Z2264,Z2264⟩,⟨(R u121 Z2974 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4706 u63 63),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1498 u94 94),(R Z5768 u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2454,Z6790,Z2454,Z2454⟩,⟨Z3412,(R (R Z7726 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z845 65),Z5165,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),Z5978,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,(R (R Z7081 u64 64) u128 128),Z2665,Z2665⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4176,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1128 u94 94),(R (R Z5460 u91 91) u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,(R Z6310 u94 94),Z2151,Z2151⟩,⟨(R Z2880 u64 64),(R Z7353 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z387,(R Z4563 u106 106),Z387,Z387⟩,⟨(R Z1335 u94 94),Z5563,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2294 u106 106),(R (R (R Z6565 u64 64) u94 94) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3052,(R (R Z7566 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z682 78),Z5079,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1649 96),Z5792,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2484,(R (R Z6880 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3489,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z903,(R Z5191 u63 63),Z903,Z903⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6038,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2700,(R Z7134 u94 94),Z2700,Z2700⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),(R (R Z5363 u103 103) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1975 102),Z6122,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u53 Z2731 53),Z7199,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4334 u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1182,(R Z5483 u91 91),Z1182,Z1182⟩,⟨Z2220,Z6386,Z2220,Z2220⟩,⟨(R (R u57 Z2929 57) u61 61),Z7429,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u78 Z472 78),Z4622,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1398,(R (R (R Z5716 u63 63) u103 103) u106 106),Z1398,Z1398⟩,⟨(R u62 Z2354 62),Z6658,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7643 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z712 15),Z5106,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1736,Z5829,Z1736,Z1736⟩,⟨Z2560,Z6943,Z2560,Z2560⟩,⟨Z3581,(R (R Z7817 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5389 u63 63),Z1023,Z1023⟩,⟨(R Z2052 u38 38),(R Z6193 u94 94),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2750 117),Z7261,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z4380 u103 103),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u57 Z1239 57),(R Z5503 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,Z6462,Z2241,Z2241⟩,⟨(R u121 Z2945 121),(R (R Z7460 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4671 u63 63),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1448,(R (R Z5749 u63 63) u103 103),Z1448,Z1448⟩,⟨(R u15 Z2416 15),(R (R Z6697 u64 64) u128 128),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3341,(R Z7694 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z767 15),(R Z5149 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1816 u103 103),Z5857,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2623,(R (R Z7030 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3635,(R (R Z7851 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3877,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,(R Z5414 u63 63),Z1090,Z1090⟩,⟨(R u121 Z2121 121),(R Z6254 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2806,(R (R Z7292 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z352 4),(R Z4536 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1302,(R Z5547 u106 106),Z1302,Z1302⟩,⟨Z2273,Z6518,Z2273,Z2273⟩,⟨(R u57 Z3001 57),(R (R Z7511 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z599,Z4712,Z599,Z599⟩,⟨(R u62 Z1509 62),(R (R Z5773 u63 63) u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2459,Z6815,Z2459,Z2459⟩,⟨Z3418,(R Z7737 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z869,Z5172,Z869,Z869⟩,⟨(R u68 Z1854 68),Z5994,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2670,Z7091,Z2670,Z2670⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4254 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1160 87),(R (R Z5465 u91 91) u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2158,Z6326,Z2158,Z2158⟩,⟨Z2901,Z7365,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z415 65),(R Z4579 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),Z5568,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2316 u61 61),Z6592,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3074 u64 64),(R (R Z7587 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z5084,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5798,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2491,Z6901,Z2491,Z2491⟩,⟨Z3498,(R (R Z7781 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z913,(R Z5318 u91 91),Z913,Z913⟩,⟨(R u102 Z1954 102),Z6054,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2705,(R (R Z7157 u64 64) u128 128),Z2705,Z2705⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z5373 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,Z6146,Z1984,Z1984⟩,⟨(R u117 Z2737 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4345 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5488 u91 91),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2225,(R (R Z6400 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u121 Z2933 121),Z7439,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4647 u63 63),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1415 u32 32),(R (R Z5724 u63 63) u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u78 Z2378 78),(R (R Z6669 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7666 u64 64) u128 128),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z5110,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1762 u106 106),(R Z5836 u63 63),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2585,(R (R Z6981 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3586,(R (R Z7826 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3858,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5396 u63 63),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z2068 102),Z6213,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u53 Z2754 53),Z7267,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z281,Z4398,Z281,Z281⟩,⟨(R u57 Z1251 57),(R Z5533 u103 103),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2246,Z6474,Z2246,Z2246⟩,⟨(R u57 Z2949 57),Z7476,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4680,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1470 u61 61),(R Z5755 u106 106),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2433,(R (R Z6706 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3355,Z7707,Z3355,Z3355⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5154 u106 106),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1825 4),(R Z5865 u63 63),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2648,(R (R Z7036 u64 64) u128 128),Z2648,Z2648⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3914 u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1103,(R Z5424 u91 91),Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z6274,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2833 117),Z7303,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4549 u63 63) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1313,Z5552,Z1313,Z1313⟩,⟨Z2278,(R Z6533 u94 94),Z2278,Z2278⟩,⟨(R u57 Z3014 57),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4720 u63 63),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u15 Z1565 15),(R (R Z5778 u63 63) u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2467,(R Z6839 u94 94),Z2467,Z2467⟩,⟨Z3425,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z887,(R Z5177 u63 63),Z887,Z887⟩,⟨(R u68 Z1862 68),Z6010,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2680,(R Z7108 u94 94),Z2680,Z2680⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4276 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1164 87),(R (R Z5469 u91 91) u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2189,Z6338,Z2189,Z2189⟩,⟨Z2908,Z7385,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z424 65),Z4590,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,Z5573,Z1346,Z1346⟩,⟨(R Z2321 u61 61),Z6602,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3086,Z7602,Z3086,Z3086⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5091 u91 91) u103 103),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u1 Z1663 1),(R Z5806 u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u128 128),Z6912,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3531,Z7787,Z3531,Z3531⟩⟩,⟨⟨Z917,(R Z5323 u91 91),Z917,Z917⟩,⟨(R u102 Z1962 102),Z6078,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2710,(R (R Z7171 u64 64) u128 128),Z2710,Z2710⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z950 87),Z5331,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u102 Z1967 102),(R (R Z6098 u64 64) u128 128),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2717,Z7183,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z171 68),Z4303,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1174 87),(R Z5475 u91 91),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2207,Z6350,Z2207,Z2207⟩,⟨(R u57 Z2916 57),(R (R Z7396 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z436,Z4604,Z436,Z436⟩,⟨Z1353,Z5581,Z1353,Z1353⟩,⟨Z2344,Z6638,Z2344,Z2344⟩,⟨(R Z3099 u128 128),(R (R Z7622 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5096 u91 91),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u65 Z1703 65),(R Z5815 u63 63),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2506 u128 128),Z6923,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3550,(R (R Z7793 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R Z5378 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1998,(R (R Z6168 u64 64) u128 128),Z1998,Z1998⟩,⟨(R u117 Z2742 117),Z7244,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4355 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1219 96),(R Z5494 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2234,Z6426,Z2234,Z2234⟩,⟨(R u121 Z2938 121),(R Z7447 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4656,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1432 96),(R (R Z5731 u63 63) u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2403,Z6678,Z2403,Z2403⟩,⟨(R Z3260 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u15 Z721 15),(R Z5140 u103 103),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1789,Z5843,Z1789,Z1789⟩,⟨Z2602,Z7006,Z2602,Z2602⟩,⟨Z3595,(R (R Z7839 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3863,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z5403,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2076,Z6226,Z2076,Z2076⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7278,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z339 4),Z4407,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R Z5538 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,(R (R Z6492 u64 64) u128 128),Z2256,Z2256⟩,⟨(R u57 Z2954 57),Z7486,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4698,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1495 u94 94),(R Z5764 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6738 u94 94),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3376,(R (R Z7722 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z825 1),Z5161,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1834 4),Z5966,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,(R (R Z7067 u64 64) u128 128),Z2661,Z2661⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4152 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1125,(R (R Z5456 u91 91) u103 103),Z1125,Z1125⟩,⟨Z2141,Z6298,Z2141,Z2141⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7331 u64 64) u128 128),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4558 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1329,Z5559,Z1329,Z1329⟩,⟨(R Z2291 u106 106),(R Z6554 u94 94),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3036 121),(R (R Z7560 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z651 u79 79),Z5074,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1637 96),(R (R Z5785 u63 63) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2478 u64 64),(R (R Z6873 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3470,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3470,Z3470⟩⟩,⟨⟨Z897,(R Z5186 u63 63),Z897,Z897⟩,⟨(R u53 Z1887 53),(R (R Z6028 u64 64) u128 128),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2695,Z7124,Z2695,Z2695⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),Z5336,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1972 102),Z6110,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u53 Z2724 53),Z7193,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z175,(R (R Z4326 u91 91) u103 103),Z175,Z175⟩,⟨(R u87 Z1179 87),(R (R Z5480 u63 63) u91 91),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2215,Z6374,Z2215,Z2215⟩,⟨(R u57 Z2922 57),Z7420,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4618 u63 63),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1365,(R (R Z5709 u103 103) u106 106),Z1365,Z1365⟩,⟨Z2348,(R (R Z6650 u64 64) u128 128),Z2348,Z2348⟩,⟨(R Z3103 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z5101 u63 63) u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1726,Z5820,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6937,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,(R (R Z7811 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),Z5383,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2038,Z6182,Z2038,Z2038⟩,⟨(R u117 Z2747 117),(R Z7254 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z4366 u63 63) u91 91),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u96 Z1226 96),(R Z5499 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2238,(R (R Z6446 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u121 Z2942 121),Z7455,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4664,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1439 96),(R (R Z5742 u63 63) u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u15 Z2410 15),(R (R Z6688 u64 64) u128 128),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3321,(R (R Z7686 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z731 15),(R Z5145 u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u103 103),(R Z5849 u63 63),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2609,(R (R Z7021 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3620,(R (R Z7847 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3874,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1081,Z5408,Z1081,Z1081⟩,⟨(R u57 Z2089 57),Z6234,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7287,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4418 u63 63),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1291,(R Z5543 u106 106),Z1291,Z1291⟩,⟨Z2266,Z6506,Z2266,Z2266⟩,⟨(R u121 Z2976 121),Z7501,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4707 u63 63),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1499,(R Z5769 u106 106),Z1499,Z1499⟩,⟨Z2455,(R (R Z6792 u64 64) u128 128),Z2455,Z2455⟩,⟨Z3413,(R (R Z7729 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z849 65),Z5166,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),Z5982,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z7083,Z2666,Z2666⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4186 u63 63),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u87 Z1156 87),(R (R Z5461 u91 91) u103 103),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2154,Z6314,Z2154,Z2154⟩,⟨(R Z2881 u64 64),(R Z7358 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4564 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u94 94),(R Z5565 u63 63),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2295,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2295,Z2295⟩,⟨Z3061,Z7575,Z3061,Z3061⟩⟩,⟨⟨(R u78 Z683 78),Z5080,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5793,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2485,(R (R Z6882 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3491,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z905,(R Z5313 u91 91),Z905,Z905⟩,⟨(R u117 Z1914 117),Z6042,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2701,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2701,Z2701⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R Z5365 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z1976 102),Z6126,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u53 Z2732 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4338 u91 91),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5484 u91 91),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2221,Z6390,Z2221,Z2221⟩,⟨(R u121 Z2930 121),Z7431,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4624,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1403,(R Z5717 u103 103),Z1403,Z1403⟩,⟨(R u62 Z2360 62),Z6662,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z713 15),Z5107,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1738 u38 38),(R Z5831 u63 63),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2576,(R (R Z6945 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3582,(R (R Z7822 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),Z5390,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2053 u38 38),(R Z6194 u94 94),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2751 117),Z7262,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4382 u106 106),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1242 57),(R (R Z5505 u63 63) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z6466,Z2242,Z2242⟩,⟨Z2946,(R (R Z7467 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z561 4),(R Z4672 u63 63),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1453,(R (R Z5751 u63 63) u103 103),Z1453,Z1453⟩,⟨(R u15 Z2419 15),(R (R Z6698 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3351,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5150 u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1817 u103 103),(R Z5859 u63 63),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2634,Z7031,Z2634,Z2634⟩,⟨Z3637,(R (R Z7852 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3878,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,(R Z5416 u63 63),Z1093,Z1093⟩,⟨(R u121 Z2123 121),Z6258,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2807 53),(R Z7297 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4540 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1305,(R Z5548 u106 106),Z1305,Z1305⟩,⟨Z2274,Z6526,Z2274,Z2274⟩,⟨(R u57 Z3002 57),Z7513,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4717 u63 63),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u62 Z1518 62),(R Z5774 u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2461,Z6820,Z2461,Z2461⟩,⟨Z3420,(R Z7738 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z877,Z5173,Z877,Z877⟩,⟨(R u68 Z1857 68),Z5998,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,(R (R Z7094 u64 64) u128 128),Z2671,Z2671⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4255 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1161 87),(R (R Z5466 u91 91) u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2159,Z6330,Z2159,Z2159⟩,⟨Z2904,Z7367,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4586 u63 63) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1340 u94 94),Z5569,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2318 u61 61),(R (R Z6597 u64 64) u128 128),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R Z3075 u64 64),(R Z7594 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z691 78),Z5085,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5799,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2493,Z6902,Z2493,Z2493⟩,⟨Z3503,Z7782,Z3503,Z3503⟩⟩,⟨⟨Z914,(R Z5319 u91 91),Z914,Z914⟩,⟨(R u102 Z1955 102),Z6058,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2706,(R (R Z7162 u64 64) u128 128),Z2706,Z2706⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R Z5374 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1986,Z6150,Z1986,Z1986⟩,⟨(R u117 Z2738 117),Z7223,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4347 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1212 87),(R Z5489 u91 91),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2226,Z6402,Z2226,Z2226⟩,⟨(R u121 Z2934 121),Z7441,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z517,(R Z4648 u63 63),Z517,Z517⟩,⟨Z1418,(R Z5725 u103 103),Z1418,Z1418⟩,⟨(R u102 (R u78 Z2383 78) 102),(R (R Z6670 u64 64) u128 128),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7670,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z717 15),Z5111,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1765,Z5838,Z1765,Z1765⟩,⟨Z2598,(R (R Z6991 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3589,(R (R Z7829 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3859,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),Z5398,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z2070 102),Z6214,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z7271 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u15 Z290 15),Z4400,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 Z1268 121),(R Z5534 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,Z6478,Z2248,Z2248⟩,⟨(R u57 Z2950 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4683,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1471 u61 61),(R Z5757 u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2439,(R (R Z6708 u64 64) u128 128),Z2439,Z2439⟩,⟨Z3357,Z7708,Z3357,Z3357⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5156 u63 63) u106 106),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1827 4),(R Z5870 u63 63),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,Z7039,Z2649,Z2649⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3935 u106 106),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1114,(R Z5426 u91 91),Z1114,Z1114⟩,⟨(R Z2131 u106 106),Z6278,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2834 117),Z7304,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4550 u63 63) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1316,Z5554,Z1316,Z1316⟩,⟨Z2285,(R Z6542 u94 94),Z2285,Z2285⟩,⟨(R u57 Z3015 57),Z7536,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4726 u63 63),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5779 u106 106),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2469,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2469,Z2469⟩,⟨Z3427,(R Z7754 u94 94),Z3427,Z3427⟩⟩,⟨⟨Z888,Z5178,Z888,Z888⟩,⟨(R u68 Z1863 68),Z6014,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2681,(R (R Z7117 u64 64) u128 128),Z2681,Z2681⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4290,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1165 87),(R (R Z5470 u91 91) u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2193,Z6342,Z2193,Z2193⟩,⟨(R Z2909 u128 128),(R (R Z7387 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4592,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,(R Z5576 u63 63),Z1347,Z1347⟩,⟨Z2325,(R (R Z6626 u64 64) u128 128),Z2325,Z2325⟩,⟨Z3088,(R (R Z7604 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z5092 u91 91) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1689 65),Z5808,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2502,Z6913,Z2502,Z2502⟩,⟨Z3534,Z7788,Z3534,Z3534⟩⟩,⟨⟨(R Z938 u23 23),(R Z5324 u91 91),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u102 Z1963 102),Z6082,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2713,(R (R Z7172 u64 64) u128 128),Z2713,Z2713⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3775,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z967 u91 91),Z5332,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z1968 102),(R (R Z6100 u64 64) u128 128),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2718,Z7184,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z172 68),(R Z4310 u63 63),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1176 87),(R Z5476 u91 91),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2210,Z6358,Z2210,Z2210⟩,⟨(R u57 Z2917 57),(R (R Z7397 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z440,Z4606,Z440,Z440⟩,⟨Z1358,(R Z5583 u63 63),Z1358,Z1358⟩,⟨Z2345,Z6642,Z2345,Z2345⟩,⟨(R Z3100 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z706 15),(R Z5097 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1706,Z5817,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6927,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3563,(R (R Z7795 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R Z5379 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2001,Z6170,Z2001,Z2001⟩,⟨(R u117 Z2743 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z225,(R Z4356 u91 91),Z225,Z225⟩,⟨Z1221,(R Z5495 u91 91),Z1221,Z1221⟩,⟨Z2235,Z6430,Z2235,Z2235⟩,⟨(R u121 Z2939 121),(R Z7448 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z546,Z4658,Z546,Z546⟩,⟨(R u96 Z1433 96),(R Z5734 u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u15 Z2405 15),Z6682,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3261 u128 128),Z7679,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z722 15),(R Z5141 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1793,Z5844,Z1793,Z1793⟩,⟨Z2606,(R (R Z7008 u64 64) u128 128),Z2606,Z2606⟩,⟨Z3596,(R (R Z7841 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R u117 Z1069 117),Z5404,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2081 u103 103),(R (R Z6229 u64 64) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2780 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4408,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1282 u91 91),(R Z5539 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2258,(R Z6494 u94 94),Z2258,Z2258⟩,⟨(R u57 Z2955 57),(R (R Z7487 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4700,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1496 u94 94),(R Z5765 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6747 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3378,Z7723,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z840 65),Z5162,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1836 4),Z5970,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2662,Z7077,Z2662,Z2662⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4156,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1126 u94 94),(R (R Z5457 u91 91) u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2147,Z6302,Z2147,Z2147⟩,⟨Z2859,(R (R Z7342 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z378 68),(R Z4560 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1330,Z5561,Z1330,Z1330⟩,⟨(R Z2292 u106 106),(R Z6558 u94 94),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3037 121),(R (R Z7563 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z5077 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1638 96),(R (R Z5787 u63 63) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2481,Z6875,Z2481,Z2481⟩,⟨Z3471,(R Z7763 u94 94),Z3471,Z3471⟩⟩,⟨⟨Z899,Z5187,Z899,Z899⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6030,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2697,(R (R Z7127 u64 64) u128 128),Z2697,Z2697⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),Z5337,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 Z1973 102),Z6114,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2725 53),Z7197,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4328 u91 91) u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1180 87),(R Z5481 u91 91),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2216,Z6378,Z2216,Z2216⟩,⟨(R u57 Z2926 57),(R (R Z7422 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z464,(R Z4619 u63 63),Z464,Z464⟩,⟨Z1367,(R (R Z5710 u103 103) u106 106),Z1367,Z1367⟩,⟨Z2349,(R (R Z6652 u64 64) u128 128),Z2349,Z2349⟩,⟨(R Z3104 u128 128),(R Z7633 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z5104 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1734 u38 38),(R Z5822 u63 63),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6941,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3577,(R (R Z7814 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),Z5386,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2039,Z6186,Z2039,Z2039⟩,⟨(R u117 Z2748 117),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R (R Z4368 u63 63) u91 91),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R u96 Z1228 96),(R Z5500 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2239,(R (R Z6448 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u121 Z2943 121),Z7456,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4669 u63 63),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1444 u91 91),(R (R Z5746 u63 63) u103 103),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2412,Z6690,Z2412,Z2412⟩,⟨Z3331,(R (R Z7687 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z758,(R (R Z5147 u63 63) u103 103),Z758,Z758⟩,⟨(R Z1814 u103 103),(R Z5851 u63 63),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2610,Z7022,Z2610,Z2610⟩,⟨Z3632,(R (R Z7848 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3875,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,Z5409,Z1087,Z1087⟩,⟨(R u57 Z2093 57),Z6238,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2786 117),(R (R Z7289 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4420 u63 63),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1299,(R Z5544 u106 106),Z1299,Z1299⟩,⟨Z2267,Z6510,Z2267,Z2267⟩,⟨(R u121 Z2981 121),(R Z7502 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4708 u63 63),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1505,(R Z5770 u106 106),Z1505,Z1505⟩,⟨Z2456,Z6797,Z2456,Z2456⟩,⟨Z3415,(R (R Z7731 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z851 65),Z5168,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),Z5986,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,Z7086,Z2667,Z2667⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4188 u63 63),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1157 87),(R (R (R Z5463 u63 63) u91 91) u103 103),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2156,Z6318,Z2156,Z2156⟩,⟨Z2892,(R Z7359 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z392 1),(R Z4567 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1337 u94 94),Z5566,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2299,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2299,Z2299⟩,⟨Z3072,(R (R Z7577 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z685 78),Z5081,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5795 u63 63),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2487,(R (R Z6883 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3493,(R (R Z7775 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z908,(R (R Z5316 u91 91) u103 103),Z908,Z908⟩,⟨(R u117 Z1917 117),Z6046,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2703,(R (R Z7144 u64 64) u128 128),Z2703,Z2703⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z5369 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1981,(R Z6130 u94 94),Z1981,Z1981⟩,⟨(R u53 Z2735 53),Z7204,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4342 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5485 u91 91),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2222,Z6394,Z2222,Z2222⟩,⟨(R u121 Z2931 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4638,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1404,(R Z5721 u103 103),Z1404,Z1404⟩,⟨(R (R Z2370 u14 14) u38 38),Z6664,(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7657,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z714 15),Z5108,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u102 Z1744 102),Z5832,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2581,(R (R Z6958 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3583,Z7823,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3840,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5393,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z2056 u38 38),Z6206,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2752 117),Z7263,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z4386,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u57 Z1244 57),(R (R Z5507 u63 63) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2243,Z6470,Z2243,Z2243⟩,⟨(R u62 (R u57 Z2947 57) 62),(R (R Z7473 u64 64) u128 128),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u4 Z563 4),Z4674,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1461,(R Z5753 u106 106),Z1461,Z1461⟩,⟨Z2428,(R (R Z6700 u64 64) u128 128),Z2428,Z2428⟩,⟨Z3352,Z7701,Z3352,Z3352⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5151 u106 106),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1818,(R Z5861 u63 63),Z1818,Z1818⟩,⟨Z2639,(R (R Z7033 u64 64) u128 128),Z2639,Z2639⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3879,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,(R (R Z5420 u91 91) u103 103),Z1098,Z1098⟩,⟨(R u121 Z2125 121),Z6266,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2809 53),Z7298,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4542 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1310,(R (R Z5550 u63 63) u106 106),Z1310,Z1310⟩,⟨Z2275,(R (R Z6530 u64 64) u128 128),Z2275,Z2275⟩,⟨(R u57 Z3003 57),(R (R Z7521 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4718 u63 63),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5775 u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2463,(R (R Z6828 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3422,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z882,Z5174,Z882,Z882⟩,⟨(R u68 Z1859 68),Z6002,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2675,(R (R Z7106 u64 64) u128 128),Z2675,Z2675⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4258,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1162 87),(R (R Z5467 u91 91) u106 106),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2161,Z6333,Z2161,Z2161⟩,⟨(R Z2906 u128 128),(R (R Z7369 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4587 u63 63) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1342,(R Z5571 u63 63),Z1342,Z1342⟩,⟨(R Z2319 u61 61),(R (R Z6598 u64 64) u128 128),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3076,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z693 78),(R Z5087 u63 63),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5801 u63 63),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2495,(R Z6907 u94 94),Z2495,Z2495⟩,⟨Z3505,Z7784,Z3505,Z3505⟩⟩,⟨⟨Z915,(R Z5320 u91 91),Z915,Z915⟩,⟨(R u102 Z1957 102),(R Z6062 u94 94),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2707,(R (R Z7166 u64 64) u128 128),Z2707,Z2707⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z5375 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1987,Z6154,Z1987,Z1987⟩,⟨(R u117 Z2739 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4350 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5490 u91 91),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2228,Z6406,Z2228,Z2228⟩,⟨(R u121 Z2935 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4651,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1419 u32 32),(R Z5726 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u102 (R u78 Z2389 78) 102),(R (R Z6672 u64 64) u128 128),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7672 u64 64) u128 128),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u15 Z718 15),(R Z5114 u63 63),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1773,Z5839,Z1773,Z1773⟩,⟨Z2599,(R Z6998 u94 94),Z2599,Z2599⟩,⟨Z3591,(R (R Z7831 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3860,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5399,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u102 Z2071 102),Z6217,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u53 Z2757 53),Z7273,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4402,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1270 121),(R Z5535 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2253,Z6486,Z2253,Z2253⟩,⟨(R u62 (R u57 Z2951 57) 62),(R (R Z7482 u64 64) u128 128),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4690 u63 63),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1472 u61 61),(R Z5761 u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2448 u103 103),(R (R Z6710 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3359,(R (R Z7717 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),Z5157,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),Z5954,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2658,Z7042,Z2658,Z2658⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4126,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1115,(R (R Z5430 u63 63) u91 91),Z1115,Z1115⟩,⟨Z2137,Z6286,Z2137,Z2137⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z7306 u64 64) u128 128),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4551 u63 63) u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1317,Z5555,Z1317,Z1317⟩,⟨Z2287,(R Z6549 u94 94),Z2287,Z2287⟩,⟨(R u121 Z3026 121),Z7549,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4727 u63 63),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1583 96),(R Z5780 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2472,Z6853,Z2472,Z2472⟩,⟨Z3428,(R Z7756 u94 94),Z3428,Z3428⟩⟩,⟨⟨Z889,Z5179,Z889,Z889⟩,⟨(R u68 Z1864 68),Z6018,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2690,Z7119,Z2690,Z2690⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4291,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1167 87),(R (R (R Z5472 u63 63) u91 91) u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2194,(R (R Z6345 u64 64) u128 128),Z2194,Z2194⟩,⟨(R Z2910 u128 128),(R (R Z7391 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4596,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1348,Z5577,Z1348,Z1348⟩,⟨Z2334,(R (R Z6628 u64 64) u128 128),Z2334,Z2334⟩,⟨Z3093,Z7613,Z3093,Z3093⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5093 u91 91),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1692 65),(R Z5810 u63 63),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2503 u128 128),Z6914,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3546,(R (R Z7790 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5326 u63 63) u91 91),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u102 Z1964 102),Z6086,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2714,Z7173,Z2714,Z2714⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28869 ok28869)
