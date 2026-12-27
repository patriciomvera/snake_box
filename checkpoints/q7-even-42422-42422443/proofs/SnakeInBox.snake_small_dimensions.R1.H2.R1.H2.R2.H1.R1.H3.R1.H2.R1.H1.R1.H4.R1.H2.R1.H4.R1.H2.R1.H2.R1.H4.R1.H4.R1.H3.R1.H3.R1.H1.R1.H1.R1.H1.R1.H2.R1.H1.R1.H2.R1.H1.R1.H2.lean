import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s21820 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14362402902) (lf 286725) (lf 286725)) (node (lf 90671650296583557193433100) (lf 138003474382860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793800333) (lf 7674701309857208188966) (lf 121509793800333) (lf 121509793800333)) (lf 2056419)) (node (node (lf 918813498284261508) (lf 837765194645454894) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691405347) (lf 1044959921273897028) (lf 3691405347) (lf 3691405347)) (lf 52232775720983) (lf 16980484285)) (node (node (lf 1253401) (lf 1117010363385823286) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 792711602964217870) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 193520556818520) (lf 3424565)) (node (node (lf 125906229502117) (lf 126458199326806) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151012419) (lf 120956345597974) (lf 56630151012419) (lf 56630151012419)) (lf 1941731) (lf 3408241))) (node (node (node (lf 565253) (lf 16912449541) (lf 565253) (lf 565253)) (node (lf 103915460010125) (lf 1022435872735952918) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300615) (lf 855780692532379696) (lf 114912858300615) (lf 114912858300615)) (lf 7852433461)) (node (node (lf 7600842263877932630150) (lf 927837187193028654) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973740197) (lf 7010402336126691033100) (lf 101716973740197) (lf 101716973740197)) (lf 118211594469526) (lf 3195139)) (node (node (lf 14564139161) (lf 918836586081779770) (lf 14564139161) (lf 14564139161)) (node (lf 68723570810925) (lf 990906276760911886) (lf 68723570810925) (lf 68723570810925)) (lf 130307766132901) (lf 3260743)) (node (node (lf 783718705347707014) (lf 16912449632) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286983) (lf 990906277297782806) (lf 5973286983) (lf 5973286983)) (lf 7584194637) (lf 3449251))) (node (node (node (lf 204807) (lf 117658348077086) (lf 204807) (lf 204807)) (node (lf 91277957943850287122137102) (lf 124809335046180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434569) (lf 990906279579484216) (lf 62127843434569) (lf 62127843434569)) (lf 7986667575)) (node (node (lf 1712273) (lf 119858847760436) (lf 1712273) (lf 1712273)) (node (lf 34638441930803) (lf 990888684440387596) (lf 34638441930803) (lf 34638441930803)) (lf 136354006106264) (lf 3211535)) (node (node (lf 52228882882575) (lf 113263388508236) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823216672815) (lf 8560036929110215540756) (lf 69823216672815) (lf 69823216672815)) (lf 1044962122311188646) (lf 3359063)) (node (node (lf 11879653543) (lf 139654889193596) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 855785088431357978) (lf 1663051) (lf 1663051)) (lf 8523751535) (lf 3441023))) (node (node (node (lf 1138699) (lf 119858310889516) (lf 1138699) (lf 1138699)) (node (lf 62125695688721) (lf 101161714303032) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107619411) (lf 990906279982137406) (lf 6107619411) (lf 6107619411)) (lf 1040507)) (node (node (lf 810731505810817156) (lf 12482723894) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 990900779068473356) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 53332690034775) (lf 3309861)) (node (node (lf 12013838499) (lf 13825343566) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 846758100114833428) (lf 14161584323) (lf 14161584323)) (lf 1049465172316979368) (lf 3514795)) (node (node (lf 3959775243) (lf 1144027563506270286) (lf 3959775243) (lf 3959775243)) (node (lf 14698504331) (lf 118753564753946) (lf 14698504331) (lf 14698504331)) (lf 62129454063665) (lf 442375)))) (node (node (node (node (lf 548875) (lf 1089632) (lf 548875) (lf 548875)) (node (lf 90673421238059478307602444) (lf 1022424877082640398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707800064226900869260) (lf 936839988267057190) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1859763)) (node (node (lf 43433863667727) (lf 11677630510) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170899) (lf 1044959922079203408) (lf 12148170899) (lf 12148170899)) (lf 47834326425623) (lf 14093884496544902529118)) (node (node (lf 3825410069) (lf 12482936890) (lf 3825410069) (lf 3825410069)) (node (lf 1126004373065261234) (lf 990883187016384526) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 843875) (lf 3178809)) (node (node (lf 8412526040113556504708) (lf 139652339056726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 990888685111476246) (lf 127008023060679) (lf 127008023060679)) (lf 1958115) (lf 3506545))) (node (node (node (lf 1613957) (lf 17046741118) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486564) (lf 101161713991706) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967695) (lf 972874282844225584) (lf 131405666967695) (lf 131405666967695)) (lf 16980549861)) (node (node (lf 5435957263) (lf 981880382721572910) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447589) (lf 8559955859918876213260) (lf 103916265447589) (lf 103916265447589)) (lf 53332287348809) (lf 3326211)) (node (node (lf 3959644171) (lf 8043744288718243676218) (lf 3959644171) (lf 3959644171)) (node (lf 139100906021045) (lf 7010438369321756573716) (lf 139100906021045) (lf 139100906021045)) (lf 9003056068993060733092) (lf 3391821)) (node (node (lf 1035923583015338118) (lf 136354743648356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047094345) (lf 1044917583902130198) (lf 7047094345) (lf 7047094345)) (lf 7315693613) (lf 3187075))) (node (node (node (lf 1253511) (lf 10604118046) (lf 1253511) (lf 1253511)) (node (lf 96218744414351) (lf 1022421580158320678) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 120958627856440) (lf 62128917192777) (lf 62128917192777)) (lf 13872496543863466164280)) (node (node (lf 1812111379) (lf 12080513076) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 990893082486964236) (lf 34638307680295) (lf 34638307680295)) (lf 12765696388194831515674) (lf 3326223)) (node (node (lf 105014031999119) (lf 13690994764) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866543) (lf 7674638249566820237332) (lf 140200551866543) (lf 140200551866543)) (lf 66527500755045) (lf 3359067)) (node (node (lf 12416524453) (lf 963882477960216652) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 936852081955274778) (lf 6107553867) (lf 6107553867)) (lf 7449927759) (lf 1105925))) (node (node (node (lf 11476770955) (lf 11543642156) (lf 11476770955) (lf 11476770955)) (node (lf 97318524526761) (lf 972880880249536572) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698569923) (lf 990906280384790596) (lf 14698569923) (lf 14698569923)) (lf 2089211)) (node (node (lf 47832447000599) (lf 13825065014) (lf 47832447000599) (lf 47832447000599)) (node (lf 136901614280873) (lf 972854491634925580) (lf 136901614280873) (lf 136901614280873)) (lf 53332690001999) (lf 3375405)) (node (node (lf 8338730055520019054755) (lf 14362001492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 990896381558767636) (lf 1613893) (lf 1613893)) (lf 909421) (lf 3457381)) (node (node (lf 11611234443) (lf 981902372954128470) (lf 11611234443) (lf 11611234443)) (node (lf 12248998395249496195084) (lf 6936768495413189017636) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 13577312605488510795824) (lf 12482723847)))) (node (node (node (node (lf 1335435) (lf 15301640199) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 1022424877485293588) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 7010609521500759752752) (lf 1695823) (lf 1695823)) (lf 8121131109)) (node (node (lf 96217938927759) (lf 125356003328046) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 124809066037336) (lf 1482805) (lf 1482805)) (lf 103367511405016791359471638) (lf 115457101795695841518534718)) (node (node (lf 1253527) (lf 125356808634426) (lf 1253527) (lf 1253527)) (node (lf 1548349) (lf 990893082621181966) (lf 1548349) (lf 1548349)) (lf 1859747) (lf 3391803)) (node (node (lf 56628003266595) (lf 14630649946) (lf 56628003266595) (lf 56628003266595)) (node (lf 127008023109831) (lf 828744801116946454) (lf 127008023109831) (lf 127008023109831)) (lf 1859787) (lf 3424627))) (node (node (node (lf 319495) (lf 113257214492679) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 118753900298266) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936862535504150670) (lf 7674692312553558081592) (lf 936862535504150670) (lf 936862535504150670)) (lf 8121147495)) (node (node (lf 9731956877) (lf 12080037940) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 120955674509324) (lf 134702591025301) (lf 134702591025301)) (lf 103971162662587912732344344) (lf 3383707)) (node (node (lf 4093861909) (lf 981886980865081402) (lf 4093861909) (lf 4093861909)) (node (lf 138551150198964) (lf 120956211380244) (lf 138551150198964) (lf 138551150198964)) (lf 108203214782563847118798918) (lf 3440975)) (node (node (lf 3825541159) (lf 136354877866086) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 855775192826560538) (lf 14564270279) (lf 14564270279)) (lf 16980484325) (lf 3416479))) (node (node (node (lf 1384581) (lf 810742498443296812) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651750) (lf 1022424879364341808) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912791199888) (lf 855787289602146364) (lf 114912791199888) (lf 114912791199888)) (lf 16712114393)) (node (node (lf 14161191059) (lf 918833286473154612) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 7969840193544191967244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 137453719216330) (lf 3227927)) (node (node (lf 1294488) (lf 136353133035596) (lf 1294488) (lf 1294488)) (node (lf 139650796044462) (lf 7010591491709087449108) (lf 139650796044462) (lf 139650796044462)) (lf 66528037642341) (lf 3490139)) (node (node (lf 15637881001) (lf 8043744299713359953998) (lf 15637881001) (lf 15637881001)) (node (lf 13893214411) (lf 936853181466918938) (lf 13893214411) (lf 13893214411)) (lf 7449731119) (lf 918828887084204039))) (node (node (node (lf 909820592747806859) (lf 918828888426643500) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 97318457409680) (lf 1044959920737026108) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972254741) (lf 972891875030270032) (lf 48933972254741) (lf 48933972254741)) (lf 1711436586065756268)) (node (node (lf 84023517438318590189256710) (lf 786486) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136351858458776) (lf 6124985643284297842702) (lf 136351858458776) (lf 136351858458776)) (lf 53332689936415) (lf 3359023)) (node (node (lf 88253503491431971867082756) (lf 15435874388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907571876035) (lf 990900779605344276) (lf 125907571876035) (lf 125907571876035)) (lf 909411) (lf 3424615)) (node (node (lf 12550758563) (lf 1035945569556414550) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531337228) (lf 846766896207855652) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 974931) (lf 13691297868)))) (node (node (node (node (lf 7158066364012550996100) (lf 1089648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 1044959918052671508) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 7231979457584931782704) (lf 52232104501263) (lf 52232104501263)) (lf 8389566549)) (node (node (lf 113811198697611) (lf 138550143057966) (lf 113811198697611) (lf 113811198697611)) (node (lf 31339638464533) (lf 16846127198) (lf 31339638464533) (lf 31339638464533)) (lf 118211661586583) (lf 2081020)) (node (node (lf 12416393365) (lf 138550948364346) (lf 12416393365) (lf 12416393365)) (node (lf 4094124077) (lf 990896381156114446) (lf 4094124077) (lf 4094124077)) (lf 107598678076773038304280612) (lf 3522875)) (node (node (lf 88859811084653856798556166) (lf 15301640288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093574) (lf 990896381692985366) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1663147) (lf 3252619))) (node (node (node (lf 1368199) (lf 95668115193886) (lf 1368199) (lf 1368199)) (node (lf 34637904994319) (lf 1022418281489170468) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071970524325265550) (lf 8560136028093227171896) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8523800663)) (node (node (lf 1187981) (lf 112162266251316) (lf 1187981) (lf 1187981)) (node (lf 9002857885867424759956) (lf 7010510422517748121612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 136354006221000) (lf 3260681)) (node (node (lf 1302559) (lf 1026922977138868282) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 6936714443421567451156) (lf 34638576148527) (lf 34638576148527)) (lf 128108608413863) (lf 3424597)) (node (node (lf 3825606697) (lf 16912449648) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 936845484885409818) (lf 15638012101) (lf 15638012101)) (lf 16980484269) (lf 3539325))) (node (node (node (lf 1384601) (lf 112161729380396) (lf 1384601) (lf 1384601)) (node (lf 8781505959233624260750) (lf 1022424879901212728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 990906279847919676) (lf 5839167571) (lf 5839167571)) (lf 16711884985)) (node (node (lf 1220629) (lf 98963563479092) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 7969849200743446724620) (lf 31339772813337) (lf 31339772813337)) (lf 14832845004) (lf 3522851)) (node (node (lf 2617548835) (lf 117661569302606) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 7231970434992514236436) (lf 5033730115) (lf 5033730115)) (lf 136904835899593) (lf 3408225)) (node (node (lf 3154468899) (lf 981897974907617358) (lf 3154468899) (lf 3154468899)) (node (lf 13893198019) (lf 120959567183898) (lf 13893198019) (lf 13893198019)) (lf 17114718415) (lf 1144008871808172039))) (node (node (node (lf 81000834017446539126980612) (lf 810743596075876398) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 1022431477776384068) (lf 3691421747) (lf 3691421747)) (lf 12544308434414017740820) (lf 14020088513050675347516)) (node (node (lf 118208171548823) (lf 16643981366) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558541550665770) (lf 990873291411587086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 69825364451407) (lf 3244337)) (node (node (lf 125905692565667) (lf 17046683732) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 972858889681436692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 811051) (lf 3457387)) (node (node (lf 33538393350181) (lf 124805710831654) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 792724800190939174) (lf 121510062301381) (lf 121510062301381)) (lf 111830139851395718072385586) (lf 688133))))) (node (node (node (node (node (lf 286727) (lf 14630469637) (lf 286727) (lf 286727)) (node (lf 90673421238059478307651620) (lf 1044959917515800588) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629901) (lf 990896382766727206) (lf 130306960629901) (lf 130306960629901)) (lf 2056403)) (node (node (lf 918828891447050372) (lf 9371783754641110941742) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959840803) (lf 1022435875957178438) (lf 3959840803) (lf 3959840803)) (lf 65426915254343) (lf 16980353213)) (node (node (lf 1677910037) (lf 139646433230902) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559987) (lf 828740400520052750) (lf 105016045559987) (lf 105016045559987)) (lf 193520556818512) (lf 3522869)) (node (node (lf 6641602578041397330052) (lf 14362214486) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 738672808569372694) (lf 56630687948871) (lf 56630687948871)) (lf 2056429) (lf 3441009))) (node (node (node (lf 1155205) (lf 16912449543) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 124804636852246) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 990906279042613296) (lf 114912858300559) (lf 114912858300559)) (lf 16980582645)) (node (node (lf 1187857) (lf 927837188266770478) (lf 1187857) (lf 1187857)) (node (lf 103915996995749) (lf 990869992742436876) (lf 103915996995749) (lf 103915996995749)) (lf 1777753) (lf 3227907)) (node (node (lf 3959676955) (lf 927843784262795322) (lf 3959676955) (lf 3959676955)) (node (lf 8389107765) (lf 936826794127523854) (lf 8389107765) (lf 8389107765)) (lf 128108474179749) (lf 3342663)) (node (node (lf 8486285992611741450374) (lf 17046683744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 936831192174034966) (lf 5436416069) (lf 5436416069)) (lf 7584194605) (lf 3473785))) (node (node (node (lf 598023) (lf 119857371365406) (lf 598023) (lf 598023)) (node (lf 91277957943849737030778894) (lf 1022413883576811558) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192783) (lf 936849883871707192) (lf 62128917192783) (lf 62128917192783)) (lf 2039929)) (node (node (lf 14027202705) (lf 12080382004) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930791) (lf 792710506539778060) (lf 34638441930791) (lf 34638441930791)) (lf 12765696389844703002698) (lf 3244303)) (node (node (lf 10671546511) (lf 13690896460) (lf 10671546511) (lf 10671546511)) (node (lf 69823216672799) (lf 6789194534027151147028) (lf 69823216672799) (lf 69823216672799)) (lf 1071983720075411622) (lf 3408215)) (node (node (lf 12416524455) (lf 7896134317226884448332) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 120958627545114) (lf 5302231115) (lf 5302231115)) (lf 7584211023) (lf 3473791))) (node (node (node (lf 1006739467) (lf 11543511084) (lf 1006739467) (lf 1006739467)) (node (lf 11215841098488869093392) (lf 1022421581634715708) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 936853182406590526) (lf 14698602707) (lf 14698602707)) (lf 1007707)) (node (node (lf 98966046916740) (lf 102261024309302) (lf 98966046916740) (lf 98966046916740)) (node (lf 11511308765289750364184) (lf 990906276626694156) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 53332690034767) (lf 3162407)) (node (node (lf 11476983971) (lf 136353267253326) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 8560136008302017871892) (lf 13624729795) (lf 13624729795)) (lf 9150634525732254580904) (lf 3375461)) (node (node (lf 11745468587) (lf 1026933972255146062) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 14764720154) (lf 1679437) (lf 1679437)) (lf 13577312605488510992464) (lf 1105974)))) (node (node (node (node (lf 286739) (lf 1106016) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 1022407285298987028) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 972868785286086694) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1728691)) (node (node (lf 81604190059559036492267526) (lf 117659421818926) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550824099) (lf 120960775381080) (lf 12550824099) (lf 12550824099)) (lf 52232641372183) (lf 14093884496544902529086)) (node (node (lf 5972893717) (lf 117660227125306) (lf 5972893717) (lf 5972893717)) (node (lf 1126004373065261226) (lf 747675609777618958) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 1876195) (lf 3277113)) (node (node (lf 8412526040113757855876) (lf 14630518874) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118211393151171) (lf 792716004097916950) (lf 118211393151171) (lf 118211393151171)) (lf 2056431) (lf 3539313))) (node (node (node (lf 1105927) (lf 17046683655) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 103360737280026) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 120958090985520) (lf 113813078204559) (lf 113813078204559)) (lf 16980549813)) (node (node (lf 3288473613) (lf 9371927869829187059758) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 7010438364923710062604) (lf 103916265447573) (lf 103916265447573)) (lf 66526963769431) (lf 3416479)) (node (node (lf 6107389979) (lf 963872581281824826) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021037) (lf 990874391325884436) (lf 139100906021037) (lf 139100906021037)) (lf 9003074083391570215076) (lf 3440973)) (node (node (lf 1384489) (lf 138553766936676) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 846766893925957658) (lf 7047159881) (lf 7047159881)) (lf 8389501005) (lf 3219847))) (node (node (node (lf 1646727) (lf 9372062969021915398174) (lf 1646727) (lf 1646727)) (node (lf 105015105872015) (lf 1022424878693253158) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858316945) (lf 7674701321951836094524) (lf 114912858316945) (lf 114912858316945)) (lf 13872496543863466033208)) (node (node (lf 1812127763) (lf 136351522422836) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680279) (lf 828739303558807564) (lf 34638307680279) (lf 34638307680279)) (lf 121510733439179) (lf 3195157)) (node (node (lf 104464276177038) (lf 125358016593996) (lf 104464276177038) (lf 104464276177038)) (node (lf 140200551866527) (lf 990888684977258516) (lf 140200551866527) (lf 140200551866527)) (lf 57731273498697) (lf 3391835)) (node (node (lf 15637749925) (lf 981896876469731404) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 972880879511109658) (lf 6107521091) (lf 6107521091)) (lf 7449927727) (lf 8926396423))) (node (node (node (lf 13624254603) (lf 136350985551916) (lf 13624254603) (lf 13624254603)) (node (lf 97318524526737) (lf 972880881860149308) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698569875) (lf 990906280519008326) (lf 14698569875) (lf 14698569875)) (lf 2056411)) (node (node (lf 47832446984211) (lf 688182) (lf 47832446984211) (lf 47832446984211)) (node (lf 136901614280857) (lf 120955675066380) (lf 136901614280857) (lf 136901614280857)) (lf 69825498701911) (lf 3440941)) (node (node (lf 1351717) (lf 14630469716) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 855765299369590804) (lf 55530505183301) (lf 55530505183301)) (lf 893027) (lf 3506533)) (node (node (lf 11745452195) (lf 981902374027870294) (lf 11745452195) (lf 11745452195)) (node (lf 100344827885064449117683724) (lf 792723700679311396) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 974965) (lf 12483354682)))) (node (node (node (node (lf 1597579) (lf 15435874309) (lf 1597579) (lf 1597579)) (node (lf 103915460059277) (lf 936830092997951508) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784583) (lf 7969840213335401267248) (lf 52232238784583) (lf 52232238784583)) (lf 8121131093)) (node (node (lf 113810124972175) (lf 126455514972206) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638579221) (lf 118755510960216) (lf 31339638579221) (lf 31339638579221)) (lf 119311441748167) (lf 17114718399)) (node (node (lf 12416393367) (lf 126456320278586) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504365) (lf 828740403070435342) (lf 33539064504365) (lf 33539064504365)) (lf 1876069) (lf 3440955)) (node (node (lf 56628540137507) (lf 136354072559706) (lf 56628540137507) (lf 56628540137507)) (node (lf 7896134315035445444742) (lf 7010609507207108591638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1859755) (lf 3473779))) (node (node (node (lf 581639) (lf 125351842578439) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 15235514394) (lf 1433647) (lf 1433647)) (node (lf 8781587041621250719886) (lf 7969840217733447778360) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8121147479)) (node (node (lf 1187983) (lf 102266661453876) (lf 1187983) (lf 1187983)) (node (lf 103915996881045) (lf 1044912086343434252) (lf 103915996881045) (lf 103915996881045)) (lf 103972048137830297584074776) (lf 3178761)) (node (node (lf 4093861901) (lf 9298140900131284402234) (lf 4093861901) (lf 4093861901)) (node (lf 138551150198956) (lf 81370168901652) (lf 138551150198956) (lf 138551150198956)) (lf 108203214782563847118798886) (lf 3457359)) (node (node (lf 3288670245) (lf 138553901154406) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 120957419438106) (lf 15638012103) (lf 15638012103)) (lf 15906676941) (lf 3441021))) (node (node (node (lf 1253521) (lf 11543167020) (lf 1253521) (lf 1253521)) (node (lf 8781442908838841073806) (lf 972874283179769904) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912791167120) (lf 990899682778054716) (lf 114912791167120) (lf 114912791167120)) (lf 16712114361)) (node (node (lf 12013723795) (lf 927840485727911988) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 990895281510252556) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1126020867820241098) (lf 3277079)) (node (node (lf 1294480) (lf 138552156323916) (lf 1294480) (lf 1294480)) (node (lf 139650796044446) (lf 990893083023835156) (lf 139650796044446) (lf 139650796044446)) (lf 62129454227529) (lf 3539291)) (node (node (lf 1400875) (lf 963883576398102606) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 120959030247450) (lf 13758980291) (lf 13758980291)) (lf 17114718439) (lf 1026915279751708679))) (node (node (node (lf 1155085) (lf 927836088755142700) (lf 1155085) (lf 1155085)) (node (lf 97318457376912) (lf 1022424880303865918) (lf 97318457376912) (lf 97318457376912)) (node (lf 12544308436063486623812) (lf 120960238469200) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 14020088513050675347516)) (node (node (lf 84023517546404981246148614) (lf 15301640246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136351858360472) (lf 6493920524759159963662) (lf 136351858360472) (lf 136351858360472)) (lf 52232909938767) (lf 3440943)) (node (node (lf 88255274378863047984037892) (lf 917588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 990906277163565076) (lf 125907840311491) (lf 125907840311491)) (lf 909387) (lf 3457383)) (node (node (lf 12550758539) (lf 1144034160576036954) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 990906278237306916) (lf 114912724082885) (lf 114912724082885)) (lf 974899) (lf 13690830855)))) (node (node (node (node (lf 106501) (lf 917511) (lf 106501) (lf 106501)) (node (lf 103915728511117) (lf 1022420479572934678) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 7305766433879904206896) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8389566517)) (node (node (lf 113811198828687) (lf 139649654702126) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538661720085) (lf 127558584336488) (lf 33538661720085) (lf 33538661720085)) (lf 118761685926086) (lf 2081016)) (node (node (lf 14563877013) (lf 139650460008506) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860077) (lf 882783598598979598) (lf 68723570860077) (lf 68723570860077)) (lf 107598382910851810972958756) (lf 3350935)) (node (node (lf 127004935774371) (lf 15435874400) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486466157489704943750) (lf 855766398881218582) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9224444023323630321834) (lf 3375481))) (node (node (node (lf 1630343) (lf 102265185058846) (lf 1630343) (lf 1630343)) (node (lf 34637770711055) (lf 1022420480512458788) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 7674701319752812838968) (lf 1712209) (lf 1712209)) (lf 8523800631)) (node (node (lf 11879456909) (lf 113261777895476) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 6936768482219049484300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 119311374549144) (lf 3293449)) (node (node (lf 17044242358287) (lf 1135009369001164858) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576148511) (lf 7010501419716539875348) (lf 34638576148511) (lf 34638576148511)) (lf 131407143297191) (lf 3473749)) (node (node (lf 7046832169) (lf 17046683760) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 120958090608666) (lf 14564335817) (lf 14564335817)) (lf 15906480301) (lf 3359103))) (node (node (node (lf 1646745) (lf 113261241024556) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 972878681226281016) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 990910677894496316) (lf 6107603027) (lf 6107603027)) (lf 136904835801273)) (node (node (lf 5704687637) (lf 9371972909123995729972) (lf 5704687637) (lf 5704687637)) (node (lf 66524279136309) (lf 990896381021896716) (lf 66524279136309) (lf 66524279136309)) (lf 16913244378) (lf 3178789)) (node (node (lf 87650737709102135901454371) (lf 119860592590926) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5570617411) (lf 7674692292762348781588) (lf 5570617411) (lf 5570617411)) (lf 136904835899561) (lf 3440993)) (node (node (lf 3959808043) (lf 981897975981359182) (lf 3959808043) (lf 3959808043)) (node (lf 14698537163) (lf 120960238354458) (lf 14698537163) (lf 14698537163)) (lf 17114718383) (lf 12080021509))) (node (node (node (lf 112711552835723) (lf 11677384750) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959857203) (lf 1022435875822960708) (lf 3959857203) (lf 3959857203)) (lf 12544308436063486509076) (lf 16980549853)) (node (node (lf 118208171532435) (lf 16912449590) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550665754) (lf 666610816484802574) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 69825364418639) (lf 3309873)) (node (node (lf 125906229436579) (lf 119861129461846) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 120956211937300) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 614443) (lf 3506539)) (node (node (lf 26941055082509) (lf 1022424876948422668) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 7010609516003201613862) (lf 130306155323589) (lf 130306155323589)) (lf 2007267) (lf 688135))))) (node (node (node (node (node (lf 155659) (lf 14630469639) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651596) (lf 1022408384407977998) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 891803991993270310) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056371)) (node (node (lf 918828891648401540) (lf 112161863598126) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550840499) (lf 124807858077766) (lf 12550840499) (lf 12550840499)) (lf 48934106488855) (lf 9335178535360133824700)) (node (node (lf 3825410071) (lf 112162668904506) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648939) (lf 855761998686928910) (lf 103916399648939) (lf 103916399648939)) (lf 193520556769360) (lf 3359031)) (node (node (lf 8412490009117514285188) (lf 136353804124246) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 747680007824130070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941707) (lf 3457393))) (node (node (node (lf 1220741) (lf 16912539772) (lf 1220741) (lf 1220741)) (node (lf 130304812884109) (lf 137998776385558) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967751) (lf 936845485825196080) (lf 131405666967751) (lf 131405666967751)) (lf 16712114405)) (node (node (lf 1140973581) (lf 9371873826633658515502) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995733) (lf 6936642381429482881036) (lf 103915996995733) (lf 103915996995733)) (lf 53332287348821) (lf 3260675)) (node (node (lf 6107160603) (lf 927843785336537146) (lf 6107160603) (lf 6107160603)) (node (lf 8389107757) (lf 972855591146553358) (lf 8389107757) (lf 8389107757)) (lf 9003074085041039229124) (lf 3244363)) (node (node (lf 1035920284480454790) (lf 126459138850916) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028805) (lf 972859989193064470) (lf 7047028805) (lf 7047028805)) (lf 8389501029) (lf 3506553))) (node (node (node (lf 79791760605869320014184452) (lf 10603986974) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155303) (lf 1022418281623388198) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418185) (lf 990910677626060856) (lf 62127843418185) (lf 62127843418185)) (lf 66527500640313)) (node (node (lf 1204243) (lf 125356405981236) (lf 1204243) (lf 1204243)) (node (lf 34638441930775) (lf 6936804511016068513804) (lf 34638441930775) (lf 34638441930775)) (lf 12765696389844703002650) (lf 3260687)) (node (node (lf 12819095703) (lf 117661435084876) (lf 12819095703) (lf 12819095703)) (node (lf 69823216607263) (lf 6936768486617095995412) (lf 69823216607263) (lf 69823216607263)) (lf 1908841) (lf 3424599)) (node (node (lf 15637749927) (lf 8043708269816829296716) (lf 15637749927) (lf 15637749927)) (node (lf 5167996995) (lf 101161378447386) (lf 5167996995) (lf 5167996995)) (lf 7584210991) (lf 3506559))) (node (node (node (lf 1812062219) (lf 125355869110316) (lf 1812062219) (lf 1812062219)) (node (lf 91882494582086001678942224) (lf 1022425979681292348) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 990910678028714046) (lf 14430134467) (lf 14430134467)) (lf 1007675)) (node (node (lf 98966248267908) (lf 102262098051126) (lf 98966248267908) (lf 98966248267908)) (node (lf 94300641405253634983526424) (lf 936825694615896076) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 69825498701915) (lf 3227943)) (node (node (lf 12013854883) (lf 138552290541646) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 7674701299961603538964) (lf 14161600707) (lf 14161600707)) (lf 1117020816129196200) (lf 3391845)) (node (node (lf 11611234467) (lf 139646433230932) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 127558113624090) (lf 44535388872717) (lf 44535388872717)) (lf 13577312605488510992432) (lf 7516635143)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301640197) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511147) (lf 1022418280415428628) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854107422429315212) (lf 120957419896870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1126034062429536434)) (node (node (lf 81605370651179753903570950) (lf 119858445107246) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550824083) (lf 124809335472216) (lf 12550824083) (lf 12550824083)) (lf 103367511432038939215151174) (lf 14093884496544902398014)) (node (node (lf 5973155865) (lf 119859250413626) (lf 5973155865) (lf 5973155865)) (node (lf 1126003273486450858) (lf 990888684574605326) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1892579) (lf 3309881)) (node (node (lf 1368103) (lf 125358956118106) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 6936804516513626652694) (lf 127007486173379) (lf 127007486173379)) (lf 1958091) (lf 3359091))) (node (node (node (lf 122887) (lf 17046757502) (lf 122887) (lf 122887)) (node (lf 8707709976289488486540) (lf 124807186710554) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532684431) (lf 1044931877553291312) (lf 131405532684431) (lf 131405532684431)) (lf 16443547829)) (node (node (lf 5435957261) (lf 95665028595758) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 990874390789013516) (lf 101716973625493) (lf 101716973625493)) (lf 53332287348761) (lf 3449251)) (node (node (lf 50031738740763) (lf 963872582355566650) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100905971885) (lf 828743699054936084) (lf 139100905971885) (lf 139100905971885)) (lf 1892455) (lf 3457357)) (node (node (lf 2751782949) (lf 139653278580836) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 120957285203994) (lf 13490512069) (lf 13490512069)) (lf 8389500973) (lf 3375485))) (node (node (node (lf 1187973) (lf 95669054717996) (lf 1187973) (lf 1187973)) (node (lf 131403384938639) (lf 1022420481317765168) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912791199944) (lf 7969849227131725791292) (lf 114912791199944) (lf 114912791199944)) (lf 13872496542763149099064)) (node (node (lf 10134659219) (lf 138550545711156) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 7010609501709550452748) (lf 34638307581975) (lf 34638307581975)) (lf 1126020867820241098) (lf 3162391)) (node (node (lf 10604445840) (lf 126457528238156) (lf 10604445840) (lf 10604445840)) (node (lf 140200551768223) (lf 792714904586289172) (lf 140200551768223) (lf 140200551768223)) (lf 66528037642343) (lf 3440987)) (node (node (lf 12416589993) (lf 9150611993433217990732) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 120958896013338) (lf 6107521035) (lf 6107521035)) (lf 8523735119) (lf 86868935032839))) (node (node (node (lf 11476787339) (lf 138550008840236) (lf 11476787339) (lf 11476787339)) (node (lf 797232803100295312) (lf 124809335242812) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 981902380672499858) (lf 120959567380550) (lf 981902380672499858) (lf 981902380672499858)) (lf 2056379)) (node (node (lf 47832447049751) (lf 14362001462) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716906541208) (lf 1044956069225103372) (lf 101716906541208) (lf 101716906541208)) (lf 53332690001951) (lf 3457325)) (node (node (lf 55528894275619) (lf 786516) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 990899680093700116) (lf 55531042086981) (lf 55531042086981)) (lf 893003) (lf 3359079)) (node (node (lf 12550791339) (lf 9371927891819419615318) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386380) (lf 7010591500505180471332) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 958547) (lf 102262098051079)))) (node (node (node (node (lf 1335443) (lf 15435874311) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 124809334915092) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 990895283926171696) (lf 44535523106831) (lf 44535523106831)) (lf 8121131061)) (node (node (lf 113811198713999) (lf 11677859886) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538930286629) (lf 1044959922616074328) (lf 33538930286629) (lf 33538930286629)) (lf 119311441748119) (lf 140204511707326)) (node (node (lf 14563877015) (lf 12483166266) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 7010609502809062080526) (lf 4094124085) (lf 4094124085)) (lf 57731139018789) (lf 3473723)) (node (node (lf 56628540203047) (lf 138553095848026) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 990895282181341206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056395) (lf 3506547))) (node (node (node (lf 1171591) (lf 126451354222599) (lf 1171591) (lf 1171591)) (node (lf 34637904994343) (lf 16846127130) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074416656526) (lf 990895284463042616) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8121147447)) (node (node (lf 11879456911) (lf 8043618184630142189620) (lf 11879456911) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 6936714439023520940044) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 136903762043081) (lf 3211529)) (node (node (lf 4093812749) (lf 102262098362426) (lf 4093812749) (lf 4093812749)) (node (lf 138551150149804) (lf 1044916484389945364) (lf 138551150149804) (lf 138551150149804)) (lf 108203214782563297027211302) (lf 3375445)) (node (node (lf 3825541157) (lf 139653412798566) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 846773490995822618) (lf 14027399365) (lf 14027399365)) (lf 15906676909) (lf 3473789))) (node (node (node (lf 1384593) (lf 102266124582956) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651726) (lf 124809335144496) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912656949392) (lf 891816086621175868) (lf 114912656949392) (lf 114912656949392)) (lf 16712016089)) (node (node (lf 14161207443) (lf 9150512901047276126260) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 846753702068322316) (lf 1515577) (lf 1515577)) (lf 137453652033738) (lf 3293463)) (node (node (lf 10604445840) (lf 139651667968076) (lf 10604445840) (lf 10604445840)) (node (lf 139650795946142) (lf 8560117993903508357140) (lf 139650795946142) (lf 139650795946142)) (lf 136904835916005) (lf 3318163)) (node (node (lf 3154485291) (lf 963883577471844430) (lf 3154485291) (lf 3154485291)) (node (lf 14698520779) (lf 104459913379866) (lf 14698520779) (lf 14698520779)) (lf 16040911055) (lf 1035922479140667399))) (node (node (node (lf 3020005387) (lf 1135001672419770412) (lf 3020005387) (lf 3020005387)) (node (lf 97318323159184) (lf 138003474792510) (lf 97318323159184) (lf 97318323159184)) (node (lf 12544182333624451366932) (lf 120960775340120) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1711436586065756220)) (node (node (lf 84023517546408279848181766) (lf 15435874358) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1531963) (lf 6789068429939049660430) (lf 1531963) (lf 1531963)) (lf 69825364451415) (lf 3457327)) (node (node (lf 88255274414891845003001860) (lf 16643981396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 936830092662407188) (lf 125907840344261) (lf 125907840344261)) (lf 909355) (lf 3359083)) (node (node (lf 1417261) (lf 9372063002007264231514) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 6936768496512700645414) (lf 114912724082829) (lf 114912724082829)) (lf 811091) (lf 13691314252)))) (node (node (node (node (lf 172037) (lf 1106032) (lf 172037) (lf 172037)) (node (lf 130304812916909) (lf 1022424877619511318) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465358) (lf 7969849220534656024624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852564565)) (node (node (lf 6420178585566483398790) (lf 7896134300734210031662) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337364) (lf 6124958620587021942796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 118761685926038) (lf 2064632)) (node (node (lf 1515673) (lf 7600977394952135344186) (lf 1515673) (lf 1515673)) (node (lf 8389107771) (lf 990900779202691086) (lf 8389107771) (lf 8389107771)) (lf 107598678076771388835266596) (lf 3547567)) (node (node (lf 127005338443943) (lf 917600) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528773) (lf 882787996645490710) (lf 4899528773) (lf 4899528773)) (lf 7584194661) (lf 3408249))) (node (node (node (lf 57349) (lf 112160789856286) (lf 57349) (lf 57349)) (node (lf 91277957943850287122169894) (lf 1022424878559035428) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 882806688343162936) (lf 53331750412365) (lf 53331750412365)) (lf 7986798679)) (node (node (lf 14026940557) (lf 12080283700) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 7010555458514021908492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 136354006220952) (lf 3195149)) (node (node (lf 34636696870935) (lf 1144016568390123578) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216705591) (lf 7010510426915794632724) (lf 69823216705591) (lf 69823216705591)) (lf 1071984270166999238) (lf 3490133)) (node (node (lf 7046897705) (lf 138555109113976) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 96763331870746) (lf 15638077641) (lf 15638077641)) (lf 1957999) (lf 3383707))) (node (node (node (lf 1646761) (lf 11543412780) (lf 1646761) (lf 1646761)) (node (lf 62125695688749) (lf 972878682836893752) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704933443) (lf 972880879913992252) (lf 5704933443) (lf 5704933443)) (lf 1121530463204868280)) (node (node (lf 83418980840614172431630340) (lf 9371981916323250487348) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136297) (lf 855760901323079692) (lf 66524279136297) (lf 66524279136297)) (lf 138553297944780) (lf 3195173)) (node (node (lf 11208532131) (lf 13825212494) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 7969840197942238478356) (lf 13356277955) (lf 13356277955)) (lf 1117020816129425608) (lf 3473761)) (node (node (lf 3154468875) (lf 9371927887421373104206) (lf 3154468875) (lf 3154468875)) (node (lf 13893197963) (lf 114355518177306) (lf 13893197963) (lf 13893197963)) (lf 16040714415) (lf 1144013269854748677))) (node (node (node (lf 112711552868493) (lf 95663954509870) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557187619) (lf 124809335308356) (lf 3557187619) (lf 3557187619)) (lf 1761367) (lf 16980549821)) (node (node (lf 711652314142883974) (lf 17046683702) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178124558541550600218) (lf 675618015739559950) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 53332690018385) (lf 3375413)) (node (node (lf 99517413531813) (lf 14362083414) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878649892996) (lf 1044956069761974292) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 109412288176133264657432618) (lf 3285391)) (node (node (lf 33538393350157) (lf 1022431474018287628) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301325) (lf 990895283255083046) (lf 121510062301325) (lf 121510062301325)) (lf 2007251) (lf 14362001413))))) (node (node (node (node (node (lf 286731) (lf 786437) (lf 286731) (lf 286731)) (node (lf 90673421238057828838834188) (lf 1022420479036063758) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 990906278371524646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1859795)) (node (node (lf 1171471) (lf 113261375242286) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 124809335406672) (lf 12148170915) (lf 12148170915)) (lf 52232641470487) (lf 2089087)) (node (node (lf 5972893719) (lf 113262180548666) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029098) (lf 120955808727054) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 827491) (lf 3424567)) (node (node (lf 8412526037914533249156) (lf 138552827412566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486189767) (lf 7010555464011580047382) (lf 127007486189767) (lf 127007486189767)) (lf 1941675) (lf 3482023))) (node (node (node (lf 1351813) (lf 17046683653) (lf 1351813) (lf 1351813)) (node (lf 6936768500368374268044) (lf 124805710135322) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 990910677089189936) (lf 114912858267791) (lf 114912858267791)) (lf 16712114357)) (node (node (lf 3288473615) (lf 8043744282121173909550) (lf 3288473615) (lf 3288473615)) (node (lf 99517816152213) (lf 666609716973174796) (lf 99517816152213) (lf 99517816152213)) (lf 66526426882133) (lf 3293443)) (node (node (lf 3959644179) (lf 102262098264122) (lf 3959644179) (lf 3959644179)) (node (lf 103916399665325) (lf 120955809284110) (lf 103916399665325) (lf 103916399665325)) (lf 9003074085041039229092) (lf 3375437)) (node (node (lf 1035923583082487942) (lf 15301738596) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973352521) (lf 120956346155030) (lf 5973352521) (lf 5973352521)) (lf 7315693645) (lf 3539321))) (node (node (node (lf 1187975) (lf 125354929586206) (lf 1187975) (lf 1187975)) (node (lf 97318524477583) (lf 1022420480646676518) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 972878680890736696) (lf 62128917192781) (lf 62128917192781)) (lf 13872496543863466164312)) (node (node (lf 1543675923) (lf 126455917625396) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 7010591487311040937996) (lf 31339772698647) (lf 31339772698647)) (lf 12765696389844702937114) (lf 3293455)) (node (node (lf 12819095695) (lf 119860458373196) (lf 12819095695) (lf 12819095695)) (node (lf 105015911243935) (lf 7010555462912068419604) (lf 105015911243935) (lf 105015911243935)) (lf 62129454243941) (lf 3178841)) (node (node (lf 11879653541) (lf 927853680941187148) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 855787287454646298) (lf 6107537483) (lf 6107537483)) (lf 8523735143) (lf 3539327))) (node (node (node (lf 9597722763) (lf 126455380754476) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914795094032) (lf 1022431477239513148) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134419) (lf 120959030509630) (lf 14430134419) (lf 14430134419)) (lf 2072827)) (node (node (lf 1237015) (lf 13690830902) (lf 1237015) (lf 1237015)) (node (lf 11511308765289750265880) (lf 990910674673270796) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 53332690034719) (lf 3260711)) (node (node (lf 12013887651) (lf 139651802185806) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 7969849205141493235732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1117020815994978472) (lf 3424613)) (node (node (lf 12550774955) (lf 125351842578516) (lf 12550774955) (lf 12550774955)) (node (lf 12249124497688531386436) (lf 6789194542823244169252) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 111225344864161882050265136) (lf 12482723845)))) (node (node (node (node (lf 1204363) (lf 15301910628) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 1022420479438716948) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 6936804530807277813808) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389599349)) (node (node (lf 96216999387275) (lf 11677728814) (lf 96216999387275) (lf 96216999387275)) (node (lf 837768498751226002) (lf 118753900347480) (lf 837768498751226002) (lf 837768498751226002)) (lf 103367511432038939215151126) (lf 14093884496544365527102)) (node (node (lf 10268893333) (lf 12483035194) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078634) (lf 6936804512115580141582) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1859779) (lf 3359035)) (node (node (lf 30239724199971) (lf 126458467762266) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023044291) (lf 990893083158052886) (lf 127008023044291) (lf 127008023044291)) (lf 1958059) (lf 3391859))) (node (node (node (lf 188423) (lf 112157702848519) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 124807723647002) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416656582) (lf 7010609525898806263864) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 8523817079)) (node (node (lf 5436219409) (lf 1144009971320225838) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025317) (lf 675616916227932172) (lf 134702591025317) (lf 134702591025317)) (lf 66526963769429) (lf 3514795)) (node (node (lf 1812111373) (lf 981886979791339578) (lf 1812111373) (lf 1812111373)) (node (lf 103916332548268) (lf 846758097832853524) (lf 103916332548268) (lf 103916332548268)) (lf 57731273252903) (lf 3490125)) (node (node (lf 3288670247) (lf 15435956326) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 90166262005786) (lf 14027399367) (lf 14027399367)) (lf 7315497005) (lf 3391869))) (node (node (node (lf 1253509) (lf 98967589650476) (lf 1253509) (lf 1253509)) (node (lf 7010555477762724118670) (lf 1022421580829409328) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 941365585509941392) (lf 990896384243122236) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712114409)) (node (node (lf 12013707411) (lf 139650057355316) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 7674692288364302270476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 137453719216338) (lf 3211543)) (node (node (lf 10604445840) (lf 13691125836) (lf 10604445840) (lf 10604445840)) (node (lf 105015844126878) (lf 6936804515414115024916) (lf 105015844126878) (lf 105015844126878)) (lf 62129454243913) (lf 3473755)) (node (node (lf 15637815465) (lf 113257214541902) (lf 15637815465) (lf 15637815465)) (node (lf 99739700883462732043010058) (lf 103360401735706) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523735087) (lf 11543085061))) (node (node (node (lf 13624270987) (lf 139649520484396) (lf 13624270987) (lf 13624270987)) (node (lf 97318457409704) (lf 138003474776124) (lf 97318457409704) (lf 97318457409704)) (node (lf 48933972369477) (lf 990910679236673616) (lf 48933972369477) (lf 48933972369477)) (lf 2072701)) (node (node (lf 84022336846697872777953286) (lf 14630469686) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136351858458792) (lf 6051198666989325418510) (lf 136351858458792) (lf 136351858458792)) (lf 69825498701903) (lf 3522861)) (node (node (lf 55528894341157) (lf 15301640276) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 882786897133862932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 892971) (lf 3408231)) (node (node (lf 11745452171) (lf 1144031961552781398) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 990895283120865316) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 958515) (lf 13690830853)))) (node (node (node (node (lf 1597603) (lf 917509) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 81370505003028) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784527) (lf 846773493277622320) (lf 52232238784527) (lf 52232238784527)) (lf 8389566565)) (node (node (lf 113810124955787) (lf 136351119769646) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538930286613) (lf 15235514462) (lf 33538930286613) (lf 33538930286613)) (lf 119311441649815) (lf 17114833145)) (node (node (lf 1253525) (lf 136351925076026) (lf 1253525) (lf 1253525)) (node (lf 68723570860085) (lf 990895281644470286) (lf 68723570860085) (lf 68723570860085)) (lf 107598678076773038304280644) (lf 3506491)) (node (node (lf 88858040197222780681601030) (lf 139652607492186) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 7674701301061115166742) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056363) (lf 3539315))) (node (node (node (lf 1237127) (lf 139646433361927) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 127558583386138) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416623758) (lf 846777891324133432) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8523800679)) (node (node (lf 14026940559) (lf 837768494254080052) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 738667311011233804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 136903762043033) (lf 3227913)) (node (node (lf 156134677839884) (lf 1144016568389992506) (lf 156134677839884) (lf 156134677839884)) (node (lf 1564735) (lf 6493992585651732906004) (lf 1564735) (lf 1564735)) (lf 131407277777095) (lf 3391829)) (node (node (lf 7046766629) (lf 16643981424) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 855780690384781338) (lf 14564270277) (lf 14564270277)) (lf 16980484301) (lf 3506557))) (node (node (node (lf 1646737) (lf 837764096207568940) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715618958) (lf 1022420481854636088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 7969930291925018607676) (lf 1728595) (lf 1728595)) (lf 16712016057)) (node (node (lf 945853788350218387) (lf 9298140896832749518900) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339772813353) (lf 7674701295563557027852) (lf 31339772813353) (lf 31339772813353)) (lf 139103053766861) (lf 3522845)) (node (node (lf 1245328) (lf 13825114190) (lf 1245328) (lf 1245328)) (node (lf 4765294659) (lf 7010609506107596963860) (lf 4765294659) (lf 4765294659)) (lf 136904835915977) (lf 3375457)) (node (node (lf 3959791659) (lf 9371909873022863589454) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 120959432949786) (lf 13758980235) (lf 13758980235)) (lf 16040911023) (lf 94565516541959))) (node (node (node (lf 5167751181) (lf 98967723868206) (lf 5167751181) (lf 5167751181)) (node (lf 1466419) (lf 1022425980218163268) (lf 1466419) (lf 1466419)) (lf 12544308436063486623764) (lf 1711436586065690684)) (node (node (lf 118207768879251) (lf 917558) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638710399003) (lf 7010429358823966933006) (lf 34638710399003) (lf 34638710399003)) (lf 52232909938719) (lf 3178801)) (node (node (lf 99517413499043) (lf 16912449620) (lf 99517413499043) (lf 99517413499043)) (node (lf 918844288368394372) (lf 990910675210141716) (lf 918844288368394372) (lf 918844288368394372)) (lf 811083) (lf 3391851)) (node (node (lf 26941055131661) (lf 1035953266137808996) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 990888686185218086) (lf 121509793849485) (lf 121509793849485)) (lf 679987) (lf 13825064965)))) (node (node (node (node (lf 303109) (lf 16643981317) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 1022425977131155478) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 990896383437815856) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7852564533)) (node (node (lf 7600770206283894702214) (lf 8043708253324154880046) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93091568007182266614972436) (lf 6493893502061884063756) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 118761685827734) (lf 3162371)) (node (node (lf 1777817) (lf 918836585008037946) (lf 1777817) (lf 1777817)) (node (lf 4094074925) (lf 891790797853736974) (lf 4094074925) (lf 4094074925)) (lf 130307766132933) (lf 3260741)) (node (node (lf 127005338427555) (lf 16643981408) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 891795195900248086) (lf 5436416071) (lf 5436416071)) (lf 8389533805) (lf 3424633))) (node (node (node (lf 139271) (lf 10603888670) (lf 139271) (lf 139271)) (node (lf 91277957943850287122169870) (lf 1022431475628900388) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 891813887597920312) (lf 62127843434573) (lf 62127843434573)) (lf 7986798647)) (node (node (lf 1450129) (lf 117659824472116) (lf 1450129) (lf 1450129)) (node (lf 9002857885867424645268) (lf 7674638245168773726220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1117012018962432152) (lf 3162383)) (node (node (lf 52231030431771) (lf 9372062984415078187066) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216705583) (lf 990883187419037716) (lf 69823216705583) (lf 69823216705583)) (lf 1071984270166999206) (lf 3539285)) (node (node (lf 11342766245) (lf 139654620758136) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 846777889042399258) (lf 15638143177) (lf 15638143177)) (lf 7584211047) (lf 3408255))) (node (node (node (lf 7379454317793767374980) (lf 117659287601196) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62125695688745) (lf 124809335210040) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933395) (lf 120958896291900) (lf 5704933395) (lf 5704933395)) (lf 1024123)) (node (node (lf 83572884127876) (lf 1135006070466281524) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524279136281) (lf 990899679556829196) (lf 66524279136281) (lf 66524279136281)) (lf 16913244364) (lf 3227941)) (node (node (lf 11476967587) (lf 125358150811726) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 990895282047123476) (lf 13624713411) (lf 13624713411)) (lf 1117020816129425576) (lf 3490145)) (node (node (lf 3959775267) (lf 113257214640206) (lf 3959775267) (lf 3959775267)) (node (lf 14698504387) (lf 120960775290906) (lf 14698504387) (lf 14698504387)) (lf 1144045712428351662) (lf 442373))) (node (node (node (lf 774698310208405636) (lf 102266258800686) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 124807723860036) (lf 3959873587) (lf 3959873587)) (lf 52232775721031) (lf 16980484317)) (node (node (lf 963853893275631750) (lf 1035945568885194806) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178115550791936065562) (lf 747675606019424270) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1585320401457315920) (lf 3391797)) (node (node (lf 125905692598437) (lf 125358687682646) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 855766396733440022) (lf 1630279) (lf 1630279)) (lf 1958125) (lf 3375473)) (node (node (lf 33538124849165) (lf 124809334849548) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 8560136018197622521894) (lf 130306155323533) (lf 130306155323533)) (lf 2007219) (lf 14362001415))))))
set_option maxRecDepth 524288 in
private def p21820 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd405045438a1a150a356c0250d5903fe01b80fe813b00d404e409f806a027a042c0230109038601280e081fb00dc07e40e5804a0392293c50b0a4d14a628585288a8314342a0453f8a1a14fa29ec50d0a79060e01381828317009c0c54187804e061a0c4c02703110de6014837886ef00a41bb437b80520dea1bec02906f90c1e3368306861319b4184430b8cda0c2a186c66d0619322e32f8c8a8a57142c29546858cce1a12499c65f126534a63358d288d3f1a7c0064d6f813a01b46b6c06f0b3535ae4dc889904ba21b26b4c60d01ae340a6b3c59303e607c43068d6588ca119c00c4d038b2616440388d029ac70d8c1ca49338cc619944994d618b5205bc101436586ca00ec24f4d5f8a22164c0c3822a9abb0f0c21e841c86cb127c24e83650729356e1ee809700e1356608f81569aaf0f4421a4d2d896e127a5ebc9b30706261a5b6cb6d17ae04bc56f470f8a12172c31f870e8f5f34b43d7470f832a14ca358c6b10e1d3556675823c9aa7185c2d286738cbe19ca376c7870dd935461e48c788ceb197c33a4c8583b63212106c20d0b35353e23084f509891cce3c387329a9b13d43444d4b892618324f6c66503b60ce417c47718dea1c523a4c7490f7a1d5c27f47318ee21e8439847698f0e1da24f4c5c70a611ade3cc86b700891d1e3a386cd8f521b323c7c7b10f1e17e2190c32110aa0c5c427432186360c8445949e1808a1adc3cc86f904cd0b36166823510f51b2e3d586ca93af031c07849d393a6138427184e513ad274e4e989e109e627ba4e9c4f509f2274a4ecc9d909f627a24eec9ed09d227724e8c4eb09de27426a4c9a3131613d44be4cb78cd232da6a3c11501f91c1e3d087069a8b187c3c8c7a10f2217e237fc7b10dfd1afe3d486be9a871dcc38a46bd8f561af26a0c0c100bd1b7639a84768d6b01140b986dd0d691b7e3cc86de8ea318e427a8461098a1d443b087170f8a0bf42ba86909a7f31e430c856d0ce134f62318365072534ee0d981709a730a341458d0899f31c6438e8752993b140c3bacc9d0e911d163d087448afb15f42f18cf90ee9338e38e87188ee71e1c3b9468b8cca0cf467145f38cc21a2c2f982f89a6f1d642804d3599421eb2699c25b04a134c623084e1098534be061845500ba09d2394c7291a5b1ec43ac4d2b8c6e171c3444d298b22181c2694c9b8b5e01dc64d46b98d720112386c7550e19349e230848e8d631ac4374474b8e961a22685c5c10d111de63bc857c99cb19b4305828b051a342c26a46ab8d561eba3ddc43f0bd11d2e33187bb0f7e1ac435587ad0e9633942b686769a4b026c21a4d238cda0d242ed86949a431ef43a4468f8cc21a3a68fc7590a051d7e31d868c8d5f1abc3af44bd8b8218ec34444b98972016c25e42718cda0d2c34a426f84e201541374d1d87ba0f6400c4d1b8cc218dc2e3868a8a6b142429a4d198a1a17541c885429a2f07140df85269a2b1ac43ba857c9a2715f43d687bd0ee9344635787509a1f1ec43a54d0d87c2342e1ef80189a130f5c1e9801888a311443a54245848a09ca683c5470a65341667487c09a07143c28880189a0318e427d86888e5b1e1c3964cff8bca33f63d787b10f0133ee63b877e8de3168c67385e50de233e63de877e99ef16ec6624cf5878e19843df86ab0e961eec35887ad0ce217b42614cf38b8233c6330868a99df142c31485b10a4d33b604d81ed068e095266cccd90f7533ae3798ce98f421dc2673c1d504ba08f2178c2f10af9335e3488cd70479339633184c30bda19d2671c27f05f133860ed827f0601337e22c848c8d1319843444cdd89860fb43a487bd0e4d336e3a48cd98f7a1eb237ac7870de9335e37a87870f8533560d085d703491ae63be86b8857f0d741ca42b5856a17fc15f4cd3817e055a03fc023043601fa668c463099d033e06880cf0c19333e1428306999b009431380e4987f182c24d4c05987e06c46024cbb8a720ecc65d453b8a1a14ec2cd4ccb82ba0612664c03b06c60f441c94cc78b661582662c66d03ce166a661c5d519830f442cd4cbb807232ea65fc1b905c132f60f185bb07aa166a65dc1a5002e0e5a65cc03b0766017a65bc66d06a532d62868cb38cd21832658c2a905d932be011807e8dbb1eac36e4cab837e32aa656c11d02a932ae01c815d034932a61228ca7807207040d3451d82de0c7c28e46eb877a017a33cc6eb0cf21eb4358870f0f1a0be42bc85f88dd715ac2b785f905f21e443d087128d5b0334071451d86da187403b85070a3a1d9c35686eb0e56321c2bd83ee994b014c25d477b8e5e15f4357877a9947177421c4ca18f7a1c3a64fcc8f09fd32763de875688a31aac3df444d889a015c2284c9b887a0f0c1f6415382a6135264cc38b0031321e2d78c86992f129427f45258a16149264ac6d10f321b0a649c66b07aa134a648c6670b6e0f5434285fd09a5323e63b8756991b0dcc00c44cd8cd6118c1ed84cc98fb19ac63e4c8b8c3616b4190867299131efc388c7b10e21321e03b8206990b09ec17c4c83887a13fa640c3b90ac931fe33087490e961ac435587ad0f7e19c42b4868898fb0f6c3bbc46309a90bc63d8877685df0bc402c82ee98f709fc17f4c798cc6116c2614c778f7a1eea0a9c46908d600620a8c15100a6054a1cdc3630735157e029805904e915762ae805d0abd) (q (ReplayFast.packedGroup 6 0x398e291837a9cc3014c2294e5f80ce02c404f45f398ee32842f94e5d99e2322417c4e5b87b6135264ccd651a36126c07d8c989cb3071c0c34cff99fe19c272bcd1d1c3d3956466886d06262462729c4630939394631984ab09c21232727c6b30f35393613f86789c9701940464e4982320af2723c05b00ba0bca721c0551c85346e6b2849c8f2b18dc68d8d050f293916305849c9c87014c1794e4180b60bca642c3ad190938fe0ac81709c7b085c0c24e3b862a0c7c42a4e398a4a0dd46424e37816a09b271ac68f1c67323c2814e31929e10f44b04e2f82360392716c1e7061538ae2ff830c826f01dc09b4e29851a0c32713c4a501b6389622c84769c4702e40424e218d961b3a70fc5d50b3538762e78690939310f44e44e1b8d5e140270cc1b70d71363630c8d8c9c2f014c13943ef878e0fba70ac5cf1159384e0c082ba9c23249421e89209c1f18ec47b47bd8b9e1ef2706c5d5072214f2705c16f0c3e1462704c2790f21381e18b87988c9f193c29e4e058c3219d2701c1e3045938060f182549bff078c2cd4dfd88b613126fdc2851ace333a6fcc7370f7d37de6b3830c9beb0f446dec5d51b7936de3128db69be715dc261475182561d426d4c61b1b5137c60c082b4891f03b4253848e9bdf16ac6c749f18c7e19044f84ded821e03f26f5c1810a4d37a6284863f0f21379e14283089bcb07cc1854de38a8a14fa6f0c3230c3619d26efc6b30f5937762cc822c9bb709fc17d4dd98172102246fcdd911be0c5449d4dd986460c7445b4dd78386069a0a7c05500b2053a6eac11d05e5374e02984549ba3048c17d4dcf830216d42954dcd86521a126e5c5dd0b35372622c84729b8f0a1430642938e4a1ce43c884770526192a6e2c5a50c2e19c26e1c1e7199d37060348cae9b7f05dc1144dbd872210ba66cc36106ed31fe63f84c30ada15cc3388cd90d1136ee63b84c30ae61a226dcc54506fe14f26dbc5551b4936d668884c49b4b14f42a0857f0bae345c6d281a09b6733643394db18bae14f26d7c73d0f6d36960ae85269b3719cc69a82fa98f3169c252861d08b20db423983e70e5a1cea307c60f0c66366c2538c7906fe1d346d2853c811f07bc04782549b5b07140d04dab9a1e130a6d4c3230ce5369e3a0879a9b4b1ce42a2864686eb16cc1ba85249b4707b412c4da19a221b626c2c5b11b09367e0e885649a6f12943d08d369b3b095412b81eb0349366e23084a718f236662468d978e8a1d326cac6fb0089364e0f683069b23152466ec5a719b9363e66d86729b1b16b433947a19a1e1aac3d04d8b86da129422c861d08e536262d885249b0f1a843604d858c5214926c1c3c70f1936063ba85009aff145c6bec4731af71cf43b54d798b5619c26b9c1db1ae535de2d58d5f1aeb336c3384d73863a19cc6b8cd3505f935be25784fe9abf11846a7c3c7098534fe0e785609a770f242614d318e4a1d3267ac613095e191a673c49f0936119c07e4ce188c6134a66ec36d0a2d335e25586469963073c2b244318b1a10c2642c35d072d31ee34f86a893d3129c32349d7878e31e23dec66119ad1ec63318cdc8cf3197c33c47ab806a35ba3d4c50b1abd1d4633287508f43197c69f46f184ba1bc20a9c66b02a51e7e2cf8cf48f3319946424797805e275a3cac50913d11e4e3308d4e8f1b198c6984787803e34ea3c2c11305d91df62e28ce68ef30ce4670475f8cc21d7a3b6c1c919610bf633282fc8a2f141c28b45318a1214c20b9c01f02e505d600f817482e3007c0b8436f80420dba03cc01b00f103ce01780f281e300bc07840f5805e03d2077c02f01dd037600e80dc811700b4045408d805a02320ccc0310331065e01881968ecb199463d438580660e12346c6610d1914ce28485328e6f1ec439b47618f621d92359c7bd0d651d063de876c8e431ef43a047058f7a1c12352c77d0d491c7e3be871e8dcf1df437346c58efa1b1238ec77d0e411a8e3cc86a28dcb1e6437246d18f321b420adc71d02b51c0e38e87028ddf1c7437746d78e3a1b5a39ec7610e791cbe3b0872e8ecf1e1c3bc47558f0e1e1239cc7a10f3d1c063d087008e4b1e8439c47238f421d9a38dc71b0e451bee3aa86fa8dc31d5437046a18f561a8234fc7a90d3d1b8e3d486e28bf31e5c2fc46d98f2a17e235dc7930bf11ace3c685f8879f1c941e7415b8db2056a022c6bb00891aa63598044801b1aa400646a58d4a0032353c6a700191a8e351800c8d431a8400647198e321c743e386909a0f16fc2848d0685f3199417c43018cca0c0217dc66505f50bfe33282fe8ce3197c33846778cbe19da348c6610d21131e33184c68987198c26144c58cc61312264c6630991146628385188a37141c28d451d8b5e14726b1c03b1ac5351e01b8d469a7b00ec69e4cd58072335203fc0bb00fd345e2858d16857f00ec15f4ced8bba33b2680c5cd1a011dde335877699a319ac6684ccf8cda333a665c1bf199532ee0e28cba834300e40d041a38072068a0d2c039034906a601c81a8872f00ec1cb439580760e521c9c03b07250e6601d8398873700ec1cd46958cd21a520d3c039034d0616013818489a319ac26844cf8cd6133a187c66d061d135633584d489a719ac2694c9189ae3242041c02301050206011808082d314440b443678a1e0d9a071c02501c5037e01280de8143) (ReplayFast.packedGroup 6 0x16ec65784069e9331dc6804f4786ee3cec1af842e9e8b3cdc0774f218b66149a734c2110b352ed60328f209577047c2604231957604bc5da4227844e161c11843bf877e130264ac42708a51c7e64a80ee86df11c41ab8e690e3e0dba7a1c4fd182d3d061dc837a9e7f02e40404f3d817232ba79dc35d075a0dda0aac0b302a93ce61738f378e1a1b5279ac063014a0232799c06701620202798c161051d333666680de9e5f033c06f42af855e0a843064f2d80a6015c2604f2b8f1e1dbc29a4f2981c2333666680ce9e4f157c0f18e169db7175429f406980d201ac2cd4e638772398a0dfc1bf1db53c8620a808c9e2f04ec11b808a9cd704ec7254429816232ba011c0230172017a211c4230852166a70cc5d90d29124631984590c26192c3cd8721092110b61a681a087ff0cb41ff442b885610b42cd4209890a03c203cc1fb00f10806100856f041136861d985391ac5329600f8107005e0eac70c4a858236037a51cc05719490276008809c82eb06b40ac81748dd73684264422f81861baa05dc229045e02ec04047618ec21dba506c90f067a23c2156ca0b1472295c14d8a0c82db16e42fd8a851cd6164c304816d055a3c5c15c416d8b263c840b64f258206031c0774f238a9a269278ac7550e9d0e8e78a8a8107462a22790c027004608ba72cc50b0a22396278fc50b0a1e0dec78ec05700b6055a78dc10f019a037a78bcf13022e334c1164e6b9e2e39aa78cc11702ad3c5e2c48e6d02a21a6c507c34d0d29282e78b8a0f052a282a78bc297053228ea735c5b9150a164c1168e6b1e27045c05c81569cd716e42c98a8504523c4c2fd86090a16144415c81871c83015473545638a1a142c0e88e410ac539261778e4905e53c561d483a514f13c4e2dc8a850b260ab608e8157017e02e411641c9855a0722788c06701413c3e36980f0939f271c1b689ce9e1b2a1c2f08a549e1704440a2814c9e13045c0724f0781e21d1c2584f058a8e26c2781c50b0a1a25d44b7854912e13bfe35f808a8393142c28881c8950b3bfc5424ef9801e020238fc71f0da52a163418a851df22a6a780c00f01c13bfe5428efd8c863bee285850d0ab9297e546864514bd3be677c850b0a1a26bc2a489a69df3142c286854d0aa2269277bc09308692a163418a849deb15ec2644ef38a1614440e581869de334c423b4d7f8b4e0db46bf4e7589c2365623084c49523142c287837a950b2a44286850b0aba26c44d48a85136d2a46548804d809a013c0ab4a918b720cb40b647a9823203920b6c16d0bf61ea454881571dde1972548c7a91ab12a162a38a9a82db05b408e804d02ad276605e8e7484fb365413141c98392061a0ecc68713a627620c8ca8515221214511416d8f5239ca0adc1d9032205b413e815a9ddf142c2868eed80b601642b047a980aa02fc05c87a89dd71d4c67182fa9dd30f242634ee7877a3b9606184529bd718a4342492f8c5a37aa495c4f509ca24aa494c92909d624ba771c35d06f53b861ed84349dbf12643064edd819a043c07f4edb82ba060a728c4611ca13b6614581f1060d3b5e2a18dad0a792eae29581cb0a492ce65d58ab5025e2ce276ac5bb045d3a2e3088e8a8c9f193c3064ed395aa2fc40fd8c169da302ec06184089bb303046ec4ecf806e00d40a54ecb99ca3b2a766cec906193b2e764830e99cb182c6724ec98b3207c40f981529d8f02fc6ac4ec586da145a761c63b19e137be3e28d009abf37bc6af4eb78ce2336c69d4d6f8bb209c23bac7751add351e1c88e0d1d6e12842a18d47038a3b0600a81a08a9f06dc2a74ebf9d46178a75ec43b085d3aee3a087ac99cb13541f08ce49d73118c24d4eb78722126a6a6c6391a993ad62a285e29d6715443234cc38a1a330a758cc771a553abe67187c719e13ab61ea87769d571e2c28c4ea98f16191a753c289019e0af237fc6ff0f393a96678857505f13a8e39c87829d4333641bb835d0935145e28b83e70ed71cbc3b54e9f84f21aca74ec5550cb93a6e1c18d0109f61f0c399841a9d330da41f34e9782d614aa74ac5c10b42111c2f14e938a8a096c2f24e9183a20bca747c1810b6a08a2746c7610f013a2e2a885168f171d843ce46ef8dde1e2a744c231045a05dc0f480189d0f0c7433b4e858c360c5c3394deb8b6a37aa6fdc66d1bf53a0e30c867081ef005400780f71a35387e0678e7a99930e5c1c98cc91c3d035607f80d381aa034c3064e8180ce02c465780811cbe027438dc3d10bba229a364c71b0d91103e23880dd818e0372203c40f0b0a101a201c40307ee166a73fc28705d939f614581f1061939ee08b80de99830dec1bb85b3198139e62c3859908152e7e1de8454886f18b42954431886210da36dc033005e2e7a2a9c5d30d29011602286fb04c9153e018801f02b2153c0cc86e30db61aa42a981729cef1c6c1c24e7587fa115270bc0591c2d002e077800b032d39ce08e81569ce3051c21a4d578bb2355a737c57f0b1a102a453c5bb1bfd12fe08f84be913b227427084e9113d227645384e311391ad608e876c8a9f007c2a785470d6939b605f82731cd701640ab4cff8172356263dc59f19fd0906061845300ba09ca0eec3a90bc208f412081d903ba02a463d43ff8b7218ac34243f587ea0ffc2cd4e698216031c24280f28d771dcc35d4e6782c2061a732c1bf0341))) (q (ReplayFast.packedGroup 6 0x9b27fcc49d093e180c303846708ca00ec7fc503f8cd2176c65e4fc186963f0281ec46908d63fe67fc859aa077138c6c09028a0730d3470c4f8d86523e3281bce431ce540d67d68ed69e5b3cb46ac50339b0237f2818c44309c61dd4814502f9d3e1e6a6c9c3491b253a7e31a8e9e9bff174c29e4d7b8c66393c4f4464d8b7205b46ff45198c2615442ce85190c9a0b5415b8d7b057114663d1879d0ed21cdc28c847702d6036415e4c5798ae1a0c637477b8ef639aa352c6a501e140b63aa875ca05716c42954d7d895e184c7f385511afa1da42f887a30c8d00a601480270a5535ee06c816b08ee35ec28c4f8d86923e326bec61306da35f47f3502989c6354274cc5451d31283e2ed8a0ea04f0b547d94fcf88b23f3a812c4a713d240468088472a04700ec6b28edf01ad4086686901f8b22183233cc27f0c3219e280ec60d1a1b0a1c686501b9eaa183233cc4590cf13e3e0cf8f8e866b0c3c18582850669406625182d50cb9405e2d98408a02b17f432e43a987521ada809c5dd086940462a283690a49403e0f68347061517fe2ff865ca01b17443b3500b8bb61a5233cc6410cf111be323846f1d153fae6508d2108b604ac7f55009807200ec2a150078b3208aa802c1970dcf1b9c3694e4d8c6a39320d1c05d0345400e0ca877ca00316fc2a686310a6511e600e802108f119262a686310c913ffe3168df69fb714247ed4ffd819e038a7fdc3db09a13fe60f781eb00313fde21f8e6a9feb0f6c6924ff381b211da352c6a50da53fc62398fef8e7a1b627f6c4630c193e5e00b83731f2d27a630989e89fd713242bd82fc9f67184c7d946e18c261b827f4c5dd07b6166a7f3c36d1d153f961bd84069f7b04ac7de49e98c6627a2377c6ef0bd1159e02d80590acd3f8e21f85e29d1b170c2a8859d06da10fc7458e8d0bc53f867e68fdf8e2613242bb87909fbb06047e5801301753e4629f8f910a853f6e31e87909fb308f467585329a67179469985329faf3cec76b4fd58dea1d5411e8fd38bca378e0c68de28dc314243188f9a8d4f1b843534f81850e3e027e8c5d30a7d3f3e25384769f9b19943a687530f22338c2bc83009f0307947c0452786c23f2a21bc18d0a7d0dde21b83770a4d384e3168e129f97373c497837787720dda514c3d108151bae3318a290dd5382631a8e089f9301dc2d782049f8f0164029826c9f8b2d1c5db812f157907360e6826c864f079c14283270619370e1938dc28f77170c3dd4fc3832a3e82764cec919ca0c32646c62d19193f06187858f0d293efe5a58bbb025e2b027dec45b078e13227ddc06901013ee62e285e49f6f155429f4c8d8b661494646852682f705ec0b44e999d3214927dac3471f1914a62938529075a0d742d983769f6718cc253864a9f6315140b585269f5f2d4c5e1812f15913eb601d838f003134ce0c68d329f33163426a42599996094412c81c71f311d063a0877e9f57073c13a4bab9e7614941d98baa9f53036c5be4fa78c16134a7d2c28b061d3e8e1bb8bab975615942924fa18c6216fc2a685331b4e19227cfc5a304093e7652d879d1f37198c22d878e9f3302d413a4c8d82f632327cbc52b1756060a7cacee3081134962ee8d249f2707b41a3830e9b57353423084f51b561efa7c8c3b30acd36fe0f28dbe9f1f175c1288e930a7d3e360f68cce9f17024c2184f8987aa1342686c60b0512343426a4f87899e13442358f8587c200627c1c46907be134a724ce49056d3e060bb81689aab06546aa8f729eff07546b046e98b4e141c0b781d5063e34543748c869efb15243874f7b87660e4a7bbc61f0aa23d8a742c01103ca02ea6d9cdb319e1381e7428d351c0d3dce2a3870e9ec70b6c31a86489e5714247954e578a1a395a6fbc66d1bed193e286864e891f19042474d678cda359a3d8c3c70f611a2e31d868a9e2f18b47b943ab87563d8a6e4c6191b91095e09d825686df0e841b7492b80ca3c5a248c4a7092124a6495892881ef013c07b4ded819a37b274dc5cd1d3538e62d98e389a6f138469b46f18b8a1bc27b3c27f1eed3b0e2e98ed69a83170476140f3820e03ca5dac0371a8102ae0548bb480f302ac03c4209820e08220adc50702b5103e083840e9eaf0ecc7b34f4f87663d5a77fc3d71e9d38fe0d68e3e9d1716747454e3d838e38f23cbc1030f2d1de6332877884cf029c1338eff0ded10a603384289dc70eb47714f1181623c427bcc3b71521373e3168dce857f0eb415f4ccb804e332a757c5dd01360962345c33d1d5e1a2a7bbc1d7067a0be27bac5550d353d561448f549ee706046e784011da93dc667187b90ce93dbe09584c68ad315a42b78e5c85630f546704119823203941588f2e9e430ddc790837a9edb0e9c05786a89ed702f404240f3890a032c079417382b205ca7b4c6250a4d35b60f7824d1ad93d9e29c83949ecb161421a4f63837a043435b4f618b1e166421c4f5f8182055a7aec57f0b1e08a21afc35f06ed3d6e0608d58845f073c1174f59818211527abc537084a0e527aac287003139960ae8e649a8304446a04dc78cda371a7a9c28705123472735c3c307cd33f667e85e88e3f36a413c8dde84af39ac065871e849f095c2c7824e847f171411f4deb8b6237aa3e3c7c70d1d376e3df87111bb53d2e7a584049ea305e40b44f4f80f63d360f480709e97) (q (ReplayFast.packedGroup 6 0x418419488c305b609e406d829d0dfa1c0c38287a7059e3d8c0c685450d360d24349888f0a7e06544cd40eda0c2090c0448081069621141a7898b0cda202c4048643024a14644cc850b0c5203b44be8fdf11860bbc7fe82db01b62cb2076c45b0c6a129c0764519933a0d3c4c5845b0cc6184c28385191c9a230a28cc34f1316116c830899d0102202c40482850c56146482f84a71ace25f21a7c081053f202c4048ec8810319e4121890f04fe199431a8089066e1a4c4ce808106221a0433e834f069a223c0ed85c505f21c5438987690dea1dcc3aa87010e72418c4cd846f13320a7c461832d10c6168c12e8fd30ef911be39c86130a0e11ba1a7c67901021a0c188890f04fe18d404483370c26211409182fb0e260d3c6688762869f09fc33286350c26190c25c897d08b2129c51887908103090c487827f0cca18d404483370c260d3c1a6888f01023f844c54081848602241a7834d111e19e44ce8669121e09fc33283370c8632446bd89490cf619fc4f489990a1628ac4318f771fba373c04081e51e763b0a515c1db063201dc12e82f90d623e7a4f4c679133a171448781db0cca18d43b082c91d1a27a44cd84a312ba25f41c88eb8869f243c31a8089066e184c422834f0ec7262c22d8fce869f243c422812301120d3c33c8243133a1a4c334827f0cca190c6488d7b129219ec33f87631332142c51581e31fba3dde46182ef1ffa0b6c06d8315169d28ae487827f048619a433c80890d2626741a78845024632444a487631332142c3328d7b0cfe19ec40588090c6a0cdc309886306320bec51587130e021ce43c8829f08ae3ecc461476381120cdc7468fe712ba1d8c1ed8ca10c9a415c1804e4da05e3dda6bdcc911bd625244cc85070aa23a346bd90548cf326844878089066e184c18e8e4d0cf2116c4be8d2713151bc62a681950de113de7e684f6a0b719ac686905aa0cf1774326446f88de1e4282fc28506190a7e30982db01b63d8c7d8829ea0b714347f650278302373c20082269fc3116c0958fe10ef13ffe16d8f7d81b60c5414e46dd83b609fc31a861308b21e44389877905f204c436e47619efa1d844694fdf850a3ffa7e7c27f0cc604b482f84f79fbe13da7e5c2f91a6a19ca164c61306da0b227d9c66b203910de2e984369f4309fc2484f9d8c263f3a6efc59f0ce132c6687845b099215dc7cd4c818a0e377c6e249df87160d9a1b8c5c10b9a277a040c92f1fba3f2c6e7818103d20dc46408cb100aa02026d2c5251e7636927c7cdcf1f9624bc0c08c81002601540e780809deb075c3454ea9832a1c4c38382ce9b730f0c2f18db908353a3e02a80911b3936462848d909d171ed43d987730e72192416190009a4f118c26a8d2719a1365e0f58f8e9b271c641804d918a9a35ea6c6c7791a861c3a693c3d509bd294e18e86788ba3076c2e846eb83c63a3a27bcef5060111be309855108dd12460eb831b1b1a0b2e69a82f8859315447548e8a85830a34184408981120b04404880b1d950b06321898b0d36022483088f10c86267437584b912fa129c7ce8d9105820b24194868311860bbc16d8c448593418404484a7133a198c47886350c26364c183888f03ce218c137825d14a6304c36e8f9b063e03643ce9027118503b607684f7024a349c6cb84c48583022483088f10c260b2c13c82c1059212444618fa106fe0ca47c68ccf13363b642c78ed69b23267463286831b260c1c44781e71b213e764be84a70c8612e447886350c2609dc14288c305de0b6c7ce8fb29b23218c137825d18391bae4ce808920c223c431a880b1012184c3218e1920ba257446182ef05b609e46c886eb108936462a98a0f13363f0c44746eb8792116c09286ea99d70f5426b8ce091a7184c6c840898112090e321869a811323c4487827f0aa6266c0448ceb12fa283c121888f131626740ca86e111a533ae2a9899b0a1223c413f86651af615344ce42438aa6266c83088f10c26402c34a888f0afe163c2c6899d067206547e18ce10a9a416c37882db09ae1a0c4cc88631fba230a044c845121e23c419d8553133626742df854d1c32402c4ae888f03b602240ca870f19d6090a832c1c5034d418e0ca9000a0c3190c34e505f867609fc0968fcc9a9b1e4c2288d4ca0bb18ac1948dfa9be7198c34487c11be61efa813c62b204e0ae228cc62b0a3135ee30984591af527a62a8859d0a0e27a43d187690eaa1d9c7f38e8b0bc60f044a48369087616dc26b8404a0b7386434a895d0b1a3a3467084d71291409622c9024a08f16dc82350598c661b7272ec33f0b9e076c72e46dd8c26116425386b30db9415e0eb8862a0ab2574266897c90e3168c2d088709a6311dc69884c284ab026c2ee8d250b32095268ac6950b1a33822e8c5d107863452806c3c920191a8e2c7822c879f1a8c1e750538f661c9423b4f859f063e1426945c78b8e14d26b8cd710ce941460ed82fea09f0c7433a4f718c66129c22c87450e7212346dc89e89b1b0c6c6c64317862e3dc2469c76f2001234646988d091b31a0c61840818102089a469c8d9087e234a151c2a30c194086231866b20421dda826c027004a0af2825c3910baa3b5a824c0b91ce5411e26b86849be71e446878df2a07b1f046804d299a5240f42695045814e095a821c4511a75410604382429ee33dc43cc426d8382) (ReplayFast.packedGroup 6 0x2a38fc06301151c0e05a82728dff138425386dd9c361e92359c195136919e627e8c3089e707b46e5408388c213cc69d406b810610a47b5806b086919be09584e31dd119363fa800d12f1171e1e387668af30d2c76545718c32413a2b5c5b31f2d07c60f88fa48a5319ac7f44505814e24aa07bc04901ed123e31c876288bf18dc2e3445d8c3235e21a7c6670c990cee30e8cdc85bf16a470542dd9972017c01a843083bb17140ee42938c2a0a4a0c9c61b0e3d063e4f68d4320c505d613f8ea913d902063a687530f22338c2bc82fe80a3079476a40299cca14a2006c05100521164121800d0c261ffc3fe904f063a1eb465089ed02ea222c420834d0aa626044c180510c26413c3d987390f6a1d543b9831d0052117422f86350b3e19242a685bf200234d416f82dd0cf2064c247405180a20204257800d0052116437f88be80eb058c0d44051810212bc006802908b2116c22b8635130e25ec3158983099e135c33f8945088e168416484f712fe26046d2854519ea1ce419d404f866e3862014c029001a18d4321827f00a2141c03a82ef010212e42578a8b14b60b6c46688c5009e3f9c46488c10eb6380426b88b880eb014400686350c8609fc04084b900ea1a742578a8b0ae215dc2b586350c5619fc3418a69031e3f9c395874d0f061e341a78e99063214144978f9f1d26409a282c85909ae21821a7c99109ae0c647cf8868831f12bc545868314d215dc28389a7031e1c947ce81311461063e3a6875b0f1a38044c684d7129501d62578a8b0a0e261c4bf8fe7009e260c3ad897b1c02135c4a240518cca18d413f86130f1e1e74264864b05b6020403a8051119901d6332863504fe184c3c787430a0a020403a818f0d661cd4264847306d21e7432385450486190c13f86650d3a18ac6c489a7108e36444d28553066e0d3436e8890831f199431a827f0c261e3c3ce87910e9a13243238fe10a0a020433289b9069e063c4c8862987aa14ce26b84d08a0b09fc30986650c6a1acc39a86fd099211cc1b4878f0f3a191c2a2800d130e21143158d8912fe3f844c144c9895e0a72028c6130c6a09fc332878f0f3a01447ff448f82521a7a0c7c4e1025637f203ac4ed091d014631485b1095e184c3c78ff0809f16c4332812b099100a63379060801b41840c7863519d6020425786ff001a22e446484470b420b2427b88c5118e18a42d88da518fa151438188ba801b090c04084af031e33ac31a8761001a013c2e990090a5a18ac23e87f120b60b2440785b10051013e25786350c86013c22385a1059213dc4d28893102a01d4433832d1f1d013e4428da7129900360c782430ec218ac0408ceb08c6190c80585db141e0cdc66886830cfe00348048cb51a1a01440138025009e0bcc15a400d895e063c121846308fa18d4321800d088e168416484f717562692006c4af0c2618d413f8665107a1fbc3f9894d024614242df854d19ea1e8c3ce87a50ee61c443c786af0a6614c4180845f08ba14140c9839f03c200342218e768ec3020431a878b112a206440e862b20b633ac4a78819103a18ac231866b135e1d844d3850b20391e2e40c881d0c5633ac2318a0f19a219fc3c5850d1f651e2e4a78643135e1e2c4d38bab8a162eac81747298e5213fa469c36d19611e2e2a488d30f1633d269ac61304fe413c7458d9a8e071c0c67a4ca38136328a3bdc3c30ef532c621e8e6a900b154472687039d463e6a27bc5bf0a9a3afa237cd3513d9063e0a8818f1322020425786ff1182201412186350c8609fc3328a0f111a0ce46d3898f204a1a7419d87230e7211bc67a898d0a8a01d44978fce86771d6c28242059fce1d320c7c081048618d4309827f09ee04ac19b833919621e7467a900b112a15342a9889282eb09fc19d8dd080eb0c642d181d7095e1bfc31a833913da097438a87130dda1bd47f3820504061df422f845d00ea063c0ba46ff8c2618d416d87030dfe192a7cdc5c30886178a264c45b1fce1d3426486290aee3e6a6d3c6350a9a418c6d38cf4a05f19a430684a1187e0454069c0d301f9409621d8443088e256c6fa89469fcf16c431484af0c261c9439c8fe6a0230da42a28d849f3712bc22d86131f363fc275fcebf19e90d3e309834f0aa2253a7ffc6350c960b6c4648e4d118927b613f89ec9fe31acc3ce87351fcf404467a4fe18a0e393c7264fdd83b60be23ddc5a10f753f4e4ad84e512b93f3e27b88609f9b1a1c34d4f9f8c8606046e78fdd1f1e3a1479d858f03c63b5a1bcc35d06f117d62fa8d4e9eef137c7fd4f6d888617a27b1c25d1e0f111c2d085e8997b19ac28685d719791a9e0838f0682eb007c35381749d33111c74c85e29d6718547b14e8d82ee3a1227bc12b09ed39363088eb29c03111c2824d7b8cce419a27bc6650c26116c27b47a78f4e13e4821485186320c544284c838bba3802596c4ab09fd28ae09589948feb1a1c12147f1928a1fd43f8905b129927a62778c82908b1c0c45f480b87221282404c4ef088613fa35dc1d70d751e9e2e684f90d211d8e2e684fb0d211c0e309827f1ffd1c060f182528d77170434542198bae14fa105c20b0432166a33cc5e50bc63db432345198a121aec387434f8a0e0db47f8434986fe106a14ec08111e103b630990248113075412e8fc88103020431a8089066e184c32180ed0622)))) (q (q (ReplayFast.packedGroup 6 0x293a087c243004a0194194816d0622158c285850d0bf626d44d6886f123626ec31f81d704fe0be438a87731a0e0634096810f02933b1c32e412d8b12164c1288253028e0d4a087cfa51f55019603280d78a2205b42858189006e2902032c683004b035c51b815b004a298a01bc8cf1f6626b2012c5930c120c342b18a57006e162430385930c1214342fd810f1436019415b82b9195637b40a48a2d1d3200941298883025622aa032c065119d0096304850b0a2217ec01282b7057238f4681410f80ca158c52b86090a16143428885fb005e0b1c0828a47034a06a41258ca9195606ac0e28a07149a0adc53880a70fba236c46e854b13c101962b18a570a1a144416b810f148e06940d4824b195232ac02c81c5140e29341568a71025a286c516806502763e74133412d819a03f2087c56314ae0b6c148850b0a220b1c50d812d01fa01640878187141504b6148856314ae142c28685110a1e17ec0668a0b145a3bcc0c38a7100ba14bc5328395072e3f0407d8c7d0cba212c4fa812d127d03f60a280fc806f00dc01c8ff085b3233c19189c082b7164c304815b061a246a0adc2f5063228647f440d78a1a144411981a901ae0d447f58a4881af08cc2c98609061e0d5406b850d0a2206a43598a27017e051c502806502b63f1c0ab40d7846614347f58829105a144428780d700320184521815b8a1a26d431f85cb104e20ac28589ad0a2208cc0d48a2714920d5409c89f90ac629140b683270b4a270446787b50f661ee430b827902b60b643b9870705a637a429a80cb09120d6c35240d78a1a26d431f82430ac6181c30485fb14860c9c2d288cf0f6a1ecc13c87730e0e0b4c38780e70a8a035c717865c94871434119851103522a5452145a58a1626b40b683271382233c2d28da889a7134c4cb4ff194360b1c5234f9980b601741764a959f3226ea2b1c563152a2a427f6c11d05da01547394a9580ae39ca51bc50d1369280e08e8cd285e70bcc02e84c08ac726ec7ce85631502280c4bc4a1982da21ba3d4c2ab0f51280e2b186990d362a6c32c8683152a29c42388a19146e04cc7898a028487090c4df4feb8d66226a2b1c6570ac53fa648d831d13811ace35988fc9fcf246c19c88fc9fc70304739433b8c3a0cea52aca55148207ec4ff4fcf84560cca7e0c50d0a1e125c1cb48dd8a16143446d854711b93ece0b7886e8c03181c30486010bf605146b44fa58a1614347cfc05700aa15826bfc50d0a1e35fa7cec50b0a1a26b42a389b49f33226c12e886e9f2f13844cb4d03819a340a7c8c50b0a2208540e381849e1b3c3454d4f8f9482145453e4bef852e0a645f74f878776114a4f2c9e5133d37ee313904d1bf5279614e89e4839b02fc0e64d059a56341422f4f8399b638127bdc88d04ba21827b2c57f1ec93d1e1dc8f4698db31cc593841518d93afe2318ebe9def17641e884389d370f0c74d462f8b9a18ba778c5d320113ba67c18f869d7f00dc01d84a09b8f189c6e344ed89da26ec4ce84eb09de260c63e896089db3afc276834b1229236646c8c4089e318942784ed79f6e16d42aa8e651ed113c62aa802889db13c4424899d09da31f44c14ebf9d7e3864278c99d109213c44b04ed58d061a7275fc9151d6f3f043058dc89d5316e43424ea5882213a421e844d18e1316e3bb858d0d29314e6298b5f08e2316a3b8c5cb0ee138ae2dc832b03ce38ac3424d778c3635da751c3d120251bbe2d085c504ba1bbc7e443e18c4e19ac2c883e120353a66335901f09a93a4e313902082eb18fc0ba4e8ba08210e26a9c3dd012e10e2689c5070b4a344c6a94e778f5a19da1f8cce30f7219da1f4c3f10ada0fa26a0c33d1a8119ce2cf86729cd718ec7524e298a8614fc1b18f7a8ee30ce44f681950ee208f20e1c6271cca06840e182b69c4b072c0c24e0b9c52038a700c5ab1b511cc63358fec883f117c398841e804b189c01380250575378e2258ef693bb274c4ee4dd18c4e0adc08c82bc8053174c0148dfe98f7304c3418c26805300a429f477d863a3faa338c5c50b3e19c43da86f504ba1df46f18c7a9b97244c00688f48a9315442a489ae84c7098c47b417182e2242a131c00d122905c600688ec800706cc13186f90dbe1adc00181709b933e6434a4d79863a3f2a2e8c5070ba21dfc6bc4cd78c66335a6bcc5c31af135fe1d983948ba319942e8433b86761da43d184af19ea17c46bf4dbb8b3210126d2c0f90939364605a824704d9362600688e688bb0cfc6c4436d86da11746d78dc89b130d044704d798aa23f8a4d2cd211b7511468148451134935d61c5842e9a9f16947414d47894a38926a1cc15162e08dc5fe4d3583ce08b23bdc36d0ef5337639b875888e7116425284728f4f18ec3d3468f8b821a3a658c45b1d6d31e62718eb6871b0e3476b4c318b3e3a0a315c3d509a9189e313862b0d392eae2ea8d46951739940be8f9094630e2c25049a58b9a13e4344481d879220724a6c97312de15444ba492b887a0f0c63c4847888e327a422c5d9085d21061d883968bd716ac2f885eb1aea353a41ec0bf04e920762e68daa903317046d5480f87b6328a3d8c5af00ee1ec23f8c43d09d2325a3d2c4eb0c72342a317c62f0d111e3681480db08b63bc23c5ce8f08a91d8e13c86210f1d1d8608f805f07620eec21847438bda19c2005c6d10dca) (q (ReplayFast.packedGroup 6 0x9747bf42d58c36377a166c3391c0d0b0e30a8fc2855b16742e8426d83b61dc2126c0db095e2dda0ecc1d918720a6c5aa41fd85360a6456241f584f639720ecc29503b1027e13c809e834718642d58d8f13ad06762e085e4816f27a4647862e816b13bc31740438086103204fc5071a8902560fe8bea8123167c33b406f9dd61312032c5bb0455010e1e884528083026c7b08eae807f0e0c66f403d8c62153467a402b8b5a0192001c031005a1b6c5c28afd0056000c01f8aaf008600f42d98ccb00822e0c5d4806f171607ec3eb87d3013e14545d183fb173901be05a826c807b00b457e86db007a2e8c05b82c2807b00f45d4809f00dd00f601e8043007e2abc001802b005a2bf40188b85038a147c2908b9d17060f943e881fb1c6e2e2a037c043007e2abc3eb8077105d00f6021803f155e00c45c286db199601045c18ba9013e20cc4178515007a0de45ce4043807e2abc0158031170a1b6c2dd85b500822ea402183af007a2e8c04f882e808700ac2da85bb005a2bf436d8379173a010c5d180b70559010e36d8031170a00ac2da8041175216ec01f8aaf013e0f94417403f800600ac0168afd00622e1436d8f11084e2e8c01f85bb044616d45c180411752027c0488832808307141d985390ac100fe016842915f900f61d783ad17460f945ce4003812a00ac2dc85b50b7607d40188b8500de32ac5c1802d15fa091c5c58233007a00fc02080430fc2206c0018811102a208c3f9863f1c023aec683409580622e140378cab170600b457e8247171602540fd8429155d0256037802d15fa00c45c2824b005615fc3ea80950d2a1f6204ac03100663412048c515173a0eb41bc406f8db600c45c28539175200b457e82471716206c2f08ba300db02dc16a402b805a2bf40188b850db62894511802b00ae02dc5d1806d0492092c1268091012a2e6c2cd8da11ac62ea42a9809f11ee20dc1a187cc80db00b457e802b016e2e8c0588aaf016a2e2c02a8031170a1b6c0d081a71cca058c29c8b8304562ea40fd809f0fad00ae0168afd00622e1436d8a25144600ac036842b02c601bc0d0409f859a17845c5406f8db600c45c2806f0a722ea4512802d15fa00ac0368427174607045c585e1103501be36d8031170a00ac512802d15fa01b45118075085501b60508013002201b4037853b03460e52015c02d15fa00c45c286db144a288c1248247049609346b6842b17162e6c2cd809f1b422ea417086db06c60f0401587cb10620674183839b033e154c3f28019106e0cf43f68313851a3e4a183c02d006200cc1c48a0f106a20dc2e4841e833b1f2c1b1802b1ac60e4c0ce819f00be047c68d42e1805a2bf436d85e117460b561d78c94859b00c45c2802d15fa091c0e0870285870ebc156c427089d099e02a80591e0232ba12cce2f0c4e3cba128c6670cda0cc20ecc29916c506ae31f8518832f169c762419189be18ac26d418986ae0e120add00501dd0556285850d0ac10526059815680033c7c000412d81961a9a086c06304cd03fe2c4859108690126024815681fb27440ec40e18322038423f8481143d0386541848b144100de3418698800329f401b80011422032608b8f5e806f000450886070c1217ec74c803680ff050c0aa40378b22160473d84db09b2003c0b684091bb232ba013c4b1099212ca000c00114a2009c539803713f602e42c485930a1a14440ab80590222069450e8a4b04a20b32013c03713f602e40008a5100fe2964084850d0a22054409c8145028e28bc50e8a0914fe032401380f10da6055c3628059034a1414525400180fe29642868511000204b452540cd8f3a191a056c5a70a2d01fe73980b913f600de0978a2e804f11f4286850f0902122c53d884114ed000600080bf004e0b1c50e8111006e0532013c07f1dfa2a043228026806f05140a18a73006e282203fc07f05aa17ec0a488f880ff02fc0008233039e09ca013cec714f500060008a81004e142c28688f311ea151c47b402781c20b1c50e80cd01f9000607086070a1614342ae81cf1dfa19542b08eef1f4a29ec1de83b3021a00041638a1d019a126c07f400194f20b54304850b0a2217ec0138291000202b405489fb141238f403f82b681c30b540ad80e1058629cc1638a1d017e3c2a0adc6090bf63e4415c8e5881c3284408481b1147a056414c81970dc61c2417040278362396451e8159032e1b8c384802701c2284408482e081c31ab472c8a3d004e06c40ac81970dc61c2450e810505c1009e14c8027022e2842013c2911cb228f414c8a1102b202fc0a686ad01c204e450e80c5058e04140ad86e701dd000653c81b100620b94384870b0dc6065c00081590d7228f41d1839f004e071c65c8a7681fb0b1c1618a1d14e6044407e407f80ce01fa0adc1b1058e065a06bc33d10fd00de2868511046608ec0d48a4a804b1a6401b802501ae0ca448d40d7806e035c012c025066e164c3048307123500de01b802511fa0ce40b683370ac616242c986090a1614342fd89b5135a226c437863f0b52075c4dd82591f3a16fc15b83110d06056c3b287150ee61d54699415b8b22181c09584d2806f05b42858511031221bc4678037062628ec06bc68301ad009601288fc825b07040d2410f8c123e4a012c0250d3101960eb8fca804b00940b680650652043c1a88a9504de) (ReplayFast.packedGroup 6 0x14544324361888e0d821abc3571c2224d21abc357123e110c48e46dd8dba24dc4818339115d1b7636e88810682238a36ec33f067a21f204ec09d03411afe65381688d2304ac6a640fd93a603f20adc12b02b503f607e89dd13e513163888d0f02563dbc262857b105d1a3671282b68c97151480c45c7862a07d22d5c6210f1915ae22385028a670a1c0c2451b89c2335c2f08b2c87c30f7c1f044c78a061ebc33b44b39bb63502176c05305d911762738125193a131a21bcb6105322fc21b0c31f06c10dee16d86350c950d860ea86ee83a3016c6e941cb8396074415d433b83ca3d42164c36106f5001e05386f90dee1b7c35f8787000e022a083c2b7050e0682078c10709661d1c07840b789de02da102c6430d3a08141648886840b2224447855106760814442888d07a214ca164c88f0aa210dc4458889067608144428ceb1119081644788950c8612bc34d82c90dba00f410288872052110c3ba42c989ce138c41c88871c320d2c164887a840b190c34d85d911260814273883910f609c4164c00d10fd0816321845d112a1a74257845b0a36221416489d7040a224228dc6430d361764334869d095e16dc661851b11163dc43ad85008a3734641c881631d85117631a887a81af117406b887a87ef16142c683f700d23cfa28bc50b0c4a18320adc47909ca36d2005c5b51ed100160d7800b0d86022c002800702b5133619f8e1c898718ec23c8d1109ca198422d84c30ae615dc34887630f7d11e627287c50d1a13943e2868f1c1d0c0613f812b06010fae095851686ab13fc81685e2856309747dc42a78cc6171a133c5b30cda166c67b81f30ad60062103c4d30c4211647f7401b9026207c40b82671006081c410801b0f9e1ff440386830f921a5c41384e51a561f0c3e087bf0ed21c94687851b101a1fe423c8dfd0c4204ac3ed88110fcd099e103882100361f3c3fe88070042007426b87f90fde099c40688170b7e16841f484470e561cbc392878906aa128c2f185451b0a3cec75c42678ed6205a103c7cf0ffa201c10388171d5a1fbc41a83e8840f081c401401b8f9e1ff440382671006006c4108207902e20cc3fc401b902e006c3f783e90e4e31dc34b8827106234aa00dc01b003e16dc25886970622209c4188d2b0f861f043df86ed0e4a343c3fc847908b6188426187db0af615b41ff820684cf1f3c3fe88070042000426683eb1042188c39882b10fee201c40b84430036007c00e87ef089a1dac5f98ae316e620340b082a71bd60884133818287d713343fb801b00420ac43f783c30b5610f41f588358e5a1ed441a483189ca13bc40184cd0fed1dae28d876b07d11f3e403883710421f3c34b88268f9f20c43fc4207840e1f3a1f4c01b00420fa2420c3c71b5520c627584a51062008400e8354906f20dc40348358b5620d241bc8370f661fe46188816906f007439287f90c32351a41ac67706460c7419287db0fce0c9c3e748338c3211e46d78dde90633ac439a451b8b3a007c01085470a350fa622383e8905f17dc17f447988b611e2415c67719b6020a09ec13d020a0b143238f37197d034e089814501a520a60d381a900ba005c1ca4601820e042c595404d809a1802411c04d1d250f8602683e0903701347744761809a1d8216ec04d05b920560269034902301347ef4805809a3b223f9c04d1f091fb6026905c8af301342bc47e5809a34a23eec04d20451f660268ff88faf01347d647d5809a32323e9c04d1d951f460268d0c8f9b013476647cb809a2ed23c2c04d1ea51dc60268f54845f01341174765809a3a2238fc04d19c91c760268e568e17013464c4709809a37da381c04d1a351b9e0268d648dc701346b346db809a35a235cc04d1a711ace0268d1c8d6301346844153809a054a353c04d19710066026801880bf013402f46a58b9a18e42748689191e1fc2323c10501dd19161f18ea4804f0e9c013462f850a37ea316c65f1a2518ae30c8cb08b4f185c2d342e7887e0b9a279c66d09e505561de81548bdb1634714455f87a2378a0bac33902e90e76310855e83130e740c4409987ba02622e8c34b1d6d172623289de8b53029438f42b78c4e0ada15ec62705790ae631382b8800700bc00141938cbe064a27bc63109ed169e32f8c808b4b16fc6aa4563952233022afc27b1ef90c5e30d83168a77198c80645358c2a3a7a297c6151c110dde31683768a43189c753451f89ca31fa245c5a11fed00260a08103018e122c0048f0e804f13f40134519864a0c8c4274517863a35c2282c5b71985134e3108e268963188c34243858caa361215dc62705750026362871d011a00241c24209818e0822244c01b014a1aa223dc04d0abe08ba23ac09b0bba0d1c6d1444f809a17741c885431946354c0cf8d1d1aca03ec25042598236096221bc59d0c6612ac402441f8c6612ac72643fb8b861d54399843f1b710e8e39c87070c6a0b6c75982cf0a8a10da173c3c30b86106a07ac1b1058e0b9c79b80f4873708e411b8c0287272c34584823516310de62238d8309c234843ab8b2c86c7168c0ea825d04050d6e2dd81e900f608aa069c7850c4e034a078c10701e102660f7809900e10d5e223843f12450d5623d85ed08e90d4e2dc8187844e08b40af8186804f042c2408141004e1d1c3cb434383aa0c647e486b113d90c1e2cc840885c3))) (q (ReplayFast.packedGroup 6 0x20c419481510987334426189ba90631a643418cd11047028c41189ba898725cc4c8899d119223dc2d584c312c20d046768894904725cc48a8991133a23dc19e8822904f16c474b451f8c32116c707851e821b08e4086482388b6056a3f2cc890999028e76380a28fbb28344d146db88160f4c7f246778b3e33f404845c9913e2282145c28b050e0cba2cbcbb9157e04bc5a4456397a22b5c0978b6481af035c7f388308ab70a8c79844c187a22112051c0a30d06136c75684de853b267c14e896c809b051c02641a99bae06a2122c1c104890ac62d182b0891300b424440dd820603721fbc0b9145906b62ca83f682e706b40b944979d7e208a005c55b00150f661ec85c8884717147ea43bb83022a2a1d8c0150fb90e163088fe085e719ac3f24121844205a2051c1510146048417986590145046e2148213084503464d1895d09f2262a051ccff0146046c4f283b1070a3c3406843b18cce0e14051811b13ca158a1c2c3bb1eb2028c1d8838501a3046c71780df01a2165a1dbc6770c32414a1d8c66704b20e167bc8a1086072dc45228bd88147028c7ad8303104e10c424b814a86073d6c41080a3076e047c3288147028a10c401d83b109263cec26086db06060e1434c8693086a1e141984385828e10c401d88210ca2051436d83030d2e0e14524832f0d02291c6ac80551ccd29263c28d2506a1291e11589d70b1e10d2051c827014529160978ae08147289c08f89e502721d1c0518a43943a105c51744538182114a4f2c655077d1fd64cf87f513c920a629c8828915710c407f8d4a8ca319f4328869c8b0710542c148a589c6221a44fc8a509de139444f48a59156138c4524a29906a2a542728f7a8b073f4c4b343b7945239bc2c183b6948308dc55c4597856609646e385830b2e3f3a48fccf319f60672135c91f17b509a6135826900bd028e7638d591eb633fc0518a43148228ba521c91f143929060168e4b0d862874521812f14822b22521cb4b0bc22df2520c01d025e04240de8aec947b33fc3a341a99cca06a414382b6923f2eec2f08be48737216442f88631b0621820e3c91f073505fe0e38a36801705fc0054a3b90c6243c35d88f0946f205c0c54a2f95f22a8c0978b0686430c8472a4a2d9df239ea206c40d0b3205a43584419883231aa513c0c11f0d2896199833104420aea0bcc1790a55106620c8b2093c30c6418e886c85370a6c4f04a238ee20af2510c16303410a6e14d8b43052a2cda299c5331dfe1dc250fcb35026a2aca50cc5bb045910fe0f2822a8497308c12580a716410e6e21f894884972864611409d849602721c9c5db069d08ee1cd83930476307a50ecb7315c604bc5ed45639e1a09621dbc4071cf20f441db856306ba10ba50dc8b3117a22c400688ca94332e846208c071642161e0828004860f161c183407187ae01c22a1ccab034a0aea0b2c5431d86059465a44058b0216442024a118b02164420648178a660ae2160ced90582205a299c533056908ee11d8bf69417372c4b8429b93c20a6c14b8be694130ae415a860913b900161638004843b0a1c15d420d843a0832503ca070c123a62503c8931b910e6e1cd8392940b0c541918918843f01ec03e8f4a841f083c10f859a93f716042c9822c93f316146ee46a38afe1a8a066c6150f1e03324fac59d0c223aac72649f3840a2242425c84b10d527865f48c0f05322d124efc8e7088e23c24eec2231cd1275e2c2900693a722ec22188c293a3244c2a38910927f3dec2718937910e097442d4867828e38620c7c25d10a6219c0c788548ce7186c339437986f22162481c9031e4626a2491c88b110a0de444b491f8886111c4a0491d8b0e36ea481c5511e0920e605880671072397a47fc5d911c710d421883d9072d23762a985db1b39236e70c8553057e1282449c6690606183201cc03900bd220e70c869891030b1c17240438086115243ec1450941212e12e8896887f10fc4ae4847888a11244a44837807220da41cca0f014120de3b8801902ba0af241ac86304ba223a419c23504722bc209ec0cb027920c606b889a905f16d43128524904f047c0a448218cd2199c34c46c98c06044408f849c882b138c2778996831316042c884088157105405586c90311034e0a28cb701a5207e14b829b17d906f60de83a8902f379400c47bd8bc215ec3de4005846e001207ac10501e9204e51c8d58873f2a7c579812f160100261cf841300111d2627184ab0e92020a406c3c10835201e2308d990105200e08784f28ffb16843aa872d07ce40442f1477992321de447d47f78a1616d42cd47ef994231dc13f833d1cd50a8e31382a28beb175c1a742f18cc6111c1e385e90f02343c2fa82f084230844096c15f030503c606583a7025a132407847db877a114a25dc11f097507163138dcc820f39940e281068f9f202464780b48f931e946fc8d468f6312943d284eb193d1ebe25287a509d6211a3c6c78d0db11bde2ee86f68f2704ac17f8cf90f251e3639e84d2834b05940d24789978a2ccc14c8bae8f0f18ec31b863911fd1dd622387b085bb3e2c16e476b954e2b2c14c8ab68e8f2bac5f1812f16f51cbe767814b0166017a395c2790c7637ca393cd1902c6412a37bc09b1b3907fe357856a83f3327c34740959da602540fc81ff1585025604a8ab6868709741a146ef83fe) (q (ReplayFast.packedGroup 6 0x22242b688bc8fa70c6443047cd84ba222a3bdc9f3112d1d8e2a889f48ea3278c43989c7139e01dc56f45bf8b7e254228ec9571176216c4a0851d12bd14f66c3808a848b141c3bd41cf848a073c7e841eb83d62942117ce17045d0e1e2ea83870aae14f22dfcd89128514c619e88f88227044c06a40418ee616fc2a690010a6206341bf80408e9718e431e89b48a5309ec29440cd84f603323a0c92f11651b7624987508c6f27b447e45718c32186c45e456d862a1f92294c0db20b113ee191831d11690a7e65580ba8387070c14f84f58d2e0a721d1c27907450fee831874105610a7e4ce89a107f6070c1a5829f1482370c419429f87f6167c0e18d6f0ba20a7a1fdc1c3150626844878a0f111e23c44f68ce30f7215c44b643718e82178a14fc97d131620ac4ae41c38386268a0c9c5090325070e4ce837109f60fec14f83291f6a2a2c27a883512fa3ed41428639061a0c2473e858f03860cdc67987c30dea262c6d5856d123e151429f888f10c623c4801899a89eb0dc419383fa853f0ca414f43fb92fa26741fd88c30b82262c27a846112da23c4310872a87f726741b8863909f60fec294834708fd14a61b884fb0b8220d431b833719e61f0c3aa862910e214a42f48ffb1cb610ec30588310d061f3231bc47f06e114a641a8a8087f718e4330832b03ce2a446488e0b061a0cdc3058cf31cb61efc226896d08b2230c1fd81c701b6284a27dc97d133a0dc454f83710c7213ec54f89a10b82167c4b686191b660cdc23f44fb8b82262c4d08d490e9511fe76787d286e3243c4d18a9d06e2268a0cbc61d032d0dc64be87f508fe1a64311837109ae27bc51d84d70cce05b465e871b07fe257481e866512da230c4cd845904f6188431b437186e2218c18c8a3a86e311fc34c87dd0b7205b40f1852906e10fee478876311850dc61b8863919e21b743e185d7133a13ec4a4895d0b420fea36ec99d129225744cd81c71d3511fe14e897d0d3211fc447863915161b7426b8cf10f7e1c4431189ef0b8f27b4478447f911e0d4436e88130b8e09bc41a8c1d12da308423f848118362e1c79d8edd183211c45a345c78c721b7454585c719e21f0c3b9896d11e211645278999125e3dd42a2870f1335171e31c85c711851e4e09587930aea3532040c66501011a9e06c82ba877b3e7c2b086a7077a10c2552c191099d2a8e3128e9c953f29041938832906b20d44ce4a9d933a17044c5897d0d22243a3f2c33f0fca1e621dbc45901b60eda548c32b1c5928ee51d899c9517170470a4a8393420c744874a8192ba1eec4a449ef86220c6475488628123338c3dc8090886f10dc61b479186620ccc1438177057513ee4be89a309f6257231bc5090f223f6c31b89ee8b0f029c2c34a7f84260fd253ecbbd158604bc5a6459599aa023a2c5c58b0b2a10d253dcbc716ae04bc56648ad846a20d44564a79838e267253bcac5169e04bc5df4a73846a3f12538c66b0b0a16341ea8fba94cb071c718418980020da40c445499206269c2a489b68fff260c3ff89b894c72424252890a94b3254c4ca8d83130d295e4bb84a5130d07be4ec844303dd016e02d8e6083fb2a940fe8ab493b325cc25289828fff253c4648d7713210ed62fd865c86bf1fec25287fe84eb0ed41af41ef92ae12944ac40c383de01c202cce170bba016406182751c2e229c0e844b189621a6245bc0c3173d13be277898909d2259a323c2c50c8d0d9e1b389d88fab1f4415c45b58aaa1f520bcc5b502f105fe10b817e817b02f47b58dc107e921464288857063e22da3c3c3d507b61132344c7870d110d9e1da83af06cd29460cf825290330f1c40c4a4f8c3a141c33287c10f2209fc4784a4d89d63e5a524ca49119234443e287a48d771aec47644af948a25a42578984949738ec18c884e949323046c188b8896312c434d4a4799ba13fa0b8c98502e225a2522c4ab094a25d2520c9a10646230a506c2eb1419284628c886d063e23324f0c9e110aa0c9448c4a0790fe0c7444c44ef89de13ac4ac489383ca006243ec1771ba120ce4d0832510c5208e43e86948ca32f545b5812f15b9098e13189b6800b2c8c6128c43181200145d1455b96d22f4c0978ada89872b945ba812f17b908d6261855b046a08e454e455b94822a82261c43f025e128e251823504722bfa251cb05046e2ec221fc833167a08dc57b426384c625ca147c28f0ab610fa0d1c8e905b622ea087c1a30b22043c4498ce0821f054432888930d2e208c32881a30d2e05b405184a30652043c13784c291271a0c328c6510346162434c884984e20542328c1a30b221ddc051865113391f1e67187c6906300d401d84308f43116c69841a39d8e068a328c0a31489124e19e88f68347068c051899c834720c434b8a471062028c24981a312e5124e2318651140d068e523883101462924424865101460c4425189b9132228443d081a31c3217643ac894f112613fc1e884931d7929266b78a49142326e44c88a1112c129264c884e312c128466a88cdb1421212642484e71321291e4188697148d29165228972948f028c4b98a45092e0cc2522c0a3062224cc48a89b91322186422d8f832052258432a88f71c0a383413f87b31bd226ba516c94912ba223c461886313320f0c3744a1186223812506c2e900bd228619e88e89063028c25186990d06) (ReplayFast.packedGroup 6 0x29a461988590a52129a0dfc01b00de067402781bf1c3107d6161888c837f006c6b781c300de0d340df8a0b04c618542a68cd70f461e743b9873709a6222483188ea837f006c19b819d1ade05b42dc86150c6601bc0e180bb0102204c0df408191de238418a8080837f1854255863305de09e416d837b14ba296c623879d0f3613843c78705090e0b4205dcef10bb219a41ed859b03d207940a9404f838623e413c80bb10d60c7c0fa891703ae06fc02782f883eb070c47c82790c820d2c2e88553132626c43318509040e25d205dc8f90cd216e40b68d6f122e0c540df89ed112e0d346bd81e30e36154c1ed83dd1d5e264c65584e1025602ec0eec68317c506fe389872509a625d2020c0410f45067634e806f80361a5c6b7903900de233445988c9116221dc048c31d012227b2037c01b0bb21a5419b8d6f0d2e40e40e1806f130e242c18b888a80df01bc48a89b9062e2252037ca0500de09ec0ce82f90f3215bc44c8889094a0eda0cec71319c61c943dc84d30ce625da037ca0512322424531806e832712ac62e868318e90206230827b025602020b7ce3b149622ca09bc2930f8103a67bd899080ef1c94269401b80361a6a037c59f076d009635d890a8037006c012898302de25ec0e184e50b8222fc4b489410c421cac476401b8036070c012816f00de1a642db83d101d2200c09b8991119224544288076826f13ac2e087a5026e230434888b2826f1f0439287bf1c76134c48484c512d503a6275863901d226444648461134a1cd4269897281d313ac3d287c50d5e03a428080eb894a22f2074c7a50f821c943e187550dda16dc31184d310ba0c7c04fc88910ba0b841b182b11f6225ba00dc1c3004a05bc037869907a235ec27586390c86006c04f81371182232431c84eb08c2269439a83d11af6170434888b309a6027a00dc3d11af605b433385bb09d6079c6628cc30b7a006c34487c30f821f1437a87730e4a1c1c35780e912e6134c46440e989d618e407488c110ee231c45888bd1b5606541a0870f0f7a1ec2074c4eb0c72134c4b587fb111223ac4b88dab04f206541a0870f05a60b3c07580e905ae0f2c22f81dd090a13fa0b7c06f0c521a6203bc27b0f2501be01281c300de01dc4bd8945130613940b784bd11d905be0ff87c480ef01bc01281c3149201dc0b7891513220c5436e416f89d617043d287f50f8a1a44357856b128d01de01281c3032601bc524862303ea06744c88869129e0c7c6c185af00ee0f1c3a7872d0dda0fbc1b48203112a33b423a825b037e08040b7902b134d080e18f86610b9e07543748c87104e269a0cec1c30b821e943e187bf0dda1d54687839b0b460c7c16c819d1e0e15144a38dab0af6080c6b0816b19de252a16cc25b19da20620fac62306561364754419380de070c012819312f6261c4a2898309ca1e7c2f58d0a832701bc0e1802509d629243ff87a50f7e343c35582d514b101be01281c300de1a640fa8193130622fc42f890b1c761aea0c9c193101e3fd41d78f5883eb188c335847f1cb60d1c22b86071ffa07d445f88c911721ebc45e41f583ea217c4a2898306c2222a0fac6610c7213ac0fa897311ee036c269862104f2285c7f741f58b821e943e187c10eaa1c94269894311123d8c42e406f87b600940e186990c4635ec0378193121622fc4a28983111625a418a85c1067e076c0fa80db0c4217cc2f886fd0e6a1dfc1ce84770c963a520c9c63909d6027c09b88c90f5e22e209bc4eb0c72036c26986210e6a1f2463b8915099a225204fc7e5121101be0f38e5b0656182c186402583862624037802510de265c23084e113761dd44aa83d1119e0c7c34c85b7013e200c197891b02562f3a04fc8cf04de2a544bc84a501b630a47178b4c811318942ac837480df233c0e18989004a01bc4bc84d30e7e1b5c39d86ed01b621bc18f8089065e324409b8954811326ec43788b50c52226c044895480df21bc46789c105b2322a012c1930c36246c467827b062a19944c48667004a070c4dd8637132e1184270812b00de131473a83370f021d3c3a687530e5a338c17f90510ade15d42bd889b01361c6c641895504b6111c1f385e706d21514417809e8c6f186c0c9891b119e0c544c481c307b625e46bd84d311361cd465086368103020473a43cf982a161c5fe435986b20f3a3a5c0971dfd186e46781c3138226246f082d985b21eca0c9c1c30cda079c0c9832b0b72233c416898911fa190413c8805132e198c230830d1cfa0a3438e89b50a1225e4310878c85b31c94269897883270b640e1883303ce19b44e088cf1312265c30d846109c2357c4aa85bb198626ec3a5859f032623f2419c1e70cda396c7bb89c1131226ec22b88fd0b76330c419494188c2116c4b44859917a25d416d88ea9083097444448199032173c42042d190e60b44477484190823dec12e88589083260c4208990858721cc460899111de264c161898e908321044a7481991362254445888d1032221242cc86f10be210442c43fb8a9a0fea48fc5090b960a9a45acced08ea070441e452f8a5e1f02439c8c110e323bc16d89929067167c3208193936a064c467409f91fa1904467809f135920ae47d809f13551fd648a890d10322412253c26f065e245c42a887f11662454253831f01b609746098e2f1689193632688ea8fcb))))) (q (q (q (ReplayFast.packedGroup 6 0x8ee78e801b141e154c72081a71cda0bbc34a858d0b1e15fc11886ad02861ddc0df822d1c76078453b817510e220d411a88a48463154c101cabb06c907fe34e81f980361a542c4858d0b1e15fc2a98a0f0cd21a5c0758fed1cda39040d381f90ba207fc08782010222050c18781bf02ae30fc06082bf1bb2136c50e823b038e2252100c49f06ca12741d9901483ff1a542c7830a83f3006c5078e6d0cd21a542c480eb0b1a163c2bf8139066228140fa81430eee06fc0f08175045a08d4074888709c622b20fac6430d2a16342bf847d03ea118c68a8e5311b6137c6ec8d5883eb136c5ca8bfd01ea30d20f3c1e70b721a8c4fc859a83c32f3c5b0812f15a906fe05c883902ae04440a541a3834623520cec12f16bd061e02a82ec81ab044406a417584622d1209bc5bb030d03ae08b8f28816f272c21e89da816b30dc33c8c328107051c0a28bcd162e41145ca4049808e012203bc12f16ed00fe0e88f5e806718f401f401b838600cc4c1801b12b2110c03b897b09c625a464e902880ef00cc07581c300ee261434b8033117e25a406d81c3003603ac277808309ae06fc5bd4083838600cc4c18989003613bc45f896901b6256422185c300ee03ac22680830d0600cc45f896901b6070c07589850c46199c05a8315063e242c42f8a91066e38d205aca671ffa2d6a041cf0916e501de321803301d6006c45f89591002260c22184b9095e25a403b87cf18ae262418a8579121501de02d844d01ca135c12640418082270c22389d48083110c4e44033838606740758033008201dc46080831a421d5c34b88cb119213a405a409f8d2e286a020c03301d61a5c03b81c3033a13a4522809f0082020c2d58d2112e61d5c05ac44316590106274899112d6110c020409f92ea16ac4c940778066070c0ce80eb00361a5c27484b9148a01dc2268a6518e101de52284e909ae31d2019c033119e06740e188bd119201be22187b0806706740e18077006601bc269873518ee090c05a848f0a62245a037c9750c9a2422019c07703860674019806f094a134c2d587351e92265a037c97912d624242e686908067070c0ce84e90066134c39a8c771a02010422189ba806700cc0e1819d12f225cc68087c50d5e2022019c0eb0c4601dc0e1819d09d2006c09c84a506be298c4bc87f904f60c5431c87e50ada00cc823832f13b207bc6808cbd0f861efc4b887330eaa1c4403788ea8067250c019897280ef070c0ce84e901d6027c32184ab097201dc5498a8f016e020c2d58d111bde25e205bc4ab0c66265c4b58d0108b204da03bc4ab0c8601dc26b81bf1926093412182ef08ae216447586611a02296c29740778956190c1218d01016e1f0403b8942813f070c0ce809f01061d3468887250f8a134c6808978813f06740e1809f137e05d44ba409f83860674075801b013e07844cb896b0c42036c3e4899083c318a40f0417582ea34020f0c4e914ca078427480411286020442e41e195220cdc020897903f225ca04fc623094a25e44b585cd094a27640f787a50f861cb4376875503c2250c2db83d509ae411c71583111f4e3e4c04f41e18786326c2d08f0707da217412d80730b720cac69a41bf81c611ac649419d8386006c0ce895b09c2118433181bf12c612ac45d861512ae134c06d87350f4215dc29a88e8833b006c0df819d0ba2077e483896312ae003447441bf833a1a5c075419d8036070c45d896712ae188406d87c912c103ae0ce88bf033a03ac46641bb88861d22075c1c3037613a40ce81bf118e18f41c181df118203ac40341df833a1a6400d85d1066222cc18e8c551e3a0e620dfc1c30376067434c81bf1182020c3a78d110e661edc1e485d309d2371446281df1196183c45e41df8aaa23246ff85c308860d220dfc5d10aa622cc458833714a622f20ddc01b117606760ce89870036070c4ac81bf12f6260c2718323037506fe0ce89870d321744507890b1116260c2cf82cd11d901062528040833b06fc0e1819d0d32077c1988a05038613a44098a5718b9077e2e8899501061d3c3a68d210e661d5c0ef89bd0e92110c4dc41df8ba226541e484610cc613a44dc85c30886106c27f837f17ae120c6db882a837f070c6f087b30e4a134c4b9819d03860c8c27481bb8b3e110c263419d8036259400d81c31bc21ecc39284d312ad05d66fc84d2810310f43948c9a80df1734037833d0d1615a417d857b03c2077c2f48127083610741c080a70a7901be19f87c71fb900ce3d287c50d5e1f0c3aa87330e5a173427583e91d2a122c1738d5d0f7627a464d83a5006606ec05384ad04f9013e12e86768083291c269401b803601040378d6f1435010600d806f009e23b44c2863505b61854040888b069a154c4c0898300821922040c61511da0b6c040890b0696154c4c08fc31305020616d831513da0ce40ba871307462602027c01b00de067417781c30bb2013c31984ab0c2a06fc100855303ea22d41978e3b03fe020416d8813186507fe4078ff519220ebc697878a83eb006c0ce82010aa606fc0e1806f009e12ac31982ef04f207fc0fa866308c2138410141ff837e006c037819d009e070c2e881fe84f309bc47b887b10a6204c18f820784ba31ea101c61504f20b6c1bd8a611c9d08060df801b00de067402781c306960d340ffc4ab1c760cbc17784b914d6) (q (ReplayFast.packedGroup 6 0x9e24e86070c16127c1c8837f0a8a390402481391c561b8c7c9883d08560c3c8328337026e009c1258421084a166a09bcb27174e303461585871891009e0138a9514521e544d7402797122c345a58027184d048678e8e410092094407d80f902861f2c0ab802305ba03fc05f84991dbe06fc195828e813f3fb400d81a3021e020c34c86230cba1a0478e804904a200dc22981ff026e127c24e850d071e027c5518ee31eae182c233818b065e0484100814706a21c0410d81f08403052c79981f181b62872090c407123a04840f8418b9e3a114c7208049003604e471586e3107a062c2cd830f02d21ac40a38e23049628bc3a381c7082e1d420ffcf1d1c82012407c8023012a1d1a0cecad3033a2f320fecc3516a604c45e141f1880e1ac410f41e798de2dcc2388c6883c32e045838bbb0b0e2eca0dfc32f05160c146ad870a8347020c34d41898832104c20b8b1c830731340138b92806f00dc26c41758d7e08aa010c01d00422dba09bc3651f32080201bc083006e1a6a072c8f11346262c3d3895c81a312dc25a805e813f127c29b9014812b160c06840378106006c01b83d103fe199c341867f0cf6027c04a840107fa20c46fa8d251c823c7467f8fed0046197407c8d2d1dde158424e852b0c160844384842b06a2052a04ac3d1003601247208f1d012a177404d8d250abe1d843e587d8812b3fb4720801b1cda039407b8e7d030604dc461884f119e23042728094826f39b414d8835152a03a4272876b086e04cc3c440f782de03da072c0490e9608b435181e50abe35643854037810600dc00d81ff013e19ec33f866701063c7422980e51d8e356467f86550cb202cc0c4813702ea403c0f3883501a229f20bac24d047504de78e845303123904024801b013e199c04181371cfa403c38481e70306068430586b919de102477184a1028a05d40f8829b063e07f4426417583c205d411a889e826f3c742298e410092020c00d81a302de08b409b89f91c060794183837306a208c20d1c0830b06078207bc351034503960ff867b1e3a114c024867f0cce006c04180f70312039478e8453037e090c126c8c3062a243a121cf1d08a606fc00d809f0477020c06881e081ef3c7472080490172008c73980f701f2197424e849f06ca35fc232853700d2100c4498f3c837f012400d8083031206fc072ce7d201e1c247f68c3f051a17fc35c80e50812099c77141bf8036027c1018083037e130c0f88315082a241a0dfc01b013e080c0df8315122a110c4834231829603ec7a68018840707d40f084fd17962b440978b5c83ff020c34c41fd83fa39942518131087d07f60fe8239103e2cec14a8b5083fb07f414b829515dd07f6581813115e907e658a8b930b0e2fea0facbc916b604bc56741f1919e22ec46088b1117a230c31d8450837f274c46441a381ae29ea096c1e50dcd039629b85de81c72c5c1e78b9481b7299453c409f81ca038c71780f68107068c6b780db013e006c0d18e19028a036c7f6869d01060e447068655093d020e00d8e1918fa136c7208a0f1cda3c246b78331028a051c2ec8139034e020c7ad8cff086a3efc5178faf13f235ac28c8bfd0b0e2e52041c01b1c3231f426d8f1d1c8201245078e6d1e1235bc1988145028e0cdc2ec84110cd2127c24e860b0c0e119c80a8561025a030401f842102ae331c2cd810103a6020c0f888cd116615c41f54083986a2ff45ca8c15058e020a096c3310bb2355c21a8f470d6606fc19d832081b7006c0d18e1918fa3fb40a281471ade17645078669027207e434b8e6d1c823c747848f2d093e12741c885fd0c0e069c2b2812d03b21a1418881ff10b2036c5a58af91656161c59f41d98b6e00fc7b2412d8bb219a4341867f09b2355c1e883fd07f2166c2928353025a38ec14d81fd14ee2ce40fd81d90532219428a8b5883e313ec46b41a383e2068c1a5809f034605140a3834b03e2006c5078f091fda39b434e8d2709b607d47ad8cff147a290c45d41f589b60cc4100849d093e0e3c2788457202a3b8c7ab81bf1482237c45e88bb119a23042cf861918f106fe6298d4310f1068e7f681f10036154c34a81f50d2e390478e8f091e5a0d940a187cb037e080c34187471f5e290c0d142038b1e0c2c50d41f58036154c78486951fda07c45078e6d1c821a7478e81a703ea1f2c62d81bf09b628747378a6511a107d600d86950aa604e41008cff021e1a8c50881f483e3006c33481f10696051c0a286931fda07e434b8f091e5a394c24e82030462181c34181ff10e6216406d8b7704762cc20ffc32f0d021a0c7848c491f5e07fc05c8a7f1f7507fe5a98b8f162207fc62242038d2e394c1188243186a080c26c424390e6216406d8b2f16ba08ee09584c9122d08c618a8263121e242448b890d2062241a101ca77186630dc5878b8d169e0ff40ffc02711b107e67f6801b141e04e41988a051e1239b469384db172a2d7c60a8b17186a2fbc2c38e6517f907c634a85bd0b1e154c50781f905de08c42e881ff1c823c742b282030d5a1f2c0f881bf15220c2c0c1868319de39bc3a38faf10e6198c28e84e31459080e00d85531e3a080a118c1f905de006c34a85890b1e15fc2a98a0f0cd207fc7368e411e3a159411d86830cfa0cbc7fe823101f61f2c0df822b1cde3cc430684651f463ebc42c85491f51) (ReplayFast.packedGroup 6 0x383212fc69d11060d3419b830b123221fc12f885504c224442cf887f11c224242788e8312261ed437a900284c309740ea830b11c224642ec86170b4a19c4489425f86160c54441834d10fe171448c859f0cbe23843f587e70fd20cdc2ec866905aa24141e885bb043e074c0f481e506363b5c05d904b1d860e34488890d12160dfc00c850709c2118432080c51b8a169c3da87b30502108c3b3874504be09841e583cd091a1a7c25684a90d510c6e185887f12322384489831b1222185c7b9876f0d56377a18dc5d90b7619a41e8821f03ca07a42af830b0fd6006c04486251b9e28340c0837300321dc406782ba85ab0c2c18a8883069a21fc2e289190b3e2384223831b12260b542f1854513a224bc00d42d58f061e0467486ab1ee61c3c16a89110a8a1d0218dc44710fe17142cf85d91dae24446e287b50f661d5439285e30a8a38344858d8b12110c56185890e861f13b4270893085cf1384173404f864a013a185c34b11050c1664283f909810266034809885ff373c49783b90caa3a82152c2a5043903c624084fd01e10bee79c864685c73fec171407f822201fa17cc1d504ba108a178c5c50a9a0dc483142ef8baa346410f8d171441056e095815b08f217c42fb8d111ede15ec2b98d9285db0cf431d84791a223dbc2bd85730e320c02173c12b1b290b8e69e84ce85c3172c0ca8fd885bb0ebc6ff40dd81ba1e5a16dc5690fde39da16cc5070aa215f216bc1051e8a0b8a05bc0b7088e110c4e242d385a60b5c0998bb716fe2c142c38bb085af2af45558aa10b0e2ae2169cac702662f02168c7b50f661bb4392836302d61a9c6a3422184422222167c1e911250b3630c861713cd0b0e3138e488583282c4d842bf8d6635d400c422190fe21ec0068896820f195c0834053872236f467384310b0a014c110404f8b8a013a15bc6e704f50ace2df890481ef074c10f4001800203da06ac00101a9044e00081128177000405d405980020162157c00110f9083e000820e817b000405e411b8002046a155c0011f750836000820c854700044ee429b80020a8a069c00101a506b600081ac85330004279420b8002082a14ac00119650966000825885270004398428f80023742146c00107610a2e000903e84fb000438d41198002046213dc0011b8d01a6000806884f30004797427580020aba133c0011999096e0008ede84a30004290424d80023a02121c0011c3d08ee0008cc884630004453422b80020fd2110c0010f55033e00080ce843f00042cd421d80021832108c5450aa200a4488420192c60fec443418b8c4e0a140c541ff925e060432b82b483f3004c00b83df02a5048e09181bf837e20ea0f5ce471b3d078641b8f8083b30c7448a41cf908221720e5c7cd10bd072638f87d1066105b602a81ce8083041402041558bae07aa07fc3f304e902ae29982b8808f1684178404183622202000c00102aa072454d8ec701fe142c288816d1c8233fc0c280468003055400083690082101406480aa8083055400081c9153602ac1fb89ff00820f940648a86808305545198f09008200041b4850b026629b43d482b314be3e3c4e6404782aa00041b48f8f008d02ae020850d0a1615740aa8001151a2a6c50a84710155055607f816d02aa0104304850b0a2239040a881851baa0adc00d41c980823bea0aac0411da903fe020869c81570104781402b863600aa023c5930a1616041158a5510c9010605580410c12142c28886591d8e038415b804713f60762070c01b02a102ae020810f1025011e67f8041808e0324023800106d2164430385930a161604286850f0bf602ac32e81c91ce6015c05980b9017e37640a880ff0456006c1ca82ab09363b740e180e1008227f45448a3f0dde299a055c04700020da42c886070b02195c0a8801b0156102478d849d038605545468a9709fa2a1a0aac6090a16144426f816d0d061a32055cf13008d013624280aa808f07e400083690b22181c30485810bf63a6402383b502a2006c0e58155081213640f040478c1217ec3038e9903f200041b485890b221604286850f1ce6015c02380b30182376407f84d9072a1d1c24d815101fa013434a41f98c12142c28880b91ce60ed40a8801b03960aec15c82210309078651989ff025e2852025c04b008e11520ecce4103090496732821d0341037e00a80de82470494091890c81bb388406e407795ce01dc5ef41bf8256210a0d1c4a51201028e051881283171b8c187416f96a205bc5a3410d8ca23f1411a810c82f32a8455c8aab0b0e2b1a0b7cb2915ee161c59e4137943e04c40998aa8821b172444f88a909f222ba075c1b90219020e0f08bc2804f035c61781f91821006e00d802719a2006c0138463010602fc7638da502ad020e013801b0eee16447568c7d089a04dc335808300921a6434d868301d620144fc816f01b607d209bc027003602e43bb859114e103de10982250b35009e7848026806f212c4db4027806e006c04180270d32012478e84b11bd616142dc85b7007e0df47118747012a076469283d9028e0b0407b412180321b9c518409f893e00ec38140279fda006c0d1810f01061a64311865d0d023c74720804904a200dc04f8121093e12741c8860708ce1584013832f026e052c1a881790e3600fa0bccea31a4a33640bc86b2826f025c21581e50e15))) (q (ReplayFast.packedGroup 6 0x383468c85d5201234b401a842f1bea3d1c2c286b302ba14ac2b340359a5a00ae30185fd1c1a34642ea856703a20f442d98439043e0924177400d80161a5c00685d904e2098a006ca0f04de1764006866900d600f4015801b0c4e090c7df402b8036189c01e800d0bb2002c70c80350622002c0158a0f0d2e212c2ec82711c32003401f814708620e440c78220806b1a142c28034809731f426c402b801a176403a80bb1dc2136403a80bb0bb23b84005804b0aa60d341378813001a1a5c0e18145005603b44a28447184503b61378b8918561204613402b81d200ac49140cd89fa30aa05dc04b028e154a03ac00d0096030422a8b9f05b9012e0258f1d10ce23fa025c00d007d00f6006803d07b6136201ec00d0bb2386401ac03f1ce100ae42581cb04ba0de4074400d801640e42ec82710d2e0884006802b003600a470c83370de2168c00590390bb209c431a86970c4e0a7450582f90e2a1e8c01a8909042233d2006c5d904e200ac0148855001a2172015c00b0d2e21ac0058697207200dc70c83370bb209c401585b70cd20f4410f81d30052168c4d88917112e108c38a8035863227b2015c00b0d2e00ac01a83191ade245a01ac00b0d2e21aa015c00b0d2e17642db866907a2087c29680290056006c48b8a0f065209bc03a8897006e06545fa402b80161a5c0148a0f112e00dc1364029a072006c00588eb0056239c47b85a110f6171434b88f90c4e0a744ef803509ee16c447a855300520d2c2a288e10bc61e0c3c087250e72343c0768fbd04c223b201ac8f911ce23ac6be88f2805723dc005801b006a070c015869711f221ec47688f511d600f42a687a30dfe1d5447782b109ae0ffc429402b801617642af855301ee012c76180350b6e1a5c06680bb02be00ac475415f853a058c0af416787760cb4128416391da1384477415f91ee0a7425c837f185223e447688eb11de39443098f710e421d6c3cd851a819b002c34b8553069600d4137862911ee0a7425c822111da12bc477885309c20974614404b8016154c1a580350bb216dc33483d1043e157c34b8017002a058c0f2815f0096059c29f84b9053a03340b68deb062223dc11084af040e214a0b6c669019a3bc42db8f411b821032066c67b09ae11b410e40358bb2002c2db866907a2087c393800b0d2e0a7400580350bb209c467583d10d2e19a447b88e111f2088447a88eb11de199428486310a9a132401e845b019a1e8c3ce88b10eaa1b8431382b104ee214c096821c8253149c6e7402b8992068c4cf400b809e23dc027897302520c2c027802b18fa26440058e19066e37143d6877d1229002e094830b0056283c027800b04c6386419b8895122a25cc18b827f092223244d382ff10d1049e23786748017283c027830b04c622542ec855f07a204a4185802b18fa24cc70c8337141e013c3348039006a002c166893913ce27dc13f81db08b6049a005c00b122a25cc7d088688253013c4dc41278b9618fc0ca8f2b1bd20dfc3798e8a8057013c4dc8883069a00ac34e84f1009e0c2c09388e5125a249c49a89390c820c3c2528d4f06da1ecc3db89210e8a1abc1e88cdf192e0dfc21d8844824f013c4b989831106013c19b8a5311ed00ae441834d066e013c185891511ee25cc4dc8983112a26bc332827f13e2186422c81ab062e00ac2d38545119221a449789a681ef05b413940898c4e1dc410e40518b76079410f404b84de082c106820f00a100e68258d1907220e1c0cd803901f234b201dc547032d00d601a803b10623bdc025400b87a2157c00587f6809f097c2ec869d0d2a283c19b804f11f622640ed80f71356006c0448c7d0252265451589b30602363438a85450dea24bc801886c8113013c07b89ab04be1a74507889903b626842ec8813130e02244a981271eee2652044c8fb130e190400d8625141e22640ed88250bb21a5419b83d10abe02245068aa30cba26cc2a28d8d05c228ac6b584d1060a373a005c00b03d20794068870a82530e446db41278b4222642e284e11b06011c3a78d6b123e3b5c4d940f78b3a141c12f869d141e013c44c81db0b8a23ec41289a10bb21a5419b86650cd2006c07b899506021c5438b87730ece0a9c6888f730782254c17389b3130e0be4825839110da0a1c096864e81ef013c50788991342176434a833704be0c2c63e898711f61904283827f0cca25dc30e84590bf21b64671873d0ef23f740988d46809f176434a8337141e097c208859f01ee013c30b81d70fc21f7c43d85c503b60c7474383eb1ae618b46bc87b311de049c09482830e4a31f47bb88ed07c623ac1ac847283af185c2cf8a0f06161764334827f0122281c1658d9b03a6075c095884d111a0f6c7bb85bb043d03de507825f11e20244447404f8b3e176434e8695066e283c12f830b0cd2013c1e8828104fe024444882cb0b6603da140c5d90abe0f442cf8695066e283c33487e310f623cc0ed801b063a3a1c2d980890f5a087c5068ca11fba0bf42f782770256145c477846908d631f447582cf11da0b44429404f850221ec2e2804e8503167c13f82810aea1714165428184fe167c0488891110a0b2c00d8e87088e075c3da828110990b2e50382cb1d0d013e2cf887b11e6277c00d8e87009e1ed442982818eaa3ad4497412d8b76087c0f4812c84c331f44774107820e) (q (ReplayFast.packedGroup 6 0x23200fc12f0012001c0168b81003e04bc06c80730012001c0168b81023a04d40ce876d175a28bc052813b0f2e1b4c65280bb17c900b60a28044803f04bc017401d820604bc06c8073001228bc052802d02761b0c3688797003a00bc03b401d81b201cc09a819d025e00747ad8a1d1ab202fc7218fbf0cb601e41d48be4801303640398007145e04bc7d780091e162e0400f86c300aa018e6ac8076803f0364039800702a21d1c00d812f1f5e00247858b81058e2ecc5178063014a04ec0458f350466290c092801f03822eea02ac12f058e2ecc052802d027601cc06c801d0da20eac3cb820900a902365218be280ab02b45f2400980e603640608a1d017e01547d78109000e28bc03180a5005a04ec097801d02a21d1c00d814514862e04041808d0012150c3618303037a14e45f2400781b201cc51780a5005a04ec097801d0ab6001c7d78109058a2e040888157017e03047df8a1d037208e407585a90d861adc0a884490882211c4ae8e6f0abd001e03980d90ab604ec09a819d025e39cc039811d014a02fc06081871f7e0a441548239175a06cc0fd800704ca02ec135409d8166053c0a68cad02223ebc5c082c7058a2ecc04e855a827704e40a840ad860611f465d4079837206cc7d786b51759007e06c8073025e3d6c03b813b025e007c5d98063014a01cc08180d900f21b4c36686c501163cd411984111cca2eb40d98ca509122f941d08829060501e60978797005f12045f1401f80c6029406c8073026a067409780c70206007401781af046e05047d7811d033216a436186c70d821b7c35b86fb0d7a1db45d6807903f605640b9801f1c7e0994350836b0c3e11141e280ac833304bc09d41418b0e04ee0a08be281a72ab45608ab115b604f4564404d82760132022c0d300aa32b2018c115202d007e0ac801f035e00c4053819b0a9e1be402286df0dca05cc2a58198833706dc05382370a9e09920c6c22f03d622dc13e8ee68317302c5928ba51852161c62340a1933a283c447801b0142243c1a5818a814313d44d0859f063a0fc418e85c6810f13a44bd405f841a078c2dd8a19045201f40be805e80730e441008f8b0071011e0a580b3014100ae4b980e1064e00ac070832904d22122015c0e112d61a6c015897912da13942e08329050a189c1038309061a0cdc0e9858f0b3207b434781cf0f86011c37a87551286073c2e0885d111225a42d1823f047a0ac440e85e9010e06342a2895708763edc71c8432805725bc4b6819b12d6144c42e897900561da43aa869712ea253414f82b11f1a0812015c69703aa20fc27387a310ba144c4ba894d0c22335c4b481f712ae348c137877b005609742ae8c2c83ef110c1e4845c83ab21742ce8663001a255c22185c307921a5c4ba82d903aa283c102419b92d625b4272819b0f860ada0cdc96d12d6066c42e82990a8e25c42a285c10b3a144c28386670eaa07dc4a185b7054e22240ea853b12ae3b6c665828f00350a9e0f68313068e175c6cb8115043d07de3aa872d0b3a141c0fb42998a8e25c44b584e50b821674283883f056e1f0c39686f50eaa0a644a181f7888e0f1c1538f0703ee0fb215bc4bd11d50a662db85450b82199c3998755053209742f0888903da175c6d88505043e0dfc4068956853316dc2e0866700ea255c1e885051db60a640e9818d11120d1411e419b89ca167415b87830efe1c8c63b868f0f4a0cdc0cd428f8cce0ca4142828e83370a7c0cd8968856f170474a85e51f36250c2db885d12ae09741e8829911110a7e42e82df1179014e70d84788057174c3348391006a2eac673802b00a5084e1098e788457084c115416d80f605b2130c1110045059e14f826102cd0a7e2ea838c850707a41ee821e8503054c6bd4271a05209b678a807484d3163c3498cce8463110c33784e3193900d61c8803481130454118404980920222096c0490259098602482ce84bf012415f425180920ada0e4c049039107e602481f8849301243ea418b8092062a068c04901a104860248120845f01241174211809216d2107c04914190836024826881570124055420b8092288a103c04910210806024844e83d7012423d41d780920f820e8c049103506ae0248804834701243f9419b80921fb20cbc04905e506560248784831f01243b840238092008a0c4c0490c5d05b6024876482cf012438e416380921c2a0afc0490dcd054e02486b2822b012435840918092054a00cc0490031017e024805e80a3283c014801b00a20d2c6e186950b1e0cd2028c029001625944838887012223a2014c049003619a434b80290aa6174c1a5834d03be00342dc832d0776059c0288e85022a1c72028c04907a2330c0288115871a0b3a07bce411e3a1592014c1150d2e03dc00d866902c6241c4878917001a00a42dc832d02da21fc1a6815f1af505b66d3890882c7058c01488e882c7045434b80f70036058c0b6832d0352088434b832d0312189c3348242831306540c4892f120636345ff8131168106262ae81eb1be105b6006820110b5058e00d8669069a176c0b1800d03bd058e2dc832d069e077c0afc1e31d5e09f41ee829e822b1a5c16080f780360d2c1948de681db096415c40bb8cae3a4203ac5c31ed901ae2718d3a807b06246364035806a202c08a8e0d077e195470640359c1a279424a84670bfa) (ReplayFast.packedGroup 6 0x1d1403a8033152a26d42eb81968103054400d84d707fe33ac02b8697097212bc0968a0f04de04d427489830396309a01dc0810d2e015c06d81510ba2098c15981df0b4200ec4ba88eb011a0b041788a0f0441023648488eb12ea0acc00d8627141e0884156834312de21740948dcf1e76023201dc1510ba20acc02b81df04c6036c00d803b0ba6283c06f84c9092e204c322817081bf08842e182b30b42245c47c866503b60d0c122886b135216e41968e8d1fae373a01dc1510ba20acc02b81df0786098c2e185a101b6006c16084f7007626a43fe875d0fe2125c0b8408192aa015c0a8801b12f226ec24b85a101be259c21e84ef131224ac25289ad010221bc497854506a9020625280808127132c0eb405782a20f6c63e814900ae024c0a68f8b086a17540fc8396829b3fec26b803e8293006c0a48157022e39cc12441498d063fea014c0290d35050e0a1801a8053104434b81511ade00a41314143865206aa0a0c907110e0ce4474413f8652038209dc33d1ece32243af4135897212bc63a41338522038208ec4ab013503e610c8db1033e1f5a06fc5c30b82259a067c015001e024205dc18501be28da01cc6270b1610d42af8ee10386054c0678a3909b201da018c62700fe1f2c2c5804b01a9009e7208f1d00822084013807f0095009e7208f1d008200e469281a7104204e431382430062356467f8ec7012622ac14280d706a2196401380bb026a05ba05dc179157900c64108627048600c47228093041e0ae2020c7cb1eb6391402040778e8e01dc27e8a1c809710c41c58627093203e412d804900460654099403188620e441c58f651c823c7400d8627104231f409d804b07a23a8c6ab84db0056090c1a880d7027a02ec32e82b9056a158430582870512398c24e803101f2008a05dcf1d0c4e2084739811d017602e46ec8f210542096c09f8135162a312c0c18c50827f2b7456b84fd15b104f65b38b6509fa2daa09dcf6509621a5c0054133886a163c6ad412d80a22582091c0511145046e6eb816881db189c15240538cb203b2015c11b02a2006c1938285061a07cc79e80410b32051c2c78435035600ac73e834b066e3ed4128826f038603f409180e901362a54252805282472ef460b81331585046e0a88de70035042e09581dc821315443088cf5070a1d8c3ce827702d61cdc7f982bc82071bfc20f40ff86321312079c12b06ad02662ee809880830304064804081e329344bd84e5131103be05c82aa81d70b1417d40e78c4e197206ec5dd0132097a06cc5bb0db5034e0a88327003502c657d8afd164a2c6c5858b13163e0b1c1b740ad974e30341638c48814b06e40d88bf8814302844ed84e113a9028627484e313d5002618890470011027e19e827f0c760b6a01ac391006a127a04ec915092626ea04dc1cb130502362e9816481130cf425940798bfa09e2039c603025901b6272815a80cf139417640638142070a02cc1e502e901560038a42808b3bb41de400180022822016c00f0519007e313866b04860922004c009063a0c6443a400990ae0c9449d40078012001c1268a99000e0024126801f14ea28d409f866b0cda06fa004c07f000e10a40168139003e3ccc7c48055013600245e98a751732319c02c804501fa31842ed822a80b3319c5cc813919fe011424f806d18c1002602a809b003e001c7998f89085200b400d8dc307fe0a4410d8067016233fc0ab8e73022e1e44507809f01fa00245f14055803e001c214801b1b863c4402a8e1901ad015600f8007085200b409c8f330b762f4c53a8b9918ce046c630804599fe03c4632400980122e9a017c18f00920abc0af402d800e10a400f8e2d005a09343358123146900b60038429003e38b40168045005e19a406b8a74808b001c0168f110852007c71680b10bb2035c5e98c4f02623c645b4402f9e663c441e88429003602c40ab8e73022e2822016c02f000e3ccc7c4842900360ffc00f8e2d016200b43348a3514ea29bc54c815705ee3fa43648928805b10a479985bb003600b405880891e32006c14480419ce60ae2017c00708523ccc2dd85db096100b66df82471f01007e0038147196e0932003c007022e052200ec2c505ad0026615813d1891001e00380b300fe002400e8151028e007c2ad401d965604bc556400982a201fc05980070012356403b86011656032c09c801b01de1d1c14886d50e1a007424f81c309fa055c7398f1d143a3ebc65f8fbf1c2e026c772401d80fe02cc00380091ab201dc3008b2b019604e407786d50e1a006c14887471ce63c740788faf143a32fc2138ee51f7d002603f8007016604bc6ac8077155a00240a88139028e006c3a38291090203742388b6d075a39cc07880d3143a109c7724009800e04bc57080b31ab201dc50080e701e61b3c3658151028e006c3a3849f0522103c5b681c309fa055c7398f1d143a034c07f80591dc9001e0598ab1166200240a681431702001c031400996622ac4088811f170201dc0a880078216036403980b3000e04d40ce812f0272006c792874705221b54240870d01ba055c08e8faf099232fc1728041177606d45d98bad042a3642003c0d900e604bc00380b30012156c00e8b81003f0b147398fae803b01fc0034009828e0272003c13b01b201cc0978a2f000e00240168b81003a3cd400f80771eb6)))) (q (q (ReplayFast.packedGroup 6 0xd605c805e805300a478e84bf02a21a6c01a803700d226dc507815103863904012883d007e01d40c9809a807f05440e180331c82009441e8c71023a309201bc0290d3600d40a881c300663904012883d00a2110c612803700663904012883d02a2176c1a688dd0aa63a3c2148157022e130a01ac15103860024050805109c6021a019c0251e3a0544229800d0d360304739803f0b6e390478e87cb01923d6c22980e10c4e00943338033006a391424e849f0cba01042b082bb08ca3d3c3418523017a010a019c0c11ce605440128f1d08a600340648f5b0876390441e80e1038601cc03e80450066140c3ac86af08f20cdc06b86f71546205c18884c511c1011603e8151004a3c74229800d00e6002404280450fa604ec430408580fa18ec0a880251e3a114c0068073038610ec28187570d5e31dc23c8d0b013901f60a880251e3a114c0068073038610ec48d8009132e0094281875901fe21ba039c15103860024078406f89c6048a01bc025001203a401b809b037624da034c025122a0c644344067804a00240318863121e26744c589a3063204ac04488f080bf00943338085195e16dc034405d8256042c5e7402b865200aa022c009121900ce00488ee805f370c00d4025808a00bc01285b90012199c0a88f1d1c82006c196805d00be00cc7638cd3022e07fc15c82b505120a1c2ff8217050234fc0c680fd0bea130c08a80da806716e40178f1d1c82054400d832d00ba017c0f183ff0cce1bac7018229035a33fc78982a30bea0ae401985fe80bf0bac50180231c05017601781510036034c7208f1d008a188c012866700ba0bac08983510e5d01760a8801b065a16e40178e6d1b7e034c09c8e41008a188c012866700ba035c1a881a101aa017c6ac8cff01660b4c53d405f82a2006c196805d05720a2402280d3005e0d4406b81ff0b7239b46df80250386390478e80090cce17fc2b0816701fa114c09e8bd50262314202ec11702ae02cc2dc815100360cb47368f13045a07a44fc86a30192034c0228025086a0d4476e804680b7390478e808102a1011634b802f805e016c070402f805e0cb4070402f805e0094004829d02a2006c01584af008a199402e897b12d6264c4c6863308b204244c8405d825601744b482e709c2360202ec009207640cc07884e100a2260a022c0091222242448b890b121a040c48a402f81c20ffc19686270cce373c0c08f17204e0dcc0f181e91c2e09e41054025804a0382013c6670c460872012c1510cce16e40138045043e07940f4815f069e009419686270d361a5414a802f051220540a280f710463914090892f06ba2a145138cff060e152406d813703e901160138025065a1a6c2ec83930d2639b43518f5d1e2205f40a581111e3a008a013c3ff0012009c0048667065a01741ff4025865a0ffc0048667064e0094022805d805e0f4c26c404587fe0024013c3d709b1009634b8009004a009c4b6898b0fba116c0724027865a35ec01381070351009e19683ff0c4e16e43338027125e015c022865d04b20ad40be80d100fa112c7ca8f8a808b0ffc333832d00ae3e046bd865902c601ec736805e804f3e0468c865502c6004c04b828303d2009c0c08f1706ed009e022805d0065009634b8025065a009a02fc6a3044e01cc13a405b87fe015e00484d8804b0ffc004802509b100ce69f856102fa3d72012c025065a189c02b80330bea016c033865d096a12dc02f40679f3e3bb40ab405b804a00cc19682eb1e3a017a019c667065a01b402b8697027216e406b83510066016c03385df043e01cc0f4802f00de09d404a8c4b16ca04c45e84095865a0ffc1208367044d01be31386670cba00047cf87db0ac5016e34b8009096a016a036c287055d019e02b8697065a16e433380670cae0ba40d0853f0a820e3c1c48ee3005e083c03d8ed10d45019e31380090cba155c02dc453012a318a019c643065a189c23e85b90cce096478d82670232016c70b865d18762e5c6df8dad01ea3002012c6970066110c012890680af0ffc1968667204e07fc78b8f2704cd00ce34b8009006624f449289271262114431d88e480671a5c4dd80091322019c47b402592ce2284004806d12b50026019806f0012054400d862701be015c4a285b709ae411c1ff81c50622009442f4057819a01bc02b800901be256422180330d0e13bc2e085a1078625a447684bd0f861cb43fe88d312fd037e0a88497003501be00481331306125c4644009806604b4094813f026a037c03786230012173443489151dea23da09fc135025a01bc06680331a021f0c39688691936253a09ac12d00de0334019815100360ffc26b89730d4a253a096c06f00ae2582037c1290c4604d4823812d0066033402b813f120e01bc484412d825a04d602b80db0066033427586391c66342a096c0e1026a04b426b805707fe216a09ac12d0252188c8238311006603342758057027623a2096c4d7025a033401980e107fe01bc42e412d819a04a43119047062200cc275813b00de23aa094cfcd006503360a8801b092e070a019c1510066018c06640df82860542066c0331345023601d8c228103045c78d872e80eb00ec3418f4318f500ee0668c268067054401d8ceb0102262402b84ef00360f5426b85b712f212941ff886f00ae259c4dd84430b4613fc3ae875b0eaa) (q (ReplayFast.packedGroup 6 0x7c1a6826f001a012c01080390066018c017cc15127e317a016c029089a071c62c401f801a00e4005801e801b348c016802f001a00c4447800d111a000c2cf800d110e138c31588888063003401a402f9ade0542006c00d046639b2006c00d005e0542006c00d005b17440a8400d80060034119803f0b3e20d412e886102a235bc42d844309c6013c68f400d801a054400185c51ade17441a58063003600b41a585d1031200cc18880a3007619da016cdc30b3e00b4192886110b609c442e402d8b8a19dc221895b12b234dc4ab400d82a2018c1a585d11ade000c00d827b1b86115c018800d006e138c69d85a304d9000e4b9815100060bd4016805b1376076404f88f680b700b40018a0f112a0bd430c81d9024e23da001c05b0622245400181ab1321000e01680031376147c4ce4003805a267448a8151000617444b0899109c618ac2d6802f10d1016e002815100b6174448a405b9322054422d802d133a186433a87ad1a4201ac002800312c1015e08a8ec10bd900760828057003a03ac148829703723c245a54057818a032c0638e7b1661014e6278b6902622f4a027cd0f0d561d0c03540198b7636fc0b68018809b00ac268402f869600ba013c00b0cb90056008801503c1002e0a8800b004e16640f481e50121009e00585990cb239cc06080b9000a174403180390042033c73d82028017002c26886531fda19ac17582e90016074473f82930226196432b83db07aa00145078787009a05dc78e8026809b07340e1808d0136036c5d08c6f090231ca005cfe31fda0ba4049804d00161352026c0bf000a283c139400b9fda0bac0058093019e39ec23181ab0cb23c7417482eb004600ac0e18a190042080a005c2a919a6412401580650072174400240038006002a025c003009d011600181c88087000c55240418006289201fc0031ad500f6001869c8073000c1994037800621b201ac003113100ce00184da8063000c4b2402d800626e2015c00309bd00a600184dc804f074426782e309a2182c6ff85990235009659581311701008600189e0801b000c4ca400980060642002c6990007038401580e10cce054478e8033000600140a380210d2600d401480090b6e003473c8407081601c41e98049031e0b240bd815e801b008434b800502a240dc001814501c2189c33386831e5a090c72282b8801300a400280210d2e054481b8025001a0a740a38145006604e4720883d0012015c01380b7049500a60108697000a054481b8a0f1c820384333842d024a3994143811700f203b4161402780421a5c02b800502a240dc012800d028e051401981391c8220f412580f30105008634d8151000a051c0a280030066390478e80e10c4e0094004866704860084013811f19fe043c32c865500a60ad405d860b05120a1c2d88deb1b0a128406e84d906ba0e540618210804f00840a8800501c2189c0018667028a090c0a380331e3a0094004802906ca3d9404c8ea31e7a009a014c00302a200140a2849d08ca038431386670486127c722802d0042051c0198e41004a20f400481550bae006401a80c3004f136403b806680430d44002c0050006038401080b302ae39cc6ac81171c8a0ae43418006804305440a58005800a390478e81110046000c0a880330cce01fc070804b004a20f4004869b053a283c2a981a70042050402d802701d208d4271887f046201a402e40278b2e0e7c20b8a7c8043054400180050d36283c7208553034e0a7478e8111004600cc333807f01c2012c0408e41004a20f40a880090ca23f14539806f01d100167208f1d0222008c0ab800302a203ec0198025107a0384313805b000a00840138465005200440ae88370576195c3418f21080e390478e81110046000c0a880330cce01fc070804b03e100a60af859503410086002811102ae000c0a880fb1c82009441e80e1050e06840d28cd5011e03e43eb89e5187d001602d86971c823c74088802300060544019866700fe03840258025107a002412780d70219000e7208f1d000a000c08880231dba00da001c0050006390478e8151004a052c3978429022e00da002c003006200a434b80331c82009441e815104aa035a001c0290d2e00cc7208025107a3c740a880e1028e000c21883510bba349447180350b3205541298039197639cc6ac80e68007038431386670486390478e8151006e008c08080b91ce6009479e8011006a00a434b800901fa051c0a28033027220f466a8003184a2c8c053800480073904012883d02a204e40a2814700521a5c00480fd006e33fc05c8e731e7a004401a8cd5031600940a880371e7a004401a8e41005200240098cd50cce3c7471185b70172370411d8023020239cc67f869701fa051c0a281c3006620f4001803b007a2f8c5938ba7015a02bc12b4003874e00a434b80e1001200940a880371e7a004c1a88233002200d47208cd50cce3c7471185b70172370411d8023020239cc0308cff028a03f40018147027220f420080210d0602ac28980b10152022c36186b7014a30145e28b91009a30f201bc0290d2e002407e8151038600cc78e84c3097607bc5f08b79025e2ba2018c0290d2e05447208f1d001200c407e803700b6052c1308650806f009421480b31e321942018c0290d2e054472080251e3a0384018807302961cbc21481170ca1) (ReplayFast.packedGroup 4 0x8c08b803a8017176c737802300f604443498046800f054478e804b08a63904031800101460034005858d0bb6174c0268e6d034e02340e38007164231cc6038237113a21fc34980511d4208c404081e712d5002e0a886690036189c12180010cd200340a880390026089407740018002045c002866904cd00060a8800b0036005c00d801500023c74720801902ae334c01180b3006227e4048401980360bac01b4017803e379c010400182a2006c01980130172005c00f8e73002a0ae415a822302fa060430280b91ce6051400f8f1d19fe39142ff80050d261584025834d0002015c1554017802602e400d81390016190c6f38053004239cc0ab81ff056a07f4088817f003a0092009cf1d0e8e0014028804b08a60152005c02d006600b40058005002e004c0708093019e0544507804d1cda006200bc02d01c2024c0058091002b005c00a402d801600140708669005a01b40e8402d800a0544507804b00c604e40708f1d1c8239b4229802d0b7636fc0d0802f1cf22862017ce411e3a02e47888cff004639cc08880e30169002e01f80e1005e002c15a82b902c200d2017c00502a2018c0258a0f04de00ba01fc033007e182c021403f81c2002c15c403ba092010201bc1510492006a01ac60b0512068a018c9f91e99007e0028151007a))) (q (ReplayFast.packedGroup 2 0xa41ad8a0f1cd90026005800908d200ca005cf1d007219a400d8627031e012401585bb0016102401982c90516009c048855503020162005c0930065001e0a88f1d0096114c720800d000200e4334801b000e16ec109800b043e0f4c1eb818f002600544eb8cd31406045c15d401583020362009ce411e3a) (q (ReplayFast.packedGroup 1 0x12c2298e41001a000401c80a300360024008800f0016182c01585bb022a3bfc204814701660b240408e731c25002e00680390cd2189c10e829b008a) (ReplayFast.packedGroup 0 0x3007a0014000800d000e002400980450065002600381511e3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21820 : (runProg 6 (evenMask 217) (s21820,get4 s21820 0) p21820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6551 := (m.poolC false [29, 43] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h77 h78 h80 h91 h96 h106 h111 h112 h120 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21820 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4436 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1097,(R Z6016 u46 46),Z1097,Z1097⟩,⟨Z1968,Z7599,Z1968,Z1968⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z276 u78 78),(R Z5228 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1250 57),Z6622,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2196,(R u128 Z3199 128)⟩,⟨⟨Z546,(R Z5478 u91 91),Z546,Z546⟩,⟨Z1473,(R Z6920 u77 77),Z1473,Z1473⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3566⟩,⟨⟨Z908,(R (R Z5620 u32 32) u96 96),Z908,Z908⟩,⟨Z1777,(R (R Z7184 u46 46) u77 77),Z1777,Z1777⟩,(R u117 Z2738 117),Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4461 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1119,Z6214,Z1119,Z1119⟩,⟨Z2004,(R Z7657 u111 111),Z2004,Z2004⟩,(R u57 Z2956 57)⟩,⟨⟨Z330,(R Z5261 u112 112),Z330,Z330⟩,⟨Z1316,Z6722,Z1316,Z1316⟩,(R (R Z2241 u111 111) u123 123),Z3319⟩,⟨⟨(R u68 Z592 68),(R Z5528 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1518,(R Z7023 u46 46),Z1518,Z1518⟩,Z2599,Z3647⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5636 u32 32) u96 96) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1827 4),(R Z7279 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2756 53),Z3861⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4982 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1154,(R Z6386 u46 46),Z1154,Z1154⟩,⟨Z2036,(R Z7719 u46 46),Z2036,Z2036⟩,(R u57 Z3015 57)⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R (R Z5344 u32 32) u96 96),(R u80 (R u68 Z378 68) 80),(R u80 (R u68 Z378 68) 80)⟩,⟨Z1342,(R Z6825 u46 46),Z1342,Z1342⟩,(R (R Z2294 u106 106) u112 112),Z3384⟩,⟨⟨Z723,(R (R Z5587 u32 32) u96 96),Z723,Z723⟩,⟨Z1571,Z7105,Z1571,Z1571⟩,(R Z2663 u123 123),Z3716⟩,⟨⟨(R u68 Z1002 68),(R (R Z5652 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R Z7344 u77 77),Z1871,Z1871⟩,(R u53 Z2808 53),Z3883⟩⟩,⟨⟨⟨Z175,(R (R Z5119 u32 32) u96 96),Z175,Z175⟩,⟨Z1192,(R Z6521 u111 111),Z1192,Z1192⟩,⟨(R u57 Z2095 57),(R Z7783 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1415 u32 32),(R Z6865 u46 46),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2402,Z3495⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z7134 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2715 u120 120),Z3763⟩,⟨⟨(R u53 Z1043 53),(R Z5737 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1917 117),(R (R Z7389 u77 77) u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2878,(R (R (R Z4319 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1102,Z6070,Z1102,Z1102⟩,⟨Z1973,(R Z7620 u111 111),Z1973,Z1973⟩,(R u121 Z2943 121)⟩,⟨⟨Z301,(R (R (R Z5237 u32 32) u96 96) u106 106),Z301,Z301⟩,⟨(R u121 Z1271 121),Z6666,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2204,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1496 u77 77),(R Z6967 u46 46),(R Z1496 u77 77),(R Z1496 u77 77)⟩,(R u57 (R u53 Z2518 53) 57),Z3581⟩,⟨⟨Z915,(R (R Z5624 u32 32) u96 96),Z915,Z915⟩,⟨Z1799,(R Z7234 u46 46),Z1799,Z1799⟩,(R u117 Z2742 117),Z3831⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4466 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1124,(R Z6249 u77 77),Z1124,Z1124⟩,⟨Z2013,(R Z7679 u111 111),Z2013,Z2013⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z341 4),(R Z5285 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1325,Z6746,Z1325,Z1325⟩,Z2247,Z3327⟩,⟨⟨(R u14 Z607 14),Z5551,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1533,Z7044,Z1533,Z1533⟩,Z2610,Z3672⟩,⟨⟨(R Z969 u91 91),(R (R Z5640 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1837 4),(R Z7290 u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2760 53),Z3866⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1167,Z6414,Z1167,Z1167⟩,⟨Z2047,(R (R Z7727 u46 46) u111 111),Z2047,Z2047⟩,(R Z3074 u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,(R Z6835 u46 46),Z1352,Z1352⟩,(R Z2320 u46 46),Z3390⟩,⟨⟨Z748,(R (R (R Z5591 u32 32) u96 96) u112 112),Z748,Z748⟩,⟨Z1594,Z7112,Z1594,Z1594⟩,Z2668,Z3733⟩,⟨⟨(R u68 Z1010 68),(R Z5676 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),(R Z7356 u77 77),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2818 53),(R (R Z3922 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1209,Z6549,Z1209,Z1209⟩,⟨(R u121 Z2126 121),(R Z7804 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z503,(R (R (R Z5432 u32 32) u91 91) u96 96),Z503,Z503⟩,⟨Z1435,(R Z6875 u111 111),Z1435,Z1435⟩,Z2406,Z3527⟩,⟨⟨Z859,(R (R (R Z5608 u32 32) u96 96) u106 106),Z859,Z859⟩,⟨Z1712,(R Z7141 u46 46),Z1712,Z1712⟩,(R u53 Z2721 53),Z3780⟩,⟨⟨(R u117 Z1059 117),(R Z5789 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1946 u46 46),Z7502,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R Z2883 u64 64),(R (R Z4371 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4447 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z6138,Z1108,Z1108⟩,⟨Z1977,Z7643,Z1977,Z1977⟩,(R u57 Z2948 57)⟩,⟨⟨Z315,(R (R Z5241 u32 32) u96 96),Z315,Z315⟩,⟨Z1288,(R Z6678 u111 111),Z1288,Z1288⟩,Z2213,Z3237⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R (R Z5515 u32 32) u96 96),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨Z1500,(R Z6988 u46 46),Z1500,Z1500⟩,(R u121 (R u117 Z2551 117) 121),Z3591⟩,⟨⟨Z930,(R (R (R Z5628 u32 32) u96 96) u120 120),Z930,Z930⟩,⟨Z1808,(R Z7245 u111 111),Z1808,Z1808⟩,(R u117 Z2747 117),Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4539 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1128,(R Z6273 u77 77),Z1128,Z1128⟩,⟨(R Z2025 u111 111),Z7691,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1330,(R (R Z6775 u46 46) u77 77),Z1330,Z1330⟩,Z2264,Z3341⟩,⟨⟨(R u14 Z658 14),(R Z5562 u120 120),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z7064 u46 46) u77 77),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2634,Z3683⟩,⟨⟨(R u4 Z978 4),(R (R Z5644 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R Z7323 u77 77),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2784 117),Z3875⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5084 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1177,Z6462,Z1177,Z1177⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7738 u111 111),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u65 Z422 65),(R Z5356 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1364,Z6843,Z1364,Z1364⟩,(R (R Z2345 u77 77) u111 111),Z3425⟩,⟨⟨(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112),(R (R Z5595 u32 32) u96 96),(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112)⟩,⟨(R (R Z1601 u91 91) u96 96),Z7119,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z2677,Z3739⟩,⟨⟨(R u68 Z1016 68),Z5717,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),(R Z7364 u77 77),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2822 53),Z4143⟩⟩,⟨⟨⟨(R Z225 u77 77),(R Z5131 u112 112),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6562,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2151,(R Z7834 u111 111),Z2151,Z2151⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z515,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z515,Z515⟩,⟨(R (R Z1443 u91 91) u96 96),Z6888,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,Z2410,Z3536⟩,⟨⟨Z885,(R (R (R Z5612 u32 32) u96 96) u106 106),Z885,Z885⟩,⟨Z1741,(R Z7154 u46 46),Z1741,Z1741⟩,(R u53 Z2726 53),Z3787⟩,⟨⟨(R u117 Z1067 117),(R Z5807 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u46 46),(R Z7528 u111 111),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z2921 57),(R (R Z4422 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,Z6162,Z1115,Z1115⟩,⟨Z1995,Z7652,Z1995,Z1995⟩,(R u57 Z2952 57)⟩,⟨⟨Z323,(R (R Z5245 u32 32) u96 96),Z323,Z323⟩,⟨Z1302,(R (R Z6692 u46 46) u111 111),Z1302,Z1302⟩,Z2230,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u68 Z586 68),(R (R Z5519 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u14 Z1508 14),(R Z7005 u46 46),(R u14 Z1508 14),(R u14 Z1508 14)⟩,Z2582,Z3596⟩,⟨⟨Z940,(R (R (R Z5632 u32 32) u96 96) u112 112),Z940,Z940⟩,⟨Z1816,(R Z7261 u46 46),Z1816,Z1816⟩,(R u117 Z2751 117),Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4924 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,Z6358,Z1137,Z1137⟩,⟨(R Z2029 u111 111),Z7695,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R (R Z5340 u32 32) u96 96),(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨Z1337,Z6809,Z1337,Z1337⟩,(R (R Z2289 u106 106) u112 112),Z3355⟩,⟨⟨Z705,(R Z5573 u120 120),Z705,Z705⟩,⟨Z1564,Z7085,Z1564,Z1564⟩,Z2649,Z3710⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R Z7337 u77 77),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2788 117),Z3879⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5115 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1181,Z6502,Z1181,Z1181⟩,⟨(R u57 Z2086 57),(R Z7755 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 Z3097 128)⟩,⟨⟨Z440,(R (R Z5399 u112 112) u120 120),Z440,Z440⟩,⟨Z1397,Z6851,Z1397,Z1397⟩,(R (R (R Z2396 u78 78) u106 106) u112 112),Z3486⟩,⟨⟨(R u1 Z814 1),(R (R Z5599 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z7129,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2706,Z3759⟩,⟨⟨(R u53 Z1036 53),(R Z5725 u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1909 117),(R (R Z7379 u46 46) u77 77),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2846 117),Z4187⟩⟩,⟨⟨⟨Z251,(R Z5198 u106 106),Z251,Z251⟩,⟨(R u57 Z1239 57),Z6606,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2161 u46 46),(R Z3183 u46 46)⟩,⟨⟨Z526,(R (R (R Z5440 u32 32) u91 91) u96 96),Z526,Z526⟩,⟨Z1469,(R Z6897 u46 46),Z1469,Z1469⟩,Z2415,Z3547⟩,⟨⟨Z897,(R (R (R Z5616 u32 32) u96 96) u106 106),Z897,Z897⟩,⟨Z1761,(R Z7164 u111 111),Z1761,Z1761⟩,(R u53 Z2732 53),Z3806⟩,⟨⟨Z1087,Z5903,Z1087,Z1087⟩,⟨Z1961,(R Z7575 u111 111),Z1961,Z1961⟩,(R u57 Z2929 57),(R (R (R Z4429 u32 32) u96 96) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4437 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1098,Z6022,Z1098,Z1098⟩,⟨Z1970,(R Z7601 u46 46),Z1970,Z1970⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z279 u78 78),Z5234,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1253 57),Z6634,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2197,(R u128 Z3200 128)⟩,⟨⟨(R u4 Z548 4),(R (R Z5493 u91 91) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1474,(R Z6921 u77 77),Z1474,Z1474⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3570⟩,⟨⟨Z911,(R (R (R Z5621 u32 32) u96 96) u120 120),Z911,Z911⟩,⟨Z1782,(R Z7212 u111 111),Z1782,Z1782⟩,(R u117 Z2739 117),Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4463 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1121,(R Z6222 u111 111),Z1121,Z1121⟩,⟨Z2007,(R Z7674 u46 46),Z2007,Z2007⟩,(R u121 Z2973 121)⟩,⟨⟨Z334,(R Z5264 u120 120),Z334,Z334⟩,⟨Z1319,(R Z6727 u46 46),Z1319,Z1319⟩,Z2242,Z3321⟩,⟨⟨(R u14 Z602 14),(R Z5535 u112 112),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u14 Z1519 14),(R Z7024 u111 111),(R u14 Z1519 14),(R u14 Z1519 14)⟩,Z2602,Z3651⟩,⟨⟨Z966,(R (R (R Z5637 u32 32) u96 96) u112 112),Z966,Z966⟩,⟨(R u4 Z1831 4),(R Z7280 u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2757 53),Z3862⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4983 u32 32) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1155,Z6402,Z1155,Z1155⟩,⟨Z2038,(R Z7720 u111 111),Z2038,Z2038⟩,Z3052⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1346,(R Z6826 u111 111),Z1346,Z1346⟩,(R Z2316 u46 46),Z3385⟩,⟨⟨(R u80 Z736 80),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1572,Z7107,Z1572,Z1572⟩,(R Z2665 u123 123),Z3718⟩,⟨⟨(R u68 Z1004 68),Z5654,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),(R (R Z7349 u46 46) u77 77),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2809 53),Z3884⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1203 u32 32),Z6534,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2121 121),(R Z7784 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5424 u91 91) u112 112),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1417 u32 32),(R Z6870 u46 46),(R Z1417 u32 32),(R Z1417 u32 32)⟩,Z2403,Z3498⟩,⟨⟨(R u65 Z849 65),(R (R Z5605 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z7135,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2716,Z3775⟩,⟨⟨(R u117 Z1053 117),(R Z5739 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,(R (R (R Z7392 u46 46) u77 77) u111 111),Z1924,Z1924⟩,(R Z2880 u64 64),(R (R (R Z4320 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,Z6114,Z1103,Z1103⟩,⟨Z1974,(R Z7624 u111 111),Z1974,Z1974⟩,(R u121 Z2944 121)⟩,⟨⟨Z302,(R (R Z5238 u32 32) u96 96),Z302,Z302⟩,⟨(R u121 Z1279 121),(R Z6673 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2207,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z561 4),(R (R Z5512 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1497 u77 77),(R Z6968 u111 111),(R Z1497 u77 77),(R Z1497 u77 77)⟩,(R u121 (R u117 Z2538 117) 121),Z3585⟩,⟨⟨Z916,(R (R (R Z5625 u32 32) u96 96) u112 112),Z916,Z916⟩,⟨Z1802,(R Z7235 u111 111),Z1802,Z1802⟩,(R u117 Z2743 117),Z3832⟩⟩,⟨⟨⟨Z88,(R (R Z4467 u32 32) u96 96),Z88,Z88⟩,⟨Z1125,(R Z6253 u77 77),Z1125,Z1125⟩,⟨Z2016,(R (R Z7682 u46 46) u111 111),Z2016,Z2016⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z346 4),Z5291,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1326,Z6755,Z1326,Z1326⟩,Z2248,Z3331⟩,⟨⟨(R u14 Z609 14),(R Z5552 u112 112),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1535,(R Z7049 u46 46),Z1535,Z1535⟩,Z2611,Z3674⟩,⟨⟨Z970,(R (R Z5641 u32 32) u96 96),Z970,Z970⟩,⟨(R u4 Z1838 4),(R Z7310 u77 77),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2761 53),Z3868⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5055,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1172,Z6418,Z1172,Z1172⟩,⟨Z2060,Z7735,Z2060,Z2060⟩,(R Z3075 u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z5349 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1353,(R Z6836 u111 111),Z1353,Z1353⟩,Z2326,Z3413⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R (R Z5592 u32 32) u96 96),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1595,(R Z7114 u46 46),Z1595,Z1595⟩,Z2669,Z3735⟩,⟨⟨(R u68 Z1012 68),(R Z5683 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),(R Z7357 u77 77),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2819 53),(R Z3959 u120 120)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5124 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1211,Z6551,Z1211,Z1211⟩,⟨(R u121 Z2128 121),(R Z7819 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z509,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z509,Z509⟩,⟨Z1436,(R (R Z6878 u46 46) u111 111),Z1436,Z1436⟩,Z2407,Z3530⟩,⟨⟨Z864,(R (R (R Z5609 u32 32) u96 96) u106 106),Z864,Z864⟩,⟨Z1724,(R Z7142 u111 111),Z1724,Z1724⟩,(R u53 Z2722 53),Z3782⟩,⟨⟨(R u117 Z1062 117),(R Z5792 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1947,(R Z7509 u111 111),Z1947,Z1947⟩,(R u57 Z2914 57),(R (R Z4372 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4449 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,Z6145,Z1110,Z1110⟩,⟨Z1982,Z7647,Z1982,Z1982⟩,(R u57 Z2949 57)⟩,⟨⟨Z316,(R (R Z5242 u32 32) u96 96),Z316,Z316⟩,⟨Z1291,(R Z6679 u111 111),Z1291,Z1291⟩,Z2217,(R u128 Z3246 128)⟩,⟨⟨(R u68 Z580 68),(R (R Z5516 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1505,(R Z6989 u111 111),Z1505,Z1505⟩,Z2560,Z3593⟩,⟨⟨Z932,(R (R Z5629 u32 32) u96 96),Z932,Z932⟩,⟨Z1813,Z7248,Z1813,Z1813⟩,(R u117 Z2748 117),Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4679 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R (R Z6278 u46 46) u77 77),Z1129,Z1129⟩,⟨Z2026,Z7692,Z2026,Z2026⟩,(R u57 Z3002 57)⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R (R Z5327 u32 32) u96 96),(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1331,(R Z6777 u77 77),Z1331,Z1331⟩,Z2267,Z3351⟩,⟨⟨(R u14 Z660 14),Z5564,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z7065 u77 77) u111 111),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2635,Z3684⟩,⟨⟨(R u4 Z982 4),(R (R Z5645 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R (R Z7328 u46 46) u77 77),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2785 117),Z3876⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1178,Z6473,Z1178,Z1178⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7744 u46 46),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u65 Z427 65),(R Z5366 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1367,(R Z6844 u46 46),Z1367,Z1367⟩,(R Z2346 u77 77),Z3427⟩,⟨⟨(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112),(R (R Z5596 u32 32) u96 96),(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7124 u46 46),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,Z2678,Z3741⟩,⟨⟨Z1023,(R Z5718 u112 112),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R (R Z7366 u46 46) u77 77),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2843 117),Z4167⟩⟩,⟨⟨⟨Z228,(R Z5144 u120 120),Z228,Z228⟩,⟨(R (R Z1233 u96 96) u120 120),Z6570,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2157 u46 46),(R (R Z7837 u46 46) u111 111),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3180 u64 64)⟩,⟨⟨Z517,(R (R (R Z5437 u32 32) u91 91) u96 96),Z517,Z517⟩,⟨(R (R Z1445 u91 91) u96 96),Z6889,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,Z2412,Z3539⟩,⟨⟨Z887,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),Z887,Z887⟩,⟨Z1744,(R Z7159 u46 46),Z1744,Z1744⟩,(R u53 Z2728 53),Z3789⟩,⟨⟨(R u117 Z1069 117),(R Z5822 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1951,(R Z7553 u46 46),Z1951,Z1951⟩,(R u57 Z2922 57),(R (R Z4423 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1116,Z6194,Z1116,Z1116⟩,⟨Z1998,Z7653,Z1998,Z1998⟩,(R u57 Z2953 57)⟩,⟨⟨Z327,(R (R Z5246 u32 32) u96 96),Z327,Z327⟩,⟨Z1305,(R Z6694 u46 46),Z1305,Z1305⟩,(R (R Z2236 u111 111) u123 123),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u68 Z587 68),(R (R Z5520 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1509,(R Z7013 u111 111),Z1509,Z1509⟩,Z2583,Z3613⟩,⟨⟨Z947,(R (R (R Z5633 u32 32) u96 96) u112 112),Z947,Z947⟩,⟨Z1817,(R Z7262 u111 111),Z1817,Z1817⟩,(R u117 Z2752 117),Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4966 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,Z6362,Z1146,Z1146⟩,⟨Z2030,Z7699,Z2030,Z2030⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z372 68),(R (R Z5341 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,Z6819,Z1338,Z1338⟩,(R (R Z2290 u106 106) u112 112),Z3357⟩,⟨⟨Z716,(R Z5582 u120 120),Z716,Z716⟩,⟨Z1565,Z7086,Z1565,Z1565⟩,Z2658,Z3712⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R (R Z7339 u46 46) u77 77),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2789 117),Z3880⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5116 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,Z6513,Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z7759 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3098⟩,⟨⟨(R u14 Z459 14),Z5407,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1398,(R Z6852 u46 46),Z1398,Z1398⟩,(R (R (R Z2397 u78 78) u106 106) u112 112),Z3488⟩,⟨⟨Z833,(R (R Z5600 u32 32) u96 96),Z833,Z833⟩,⟨(R u1 Z1674 1),Z7131,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2707,Z3760⟩,⟨⟨(R u53 Z1038 53),(R Z5728 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1911 117),(R (R Z7384 u46 46) u77 77),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2847 117),(R (R Z4261 u32 32) u96 96)⟩⟩,⟨⟨⟨Z264,(R (R (R Z5209 u32 32) u91 91) u96 96),Z264,Z264⟩,⟨(R u57 Z1242 57),Z6610,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2162 u46 46),(R u128 Z3196 128)⟩,⟨⟨Z532,(R (R (R Z5441 u32 32) u91 91) u96 96),Z532,Z532⟩,⟨Z1470,(R Z6898 u111 111),Z1470,Z1470⟩,Z2418,Z3550⟩,⟨⟨Z899,(R (R Z5617 u32 32) u96 96),Z899,Z899⟩,⟨(R Z1762 u106 106),(R (R Z7167 u46 46) u111 111),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2735 53),Z3808⟩,⟨⟨Z1088,Z5998,Z1088,Z1088⟩,⟨Z1962,Z7588,Z1962,Z1962⟩,(R u121 Z2932 121),(R (R (R Z4431 u32 32) u96 96) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4439 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1100,Z6050,Z1100,Z1100⟩,⟨Z1971,(R Z7615 u111 111),Z1971,Z1971⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z280 u78 78),(R (R Z5235 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1268 121),(R Z6642 u111 111),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2198,Z3209⟩,⟨⟨(R u4 Z554 4),(R (R Z5509 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1478,(R Z6923 u77 77),Z1478,Z1478⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3572⟩,⟨⟨Z913,(R (R Z5622 u32 32) u96 96),Z913,Z913⟩,⟨Z1787,(R Z7224 u111 111),Z1787,Z1787⟩,(R u117 Z2740 117),Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4464 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1122,(R Z6224 u111 111),Z1122,Z1122⟩,⟨Z2009,(R Z7675 u111 111),Z2009,Z2009⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z335 4),Z5267,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1320,Z6738,Z1320,Z1320⟩,Z2243,Z3323⟩,⟨⟨(R u14 Z603 14),(R Z5538 u120 120),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u14 Z1520 14),(R Z7028 u111 111),(R u14 Z1520 14),(R u14 Z1520 14)⟩,Z2607,Z3665⟩,⟨⟨(R Z967 u91 91),(R (R Z5638 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1834 4),(R Z7284 u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2758 53),Z3863⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1160,Z6406,Z1160,Z1160⟩,⟨Z2042,(R Z7723 u46 46),Z2042,Z2042⟩,Z3072⟩,⟨⟨Z387,(R (R Z5346 u32 32) u96 96),Z387,Z387⟩,⟨Z1347,Z6829,Z1347,Z1347⟩,(R Z2318 u46 46),Z3386⟩,⟨⟨(R u80 Z737 80),(R (R Z5589 u32 32) u96 96),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨Z1573,Z7108,Z1573,Z1573⟩,Z2666,Z3719⟩,⟨⟨(R u68 Z1006 68),Z5655,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1877 53),(R (R Z7350 u77 77) u111 111),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u53 Z2810 53),Z3885⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5121 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1205,Z6542,Z1205,Z1205⟩,⟨(R u121 Z2123 121),(R Z7787 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5427 u91 91) u120 120),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1418,(R Z6871 u111 111),Z1418,Z1418⟩,Z2404,Z3501⟩,⟨⟨(R u65 Z851 65),(R (R Z5606 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z7139,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2717 u120 120),Z3776⟩,⟨⟨(R u117 Z1056 117),(R (R Z5773 u106 106) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,(R (R Z7393 u46 46) u77 77),Z1937,Z1937⟩,(R Z2881 u64 64),(R (R Z4355 u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4445 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1104,Z6126,Z1104,Z1104⟩,⟨Z1975,(R (R Z7627 u46 46) u111 111),Z1975,Z1975⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z303,(R (R Z5239 u32 32) u96 96),Z303,Z303⟩,⟨(R u121 Z1280 121),(R Z6674 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2210,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z566 4),(R (R Z5513 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1498 u77 77),(R Z6978 u46 46),(R Z1498 u77 77),(R Z1498 u77 77)⟩,(R u121 (R u117 Z2544 117) 121),Z3586⟩,⟨⟨Z917,(R (R Z5626 u32 32) u96 96),Z917,Z917⟩,⟨Z1803,Z7238,Z1803,Z1803⟩,(R u117 Z2744 117),Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4468 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1126,(R Z6254 u77 77),Z1126,Z1126⟩,⟨Z2022,(R Z7685 u111 111),Z2022,Z2022⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z347 4),(R (R Z5294 u112 112) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,(R Z6760 u46 46),Z1328,Z1328⟩,Z2249,Z3333⟩,⟨⟨Z615,(R Z5555 u120 120),Z615,Z615⟩,⟨Z1544,(R Z7057 u77 77),Z1544,Z1544⟩,Z2613,Z3675⟩,⟨⟨(R u4 Z973 4),(R (R Z5642 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R (R Z7316 u46 46) u77 77),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2762 53),Z3873⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5060 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1174,Z6454,Z1174,Z1174⟩,⟨(R (R Z2077 u112 112) u120 120),Z7736,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z5350 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z6839,Z1358,Z1358⟩,(R Z2342 u111 111),Z3422⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R Z5593 u32 32) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨Z1599,(R Z7115 u111 111),Z1599,Z1599⟩,Z2671,Z3737⟩,⟨⟨(R u68 Z1013 68),Z5695,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),(R (R Z7358 u46 46) u77 77),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2820 53),(R Z4107 u120 120)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5125 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1229 u96 96),(R Z6554 u46 46),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2131 u106 106),(R (R Z7827 u46 46) u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z512,(R (R (R Z5434 u32 32) u91 91) u96 96),Z512,Z512⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6879 u46 46),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2408,Z3531⟩,⟨⟨Z873,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z873,Z873⟩,⟨Z1729,(R Z7148 u46 46),Z1729,Z1729⟩,(R u53 Z2724 53),Z3784⟩,⟨⟨(R u117 Z1064 117),Z5795,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u46 46),Z7513,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2917 57),(R Z4407 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4451 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,(R Z6154 u46 46),Z1113,Z1113⟩,⟨Z1984,(R Z7648 u46 46),Z1984,Z1984⟩,(R u57 Z2950 57)⟩,⟨⟨Z317,(R (R (R Z5243 u32 32) u96 96) u120 120),Z317,Z317⟩,⟨Z1299,Z6682,Z1299,Z1299⟩,Z2219,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1506 14),Z6992,(R u14 Z1506 14),(R u14 Z1506 14)⟩,Z2576,Z3594⟩,⟨⟨Z935,(R (R Z5630 u32 32) u96 96),Z935,Z935⟩,⟨Z1814,(R Z7253 u46 46),Z1814,Z1814⟩,(R u117 Z2749 117),Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4695 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,(R (R Z6280 u46 46) u77 77),Z1134,Z1134⟩,⟨(R Z2027 u111 111),(R Z7693 u46 46),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z366 68),Z5332,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1335,Z6796,Z1335,Z1335⟩,Z2276,Z3352⟩,⟨⟨(R u14 Z669 14),(R (R Z5568 u112 112) u120 120),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7066 u77 77),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2639,Z3707⟩,⟨⟨(R u4 Z984 4),(R (R Z5646 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),(R Z7333 u77 77),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2786 117),Z3877⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5102 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1179,(R Z6478 u46 46),Z1179,Z1179⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7751 u111 111),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u65 Z428 65),Z5370,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,(R Z6845 u111 111),Z1394,Z1394⟩,(R (R Z2347 u77 77) u111 111),Z3428⟩,⟨⟨(R (R (R u80 Z809 80) u96 96) u112 112),(R (R Z5597 u32 32) u96 96),(R (R (R u80 Z809 80) u96 96) u112 112),(R (R (R u80 Z809 80) u96 96) u112 112)⟩,⟨(R (R Z1604 u91 91) u96 96),Z7126,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z2694,Z3756⟩,⟨⟨(R u53 Z1027 53),(R Z5721 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1905 117),(R (R Z7367 u77 77) u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2844 117),Z4171⟩⟩,⟨⟨⟨(R u14 Z236 14),(R Z5188 u120 120),(R u14 Z236 14),(R u14 Z236 14)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z6588 u46 46),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2158 u46 46),(R (R Z7843 u46 46) u111 111),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z518,(R (R (R Z5438 u32 32) u91 91) u96 96),Z518,Z518⟩,⟨Z1447,Z6890,Z1447,Z1447⟩,Z2413,Z3540⟩,⟨⟨Z888,(R (R (R Z5614 u32 32) u96 96) u106 106),Z888,Z888⟩,⟨Z1750,(R Z7160 u111 111),Z1750,Z1750⟩,(R u53 Z2729 53),Z3801⟩,⟨⟨Z1076,Z5836,Z1076,Z1076⟩,⟨Z1954,Z7568,Z1954,Z1954⟩,(R u57 Z2926 57),(R (R Z4424 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1117,Z6202,Z1117,Z1117⟩,⟨Z2001,Z7655,Z2001,Z2001⟩,(R u57 Z2954 57)⟩,⟨⟨Z328,Z5259,Z328,Z328⟩,⟨Z1311,Z6718,Z1311,Z1311⟩,(R (R Z2238 u111 111) u123 123),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u80 (R u68 Z589 68) 80),Z5521,(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨(R u14 Z1510 14),(R Z7018 u46 46),(R u14 Z1510 14),(R u14 Z1510 14)⟩,Z2585,Z3620⟩,⟨⟨Z950,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z950,Z950⟩,⟨(R u4 Z1822 4),(R Z7269 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2754 53),Z3859⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4979 u32 32) u96 96),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1151,Z6370,Z1151,Z1151⟩,⟨Z2032,(R Z7709 u111 111),Z2032,Z2032⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1339,Z6820,Z1339,Z1339⟩,(R (R Z2291 u106 106) u112 112),Z3373⟩,⟨⟨Z717,(R Z5583 u120 120),Z717,Z717⟩,⟨Z1566,Z7098,Z1566,Z1566⟩,(R Z2660 u123 123),Z3713⟩,⟨⟨(R u4 Z990 4),(R (R Z5650 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R (R Z7340 u77 77) u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2806,Z3881⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1186,Z6515,Z1186,Z1186⟩,⟨(R u57 Z2091 57),(R Z7760 u111 111),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3102 u123 123)⟩,⟨⟨Z464,Z5411,Z464,Z464⟩,⟨Z1403,(R Z6853 u111 111),Z1403,Z1403⟩,(R (R Z2398 u78 78) u112 112),Z3489⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z7132,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2713 u120 120),Z3761⟩,⟨⟨(R u53 Z1039 53),Z5731,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1913 117),(R (R Z7385 u77 77) u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2848 117),Z4309⟩⟩,⟨⟨⟨Z270,(R (R Z5215 u91 91) u112 112),Z270,Z270⟩,⟨(R u57 Z1244 57),(R Z6614 u46 46),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2189,(R u128 Z3197 128)⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1471,(R Z6914 u111 111),Z1471,Z1471⟩,Z2459,Z3563⟩,⟨⟨Z901,(R (R (R Z5618 u32 32) u96 96) u112 112),Z901,Z901⟩,⟨(R Z1764 u106 106),(R Z7168 u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2736 53),Z3823⟩,⟨⟨Z1090,Z6006,Z1090,Z1090⟩,⟨Z1965,(R Z7593 u46 46),Z1965,Z1965⟩,(R u121 Z2933 121),(R (R Z4433 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1101,Z6062,Z1101,Z1101⟩,⟨Z1972,(R Z7619 u46 46),Z1972,Z1972⟩,(R u121 Z2942 121)⟩,⟨⟨Z281,(R (R Z5236 u32 32) u96 96),Z281,Z281⟩,⟨(R u121 Z1270 121),(R Z6658 u46 46),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2202,Z3211⟩,⟨⟨(R u4 Z555 4),(R (R Z5510 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1495,(R (R Z6928 u46 46) u77 77),Z1495,Z1495⟩,(R u57 (R u53 Z2512 53) 57),Z3575⟩,⟨⟨Z914,(R (R Z5623 u32 32) u96 96),Z914,Z914⟩,⟨Z1797,Z7229,Z1797,Z1797⟩,(R u117 Z2741 117),Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4465 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1123,(R Z6242 u77 77),Z1123,Z1123⟩,⟨Z2010,(R Z7678 u46 46),Z2010,Z2010⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z340 4),Z5277,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1322,(R Z6745 u111 111),Z1322,Z1322⟩,Z2245,Z3325⟩,⟨⟨(R u14 Z605 14),(R (R Z5547 u106 106) u120 120),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1531,(R (R Z7031 u46 46) u111 111),Z1531,Z1531⟩,Z2608,Z3671⟩,⟨⟨(R Z968 u91 91),(R (R (R Z5639 u32 32) u96 96) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1836 4),(R (R Z7287 u46 46) u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2759 53),Z3864⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4985 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1161,Z6410,Z1161,Z1161⟩,⟨Z2044,(R Z7724 u111 111),Z2044,Z2044⟩,(R Z3073 u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z5347 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,Z6830,Z1349,Z1349⟩,(R Z2319 u46 46),Z3388⟩,⟨⟨(R u80 Z739 80),(R (R Z5590 u32 32) u96 96),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨Z1593,Z7109,Z1593,Z1593⟩,Z2667,Z3725⟩,⟨⟨(R u68 Z1008 68),(R Z5659 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R Z7353 u77 77),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2817 53),Z3886⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5122 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1207 u32 32),Z6546,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2125 121),(R (R Z7791 u46 46) u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z493,(R (R (R Z5431 u32 32) u91 91) u96 96),Z493,Z493⟩,⟨(R Z1419 u32 32),(R Z6874 u46 46),(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2405,Z3503⟩,⟨⟨(R u65 Z854 65),(R (R Z5607 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z7140,Z1706,Z1706⟩,(R Z2718 u120 120),Z3778⟩,⟨⟨(R u117 Z1058 117),(R (R Z5775 u106 106) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1945 u46 46),Z7501,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2882,(R (R Z4369 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4446 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z6130,Z1105,Z1105⟩,⟨Z1976,Z7633,Z1976,Z1976⟩,(R u57 Z2947 57)⟩,⟨⟨Z310,(R (R (R Z5240 u32 32) u96 96) u112 112),Z310,Z310⟩,⟨(R Z1282 u91 91),(R Z6677 u111 111),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2212,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1499 u77 77),Z6982,(R Z1499 u77 77),(R Z1499 u77 77)⟩,(R u121 (R u117 Z2550 117) 121),Z3589⟩,⟨⟨Z928,(R (R Z5627 u32 32) u96 96),Z928,Z928⟩,⟨Z1805,(R Z7244 u46 46),Z1805,Z1805⟩,(R u117 Z2745 117),Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4499 u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1127,(R Z6262 u77 77),Z1127,Z1127⟩,⟨(R Z2024 u111 111),Z7688,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z353 4),(R Z5297 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1329,(R Z6761 u111 111),Z1329,Z1329⟩,Z2254,Z3337⟩,⟨⟨(R u14 Z657 14),(R Z5559 u112 112),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z7058 u77 77),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2623,Z3677⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),(R (R Z7317 u77 77) u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2763 53),Z3874⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5075 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1176,Z6458,Z1176,Z1176⟩,⟨(R Z2079 u120 120),(R Z7737 u46 46),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u65 Z421 65),(R (R Z5351 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,Z6842,Z1363,Z1363⟩,(R (R Z2344 u77 77) u111 111),Z3424⟩,⟨⟨(R (R u80 (R Z806 u78 78) 80) u112 112),(R (R (R Z5594 u32 32) u96 96) u120 120),(R (R u80 (R Z806 u78 78) 80) u112 112),(R (R u80 (R Z806 u78 78) 80) u112 112)⟩,⟨(R (R Z1600 u91 91) u96 96),Z7118,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,Z2672,Z3738⟩,⟨⟨(R u68 Z1015 68),(R (R Z5713 u106 106) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1893,(R (R Z7359 u77 77) u111 111),Z1893,Z1893⟩,(R u53 Z2821 53),(R (R Z4137 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5126 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z6556 u46 46),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2138,(R Z7833 u46 46),Z2138,Z2138⟩,Z3158⟩,⟨⟨Z514,(R (R (R Z5435 u32 32) u91 91) u96 96),Z514,Z514⟩,⟨(R (R Z1442 u91 91) u96 96),Z6887,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,Z2409,Z3534⟩,⟨⟨Z882,(R (R (R Z5611 u32 32) u96 96) u106 106),Z882,Z882⟩,⟨Z1736,(R Z7149 u111 111),Z1736,Z1736⟩,(R u53 Z2725 53),Z3786⟩,⟨⟨(R u117 Z1065 117),(R Z5801 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1949 u46 46),(R Z7527 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2918 57),(R (R Z4421 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R Z6157 u111 111),Z1114,Z1114⟩,⟨Z1986,(R Z7649 u111 111),Z1986,Z1986⟩,(R u57 Z2951 57)⟩,⟨⟨Z322,(R (R Z5244 u32 32) u96 96),Z322,Z322⟩,⟨Z1300,(R (R Z6690 u46 46) u111 111),Z1300,Z1300⟩,Z2224,(R u128 Z3291 128)⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R (R Z5518 u32 32) u96 96),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨Z1507,(R Z6997 u46 46),Z1507,Z1507⟩,Z2581,Z3595⟩,⟨⟨Z938,(R (R Z5631 u32 32) u96 96),Z938,Z938⟩,⟨Z1815,Z7259,Z1815,Z1815⟩,(R u117 Z2750 117),Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4719 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,(R Z6286 u77 77),Z1135,Z1135⟩,⟨(R Z2028 u111 111),(R Z7694 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z367 68),(R Z5336 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1336,(R Z6803 u111 111),Z1336,Z1336⟩,Z2278,Z3353⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u46 46),(R Z5571 u112 112),(R (R (R u14 Z678 14) u16 16) u46 46),(R (R (R u14 Z678 14) u16 16) u46 46)⟩,⟨Z1553,Z7083,Z1553,Z1553⟩,Z2645,Z3708⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R Z7334 u77 77),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2787 117),Z3878⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5111 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1180,Z6494,Z1180,Z1180⟩,⟨Z2083,Z7754,Z2083,Z2083⟩,(R u128 Z3096 128)⟩,⟨⟨(R Z436 u77 77),Z5395,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1396,Z6850,Z1396,Z1396⟩,Z2382,Z3458⟩,⟨⟨(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R (R (R Z5598 u32 32) u96 96) u106 106),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112)⟩,⟨(R u1 Z1663 1),Z7128,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2700,Z3758⟩,⟨⟨(R u53 Z1032 53),Z5724,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),(R (R Z7373 u46 46) u77 77),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2845 117),(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z5195 u32 32) u96 96),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1235,Z6602,Z1235,Z1235⟩,(R Z2159 u46 46),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z523,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z523,Z523⟩,⟨Z1450,Z6892,Z1450,Z1450⟩,Z2414,Z3545⟩,⟨⟨Z895,(R (R (R Z5615 u32 32) u96 96) u106 106),Z895,Z895⟩,⟨(R Z1760 u106 106),(R Z7163 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2731 53),Z3803⟩,⟨⟨Z1079,(R Z5853 u120 120),Z1079,Z1079⟩,⟨Z1959,(R Z7574 u46 46),Z1959,Z1959⟩,(R u57 Z2928 57),(R (R Z4425 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4457 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1118,Z6206,Z1118,Z1118⟩,⟨Z2003,(R Z7656 u46 46),Z2003,Z2003⟩,(R u57 Z2955 57)⟩,⟨⟨Z329,Z5260,Z329,Z329⟩,⟨Z1312,Z6719,Z1312,Z1312⟩,(R (R Z2240 u111 111) u123 123),Z3317⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R Z5525 u112 112),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨(R u14 Z1517 14),(R Z7019 u111 111),(R u14 Z1517 14),(R u14 Z1517 14)⟩,Z2598,Z3637⟩,⟨⟨Z956,(R (R (R Z5635 u32 32) u96 96) u112 112),Z956,Z956⟩,⟨(R u4 Z1825 4),(R Z7275 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2755 53),Z3860⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1153,Z6378,Z1153,Z1153⟩,⟨Z2033,(R Z7715 u111 111),Z2033,Z2033⟩,(R u57 Z3014 57)⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R (R Z5343 u32 32) u96 96),(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨Z1340,Z6823,Z1340,Z1340⟩,(R Z2293 u112 112),Z3382⟩,⟨⟨Z721,Z5585,Z721,Z721⟩,⟨Z1568,(R Z7103 u46 46),Z1568,Z1568⟩,(R Z2661 u123 123),Z3715⟩,⟨⟨(R u68 Z999 68),(R (R Z5651 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R Z7343 u77 77),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2807 53),Z3882⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5118 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1189,(R Z6518 u46 46),Z1189,Z1189⟩,⟨(R u57 Z2093 57),(R (R Z7763 u46 46) u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5413 u120 120),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1404,(R Z6859 u46 46),Z1404,Z1404⟩,(R (R (R Z2400 u78 78) u106 106) u112 112),Z3491⟩,⟨⟨(R u65 Z843 65),(R (R Z5602 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z7133 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2714 u120 120),Z3762⟩,⟨⟨(R u53 Z1041 53),(R (R Z5734 u112 112) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1914 117),(R (R Z7388 u46 46) u77 77),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2857 u120 120),(R (R (R Z4317 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R (R Z5222 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1248 57),(R Z6618 u111 111),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2194,(R u128 Z3198 128)⟩,⟨⟨(R Z543 u91 91),(R Z5476 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1472,(R Z6919 u77 77),Z1472,Z1472⟩,(R (R Z2475 u46 46) u64 64),Z3564⟩,⟨⟨Z903,(R (R Z5619 u32 32) u96 96),Z903,Z903⟩,⟨Z1765,(R Z7179 u77 77),Z1765,Z1765⟩,(R u117 Z2737 117),Z3826⟩,⟨⟨Z1093,(R Z6014 u46 46),Z1093,Z1093⟩,⟨Z1966,Z7595,Z1966,Z1966⟩,(R u121 Z2934 121),(R (R Z4435 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21820 ok21820)
