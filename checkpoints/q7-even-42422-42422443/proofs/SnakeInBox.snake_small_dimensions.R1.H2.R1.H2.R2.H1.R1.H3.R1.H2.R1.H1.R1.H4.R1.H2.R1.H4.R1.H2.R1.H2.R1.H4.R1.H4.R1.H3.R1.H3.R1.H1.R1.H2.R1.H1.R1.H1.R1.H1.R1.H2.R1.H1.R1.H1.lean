import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29844 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 8560027928508030550048) (lf 90117)) (node (lf 11879653543) (lf 17046683676) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412365) (lf 16107044918) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 124807186874428) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812045835) (lf 918829990421299246) (lf 120958090870832) (lf 1812045835)) (node (lf 1080961229026295952) (lf 1080966172666970142) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804250415303) (lf 9298113889528636407886) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 6936696424625011425292) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 15301910628) (lf 12013756563) (lf 12013756563)) (node (lf 16980091067) (lf 117653515976748) (lf 16980091067) (lf 16980091067)) (node (lf 193520556703776) (lf 8855464099248444571744) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260685) (lf 792711605111881742) (lf 3260685) (lf 3260685))) (node (node (lf 10478020867438799962124) (lf 102258474139676) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466157489772093574) (lf 8412553062806469427246) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642281) (lf 1022435872735952918) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260743) (lf 6789122477532624715798) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597573) (lf 3506557) (lf 1044923081460006944) (lf 1597573)) (node (lf 12550758563) (lf 1135039055815114780) (lf 12550758563) (lf 12550758563)) (node (lf 5839167571) (lf 918836586618650682) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510795824) (lf 1044959921408114758) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81000833945388945089052676) (lf 125353251864630) (lf 107764756545596) (lf 81000833945388945089052676)) (node (lf 12685090981) (lf 1080977167783411742) (lf 12685090981) (lf 12685090981)) (node (lf 66526426882133) (lf 126458065109076) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164312) (lf 990895281510252556) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84023517438318590189256710) (lf 1080989263955099748) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416589985) (lf 963882476215304236) (lf 12416589985) (lf 12416589985)) (node (lf 1876195) (lf 1135039055815180400) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 14765113358) (lf 3277079) (lf 3277079))) (node (node (lf 53328528793629) (lf 963872580610506780) (lf 53328528793629) (lf 53328528793629)) (node (lf 14564270277) (lf 125356003328046) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 15234973722) (lf 892971) (lf 892971)) (node (lf 3375445) (lf 122055857520662) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1220741) (lf 113258757996572) (lf 14765260832) (lf 1220741)) (node (lf 34637770711055) (lf 139646432804894) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510599237843) (lf 126456320278586) (lf 121510599237843) (lf 121510599237843)) (node (lf 111830139851395718072385586) (lf 1802339) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 927820697673220230) (lf 1144016568860000314) (lf 1818686) (lf 927820697673220230)) (node (lf 31339772698647) (lf 15033171998) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509721) (lf 131955757547606) (lf 123709622509721) (lf 123709622509721)) (node (lf 14020088513050675347516) (lf 990873291411587086) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825475609) (lf 3624124444) (lf 3825475609) (lf 3825475609)) (node (lf 1613893) (lf 15033172012) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1022399588314824718) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440941) (lf 87970862596116) (lf 3440941) (lf 3440941))) (node (node (lf 12013854883) (lf 1135019264605519900) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 9298239972726016966702) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056395) (lf 1022408385884373028) (lf 2056395) (lf 2056395)) (node (lf 3440993) (lf 720660606935629850) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1253511) (lf 1089566) (lf 846767993571999782) (lf 1253511)) (node (lf 1071952929991475342) (lf 117653515976734) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002017000365523092) (lf 9371900864724097204300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056518695862450) (lf 6936642381429482881036) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715087) (lf 1080980467727859796) (lf 14765719640) (lf 10805715087)) (node (lf 94905178115550791936065562) (lf 1080990361923141662) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 138553297895628) (lf 126459138850916) (lf 138553297895628) (lf 138553297895628)) (node (lf 140204511772894) (lf 8559982882616152113166) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 32437539397643) (lf 112155286667292) (lf 32437539397643) (lf 32437539397643)) (node (lf 8412670172895966150788) (lf 1144046255204073516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 1022418280415428628) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 120956211822612) (lf 3440955) (lf 3440955))) (node (node (lf 8486285992611741450374) (lf 1035944469373550620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523106831) (lf 1135019264605519926) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980517101) (lf 15235072038) (lf 16980517101) (lf 16980517101)) (node (lf 3309929) (lf 103364428267546) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286727) (lf 3408249) (lf 91270202834976) (lf 286727)) (node (lf 12416524453) (lf 123153356161052) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412305) (lf 1035951066443415606) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 15235252284) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403029131) (lf 1035923580733145134) (lf 14899609648) (lf 10403029131)) (node (lf 3691405331) (lf 927853678659469342) (lf 3691405331) (lf 3691405331)) (node (lf 122609976631447) (lf 13825409102) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800663) (lf 999887087601975308) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190509587) (lf 16912523388) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823216705591) (lf 138546787041324) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212065) (lf 9298194966416557129828) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244303) (lf 990895281644470286) (lf 3244303) (lf 3244303))) (node (node (lf 18144022421519) (lf 117653515976732) (lf 18144022421519) (lf 18144022421519)) (node (lf 5436416071) (lf 9298077843139431333934) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659657) (lf 15234940950) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391821) (lf 8560009908611962896406) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335435) (lf 3408255) (lf 990899680899006496) (lf 1335435)) (node (lf 33538124898317) (lf 1144052852273938460) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916739) (lf 9298086856935755857978) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367919587504) (lf 15235530832) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 918813498284261508) (lf 138546787041285) (lf 999917877149237308) (lf 918813498284261508)) (node (lf 16443187349) (lf 963886874261880862) (lf 16443187349) (lf 16443187349)) (node (lf 53332287332377) (lf 139652204838996) (lf 53332287332377) (lf 53332287332377)) (node (lf 13872496542763149099064) (lf 76971183161356) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 963853893275631750) (lf 1144039658604183652) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12617908384) (lf 1144026463994478636) (lf 12617908384) (lf 12617908384)) (node (lf 1876069) (lf 1022401787203895308) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 5903633724897170210836) (lf 3490079) (lf 3490079))) (node (node (lf 10625473221738958618640) (lf 1080966172666970140) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5302231115) (lf 138550143057966) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 1022413883174158368) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3408215) (lf 108861718052886) (lf 3408215) (lf 3408215)))) (node (node (node (lf 188423) (lf 123151744991239) (lf 96768029491236) (lf 188423)) (node (lf 91277957943849737030778894) (lf 954858784151683102) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510599237829) (lf 139650460008506) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007251) (lf 1859806) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 13690830855) (lf 127556503011396) (lf 1187857)) (node (lf 1515577) (lf 983070) (lf 1515577) (lf 1515577)) (node (lf 1008925627905638552) (lf 8486511197877514797142) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1139548161054572732) (lf 6051207674188580175886) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10805780631) (lf 116553869934620) (lf 10805780631) (lf 10805780631)) (node (lf 97926090784102505085681668) (lf 16912449580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 1022420479036063758) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440943) (lf 96766955749396) (lf 3440943) (lf 3440943))) (node (node (lf 88255274378863047984037892) (lf 13825064988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124496039062568972) (lf 918836583665713206) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941613) (lf 124805576261668) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 87971265249306) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1253509) (lf 95666437472300) (lf 11140579366) (lf 1253509)) (node (lf 62125695688745) (lf 126450682740766) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426915254343) (lf 13691191372) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121131093) (lf 81373255860236) (lf 8121131093) (lf 8121131093))) (node (node (lf 11879587985) (lf 1135023662652096519) (lf 15571058792) (lf 11879587985)) (node (lf 1126003273486450858) (lf 1135039055815114782) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202833862863) (lf 139653278580836) (lf 140202833862863) (lf 140202833862863)) (node (lf 3416479) (lf 720654009865863182) (lf 3416479) (lf 3416479))) (node (node (lf 12483518602) (lf 360476) (lf 12483518602) (lf 12483518602)) (node (lf 56630687948871) (lf 927837185984872494) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498665) (lf 1022435872601735188) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309887) (lf 14765162516) (lf 3309887) (lf 3309887))) (node (node (lf 1384489) (lf 1144030862041055260) (lf 1384489) (lf 1384489)) (node (lf 12322920480632667160590) (lf 1144027563506122806) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980484301) (lf 1044959919931719728) (lf 16980484301) (lf 16980484301)) (node (lf 3457387) (lf 1044919782925123610) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548875) (lf 3506553) (lf 990893083829141536) (lf 548875)) (node (lf 15637881001) (lf 1080989262411497500) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192781) (lf 1035953265466703926) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718415) (lf 1859646) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476787339) (lf 95666438078510) (lf 12348686392) (lf 11476787339)) (node (lf 12550824099) (lf 112158239719454) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 1026933972792016974) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 747674508118507532) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046451145187332) (lf 1026943867054456837) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 34638307647519) (lf 954865381221548076) (lf 34638307647519) (lf 34638307647519)) (node (lf 1013431976714764448) (lf 1135032458745413732) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178773) (lf 120955809021966) (lf 3178773) (lf 3178773))) (node (node (lf 34636696870935) (lf 126450682740764) (lf 34636696870935) (lf 34636696870935)) (node (lf 5973286981) (lf 9371873826633658515502) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110461640) (lf 1022420479841370138) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408207) (lf 990883187553255446) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597603) (lf 3539327) (lf 990900780410650656) (lf 1597603)) (node (lf 33538124849165) (lf 112155286667294) (lf 33538124849165) (lf 33538124849165)) (node (lf 963886882651390098) (lf 9298113878533520130106) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 974965) (lf 120960775381080) (lf 974965) (lf 974965))) (node (node (lf 43432789811215) (lf 954865384510095418) (lf 14899707964) (lf 43432789811215)) (node (lf 1098981675520901268) (lf 1135023662652096542) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 103971162662587912732344344) (lf 8855473099850629562452) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072827) (lf 9395896332) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 1080990363466727526) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 14227767340) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 1022420478901846028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277089) (lf 6936669407425293664276) (lf 3277089) (lf 3277089))) (node (node (lf 15100813465) (lf 927853678659469340) (lf 15100813465) (lf 15100813465)) (node (lf 13893214411) (lf 8486529190285791756334) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 124805307826208) (lf 1941707) (lf 1941707)) (node (lf 3178841) (lf 118757322850326) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1237127) (lf 8053293063) (lf 1044956070835716132) (lf 1237127)) (node (lf 131403519221927) (lf 1035923578652311582) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311307415701) (lf 9298185936127558189114) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023635) (lf 5903597691702104670220) (lf 2023635) (lf 2023635))) (node (node (lf 5435957263) (lf 112159112495180) (lf 14765572166) (lf 5435957263)) (node (lf 11511308765289750265880) (lf 1080987063388209182) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709890928845) (lf 9298239994716249522262) (lf 123709890928845) (lf 123709890928845)) (node (lf 1720444884832141422) (lf 990874390923231246) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12416393365) (lf 125351036698652) (lf 12416393365) (lf 12416393365)) (node (lf 125907840311491) (lf 1135030259721961516) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288199) (lf 1044959917650018318) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178801) (lf 990895282047123476) (lf 3178801) (lf 3178801))) (node (node (lf 1026913085091496068) (lf 1080977167783411740) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306960629901) (lf 12482723894) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194605) (lf 15235055652) (lf 7584194605) (lf 7584194605)) (node (lf 3506533) (lf 990888685379911706) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1384593) (lf 360453) (lf 14899527718) (lf 1384593)) (node (lf 11215841098488869093392) (lf 918836583665713182) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511405016791359471638) (lf 9371972922318135263308) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980549861) (lf 82472767504396) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812127763) (lf 1026938371845161046) (lf 1812127763) (lf 1812127763)) (node (lf 1126002723126591642) (lf 1144052852273938462) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139653010940118) (lf 139653412798566) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178761) (lf 999887087736193038) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477275) (lf 131948911886364) (lf 33537319477275) (lf 33537319477275)) (node (lf 98531217821735768226848774) (lf 1008901980485500974) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 16845537300) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195205) (lf 6493947550754970746902) (lf 3195205) (lf 3195205))) (node (node (lf 7046766631) (lf 1080981565829988380) (lf 7046766631) (lf 7046766631)) (node (lf 122609439662223) (lf 1035945568885194806) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751535) (lf 1022425979412856888) (lf 8523751535) (lf 8523751535)) (node (lf 3375473) (lf 10335420442) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 999902482107170848) (lf 77978150488493595035746308)) (node (lf 3959775267) (lf 1080990361923141660) (lf 3959775267) (lf 3959775267)) (node (lf 101553901283135817486237712) (lf 1135039055815114806) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856716849) (lf 15235317828) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7453250302387237781643) (lf 117656670355510) (lf 14899675192) (lf 7453250302387237781643)) (node (lf 12416606357) (lf 13825064990) (lf 12416606357) (lf 12416606357)) (node (lf 9076770979996205891734) (lf 117661971955796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139654554501334) (lf 96766418878476) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1237015) (lf 1035953267547095140) (lf 1237015) (lf 1237015)) (node (lf 11732412989545260630046) (lf 1080966172666970156) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 827491) (lf 9372026979807314968678) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 108861181181966) (lf 3326229) (lf 3326229))) (node (node (lf 10551816850933027094542) (lf 139646432886812) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 7047159881) (lf 8265105211006091182126) (lf 7047159881) (lf 7047159881)) (node (lf 1080992018976014504) (lf 1022435873004388378) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3178833) (lf 990893083158052886) (lf 3178833) (lf 3178833)))) (node (node (node (lf 172037) (lf 8925839388) (lf 10738073632) (lf 172037)) (node (lf 34637904994347) (lf 123151745122334) (lf 34637904994347) (lf 34637904994347)) (node (lf 12544308436063486623812) (lf 9298122885732774887482) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974947) (lf 14496325720) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590043142) (lf 1026922978548154426) (lf 120960775290942) (lf 81605370723245044590043142)) (node (lf 31339772796967) (lf 1080981565829988382) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509781) (lf 9372026969911710318676) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711436586065756268) (lf 14765096972) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972893719) (lf 1135039056419192944) (lf 5972893719) (lf 5972893719)) (node (lf 13624713411) (lf 1035945568885194796) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 124809469067276) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227943) (lf 6936696429023057936404) (lf 3227943) (lf 3227943))) (node (node (lf 3422855203) (lf 1026932871938015260) (lf 3422855203) (lf 3422855203)) (node (lf 13893197963) (lf 8855473078959908634670) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 1044959918857977888) (lf 1958091) (lf 1958091)) (node (lf 3342681) (lf 14899396630) (lf 3342681) (lf 3342681)))) (node (node (node (lf 598023) (lf 9060139038) (lf 8560081975002093977638) (lf 598023)) (node (lf 1071953480082866342) (lf 1144009971319816222) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9003002018649834406084) (lf 9372026955618059157562) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056371) (lf 990869992742436876) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 14228168788) (lf 1802320) (lf 3288604689)) (node (lf 34638710399003) (lf 1080989262411497502) (lf 34638710399003) (lf 34638710399003)) (node (lf 1135030266232471756) (lf 131956428636256) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 14093884496544902529086) (lf 6493947546356924235790) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14564139161) (lf 138546786844700) (lf 14564139161) (lf 14564139161)) (node (lf 125908377247941) (lf 1144039658134208556) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 1022401787740766228) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277113) (lf 120956211675156) (lf 3277113) (lf 3277113))) (node (node (lf 56628540203047) (lf 963886874261880860) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472097464460) (lf 102262634922038) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389501005) (lf 1022424878693253158) (lf 8389501005) (lf 8389501005)) (node (lf 3457383) (lf 846761396502233114) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1646761) (lf 8926461996) (lf 120958090723376) (lf 1646761)) (node (lf 11879702673) (lf 12482723870) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748167) (lf 9371981929517390020684) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007269) (lf 990876589812301836) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 117656804851798) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 1008901980485435436) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 16912449656) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 6936723447322287325198) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 95661135872028) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 1135002771930923054) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227497) (lf 1022418280549646358) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342661) (lf 8559982887014198624278) (lf 3342661) (lf 3342661))) (node (node (lf 3825606697) (lf 15435874332) (lf 3825606697) (lf 3825606697)) (node (lf 1071970524325265550) (lf 1144031961552699446) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927759) (lf 15235219512) (lf 7449927759) (lf 7449927759)) (node (lf 3482023) (lf 1044956070164627482) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3506547) (lf 6789149504627947126816) (lf 548869)) (node (lf 12416524455) (lf 1026943867054456860) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434573) (lf 983094) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 1022435875286089788) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812062219) (lf 954858787440328750) (lf 11811815472) (lf 1812062219)) (node (lf 1466419) (lf 102262634922014) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 125358150811726) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 720652911562194956) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 16107217008) (lf 14161240211) (lf 14161240211)) (node (lf 2072765) (lf 442412) (lf 2072765) (lf 2072765)) (node (lf 1585320401054597152) (lf 9298194964217533874272) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326221) (lf 990888684574605326) (lf 3326221) (lf 3326221))) (node (node (lf 18144022454295) (lf 112155286749212) (lf 18144022454295) (lf 18144022454295)) (node (lf 8486466157489704943750) (lf 8855274920576303972398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807456308923179341512744) (lf 124809334931478) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342663) (lf 720658407912374294) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138823) (lf 3539325) (lf 10737926176) (lf 1138823)) (node (lf 12550758539) (lf 1144046255204073500) (lf 12550758539) (lf 12550758539)) (node (lf 5704933395) (lf 9298077849736501100602) (lf 5704933395) (lf 5704933395)) (node (lf 132507057856689) (lf 15235334214) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 81000834017446539126980612) (lf 126452763508790) (lf 999907981544439868) (lf 81000834017446539126980612)) (node (lf 12685090965) (lf 113257751363614) (lf 12685090965) (lf 12685090965)) (node (lf 66526963769431) (lf 131955623329876) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164280) (lf 999902480764993548) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 84023517546404981246148614) (lf 125352379449349) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103366442483872) (lf 13690830892) (lf 103366442483872) (lf 103366442483872)) (node (lf 1892579) (lf 9372081028500401651824) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 1044957168870948878) (lf 3293463) (lf 3293463))) (node (node (lf 53328528793625) (lf 12482723868) (lf 53328528793625) (lf 53328528793625)) (node (lf 15638012101) (lf 126455514972206) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 16845586458) (lf 909355) (lf 909355)) (node (lf 3424597) (lf 1044917583901868054) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1351813) (lf 116557158711324) (lf 14899478560) (lf 1351813)) (node (lf 91277957943850287122169894) (lf 95661135872030) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307530389) (lf 131953878499386) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023669) (lf 1859804) (lf 2023669) (lf 2023669))) (node (node (lf 7600842263877932630150) (lf 954875280114745420) (lf 15570108478) (lf 7600842263877932630150)) (node (lf 34638307581975) (lf 15301640222) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 14362280022) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664395965) (lf 81373390077966) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5972959257) (lf 102258473943068) (lf 5972959257) (lf 5972959257)) (node (lf 55531042021443) (lf 15301640236) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 1022401787338113038) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457325) (lf 90169885884436) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 1144026463994478620) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 9372026949020989390894) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 1022418281489170468) (lf 2056363) (lf 2056363)) (node (lf 3473761) (lf 7969714100451206758426) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1384583) (lf 1105950) (lf 990895283255083046) (lf 1384583)) (node (lf 1450033) (lf 442398) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 117661435084876) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007157) (lf 7231790286609372577804) (lf 2007157) (lf 2007157))) (node (node (lf 11879456911) (lf 116556286296071) (lf 14899937368) (lf 11879456911)) (node (lf 94905178124557991190806554) (lf 126451891093534) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135030266232471756) (lf 131956697071716) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 140204511707358) (lf 84671925010446) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 102264984453258) (lf 113254932512796) (lf 102264984453258) (lf 102264984453258)) (node (lf 8412670172896167501956) (lf 138546787581996) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1908841) (lf 1022420479438716948) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 9932767252) (lf 3473723) (lf 3473723))) (node (node (lf 1035920284480454790) (lf 1080980466318344220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12322920481182758551622) (lf 1144026463994478646) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175177933) (lf 1022425978875985968) (lf 16175177933) (lf 16175177933)) (node (lf 3342697) (lf 84667764555802) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 548871) (lf 3424633) (lf 792721500716531744) (lf 548871)) (node (lf 15637749925) (lf 1135030259721961500) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434513) (lf 1080987063388209206) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718439) (lf 16845865020) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476770955) (lf 1080959575597105157) (lf 127555160834096) (lf 11476770955)) (node (lf 1532083) (lf 13690830878) (lf 1532083) (lf 1532083)) (node (lf 118211661586583) (lf 138552290541646) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800631) (lf 8560009903114404757516) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182728842672787832836) (lf 16912449543) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638576082975) (lf 139646432886828) (lf 34638576082975) (lf 34638576082975)) (node (lf 123710025179297) (lf 9371981942711529554020) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260687) (lf 999902480899211278) (lf 3260687) (lf 3260687))) (node (node (lf 34636831121431) (lf 442396) (lf 34636831121431) (lf 34636831121431)) (node (lf 5973286983) (lf 9371864819434403758126) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404841) (lf 16845553686) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457357) (lf 87970996813846) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597579) (lf 3441023) (lf 107762877497376) (lf 1597579)) (node (lf 33538393350181) (lf 95660598984734) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916691) (lf 9371873833230728282170) (lf 14295916691) (lf 14295916691)) (node (lf 132507124990128) (lf 127558583386192) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112159649513604) (lf 138547391594550) (lf 8560262131081817030716) (lf 112159649513604)) (node (lf 12684927125) (lf 14227767326) (lf 12684927125) (lf 12684927125)) (node (lf 66526426865689) (lf 8486529211176512684116) (lf 66526426865689) (lf 66526426865689)) (node (lf 1024123) (lf 120955674804236) (lf 1024123) (lf 1024123))) (node (node (lf 963853893275631750) (lf 1144039658134208519) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12349472928) (lf 13825065004) (lf 12349472928) (lf 12349472928)) (node (lf 57731139018789) (lf 1022405085738827788) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178785) (lf 6789077440436839301140) (lf 3178785) (lf 3178785))) (node (node (lf 87046200935750735069642768) (lf 102262634922012) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5302214723) (lf 139649654702126) (lf 5302214723) (lf 5302214723)) (node (lf 1958125) (lf 1022418281220735008) (lf 1958125) (lf 1958125)) (node (lf 3424599) (lf 120956346040342) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 125351036682245) (lf 990893084097576996) (lf 319495)) (node (lf 97318524510375) (lf 963865983540641822) (lf 97318524510375) (lf 97318524510375)) (node (lf 134705007239381) (lf 9298167921729048674362) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007219) (lf 2056414) (lf 2007219) (lf 2007219))) (node (node (lf 1140973581) (lf 1026932871938015237) (lf 13288210502) (lf 1140973581)) (node (lf 66524279136297) (lf 16912449566) (lf 66524279136297) (lf 66524279136297)) (node (lf 977398781112287384) (lf 8855446079352376918102) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1139548160517701820) (lf 6493929531958414721038) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12416393367) (lf 117653515780124) (lf 12416393367) (lf 12416393367)) (node (lf 97926681079912863791333380) (lf 17046683692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726957799) (lf 1022425976594284558) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457327) (lf 7969822183543728963604) (lf 3457327) (lf 3457327))) (node (node (lf 10773348921001831055364) (lf 1008919572671741980) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121509793849485) (lf 927843783054671926) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194661) (lf 1022435873675477028) (lf 7584194661) (lf 7584194661)) (node (lf 3391845) (lf 90170288537626) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1384581) (lf 8925921324) (lf 11140726822) (lf 1384581)) (node (lf 62125695688721) (lf 8053506078) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106488855) (lf 138552156323916) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 5682272791614206427148) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 14362386518) (lf 15571075176) (lf 1204243)) (node (lf 1126003273486450842) (lf 1144046255204073502) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699579599) (lf 131956831289446) (lf 140202699579599) (lf 140202699579599)) (node (lf 3514795) (lf 720654011073822734) (lf 3514795) (lf 3514795))) (node (node (lf 102264984453258) (lf 123151745122332) (lf 102264984453258) (lf 102264984453258)) (node (lf 98530627489893313900199942) (lf 954858784151748654) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 124809469132820) (lf 66528037642343) (lf 66528037642343)) (node (lf 3350935) (lf 14899380244) (lf 3350935) (lf 3350935))) (node (node (lf 2751782949) (lf 14362001436) (lf 2751782949) (lf 2751782949)) (node (lf 122609439695047) (lf 14227767350) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135039063399366860) (lf 15235153968) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3506539) (lf 10335272986) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 8560118000500578123808) (lf 286739)) (node (lf 3154485291) (lf 125352379449372) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192777) (lf 1080989262411497526) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718383) (lf 2056254) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624270987) (lf 1144009971790233646) (lf 118759604551736) (lf 13624270987)) (node (lf 12550824083) (lf 1135019264605519902) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 1035941172046774350) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 8560036924712169029644) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408787) (lf 1026943869403299936) (lf 14295408787) (lf 14295408787)) (node (lf 69823216672815) (lf 963872580610506796) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709958095008) (lf 1144039658134372452) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195157) (lf 122055320649742) (lf 3195157) (lf 3195157))) (node (node (lf 34636696870927) (lf 131948911968284) (lf 34636696870927) (lf 34636696870927)) (node (lf 7047028805) (lf 116559910174766) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110461608) (lf 1022425977399590938) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440975) (lf 91269531746326) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7158066364012550996100) (lf 1089543) (lf 108862389141536) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 113254932512798) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1744981) (lf 117660227125306) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 124809335472216) (lf 958563) (lf 958563))) (node (node (lf 43433863667727) (lf 963872583764852794) (lf 127555966140476) (lf 43433863667727)) (node (lf 1098979476094877844) (lf 1144030862041055262) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 103972048106303450790821912) (lf 1035944470581657684) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2089211) (lf 8560262104693537964044) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 126451891093509) (lf 1677910037) (lf 1677910037)) (node (lf 5570601027) (lf 1135023662652096556) (lf 5570601027) (lf 5570601027)) (node (lf 130307766132933) (lf 1022425976460066828) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227941) (lf 990876590349172756) (lf 3227941) (lf 3227941))) (node (node (lf 15100813457) (lf 963882476215304220) (lf 15100813457) (lf 15100813457)) (node (lf 13758980291) (lf 8855464071760653877294) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 1022435873407041568) (lf 1941675) (lf 1941675)) (node (lf 3211609) (lf 122060555862038) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1368199) (lf 95666437472286) (lf 14765293604) (lf 1368199)) (node (lf 131403519221903) (lf 1080959575597105182) (lf 131403519221903) (lf 131403519221903)) (node (lf 134704738771093) (lf 9371972912422530613306) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023603) (lf 6124958620587021942796) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 1026933971449659397) (lf 14899789894) (lf 2214731789)) (node (lf 1515689) (lf 1135030259721961502) (lf 1515689) (lf 1515689)) (node (lf 139103322218709) (lf 1135024762164019286) (lf 139103322218709) (lf 139103322218709)) (node (lf 14093884496544902529086) (lf 999881590177972238) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563877013) (lf 126450682544156) (lf 14563877013) (lf 14563877013)) (node (lf 117111747322053) (lf 1144037459110920236) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805324288167) (lf 15234875406) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309873) (lf 999902481301864468) (lf 3309873) (lf 3309873))) (node (node (lf 1368103) (lf 113257751363612) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464516) (lf 1008908577555300406) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389501029) (lf 1022413883576811558) (lf 8389501029) (lf 8389501029)) (node (lf 3359079) (lf 96767358402586) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1646737) (lf 1089580) (lf 127554489745446) (lf 1646737)) (node (lf 11216124826914795094032) (lf 927843783054671902) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419557713690646) (lf 8855473095452583051340) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980549845) (lf 5903651734897633214476) (lf 16980549845) (lf 16980549845))) (node (node (lf 10134659219) (lf 1035945571099918422) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 927837185984806956) (lf 1548349) (lf 1548349)) (node (lf 139653010940110) (lf 16107110512) (lf 139653010940110) (lf 139653010940110)) (node (lf 3211529) (lf 8560009904213916385294) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 8053424156) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393167559) (lf 1026916379263418414) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500754985) (lf 1022401787874983958) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227973) (lf 693636810148102166) (lf 3227973) (lf 3227973))) (node (node (lf 3288670245) (lf 117655797940252) (lf 3288670245) (lf 3288670245)) (node (lf 131406606491791) (lf 1080981565829988406) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211023) (lf 124806918438968) (lf 7584211023) (lf 7584211023)) (node (lf 3408241) (lf 8560262112390119358490) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 103364830920736) (lf 1138821)) (node (lf 11745452195) (lf 126451891093532) (lf 11745452195) (lf 11745452195)) (node (lf 101553901350691461298454544) (lf 1144046255204073526) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 124807857963078) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 117653515976711) (lf 120958896029756) (lf 1155085)) (node (lf 12685041829) (lf 1008919572671741982) (lf 12685041829) (lf 12685041829)) (node (lf 9076798001593970114710) (lf 9298122900026426048596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 990893082486964236) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 30238650343447) (lf 1035953267681312868) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685090993) (lf 102262634922028) (lf 12685090993) (lf 12685090993)) (node (lf 843875) (lf 1135033558257041510) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 122055320797198) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 918836583665713180) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 9298122879135705120814) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 124809469181978) (lf 909421) (lf 909421)) (node (lf 3244369) (lf 101165136543766) (lf 3244369) (lf 3244369)))) (node (node (node (lf 303109) (lf 8925921308) (lf 118757993938976) (lf 303109)) (node (lf 34637904994343) (lf 131948911886366) (lf 34637904994343) (lf 34637904994343)) (node (lf 12544308436063486623764) (lf 9371909862027747311674) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974931) (lf 15235481688) (lf 974931) (lf 974931))) (node (node (lf 96216999387275) (lf 1080966174076698682) (lf 14496235582) (lf 96216999387275)) (node (lf 31339772796951) (lf 117655797940254) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441764553) (lf 1144030862041350228) (lf 119311441764553) (lf 119311441764553)) (node (lf 14020088513050675347516) (lf 14899314700) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214797333) (lf 138547391594616) (lf 2214797333) (lf 2214797333)) (node (lf 13624729795) (lf 1080981565829988396) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 1044959917515800588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260711) (lf 7969714097152671875092) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 1035940071326973980) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1035923579860729902) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 10738229280) (lf 1958059) (lf 1958059)) (node (lf 3318163) (lf 127553416003606) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869320014184452) (lf 117653515780101) (lf 96768163708966) (lf 79791760605869320014184452)) (node (lf 8781442908838841073806) (lf 102258474139678) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117540287063797563540) (lf 1135009369001230394) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1859795) (lf 78074720927756) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 1026937269984591877) (lf 1818704) (lf 5436088337)) (node (lf 94905178124558541550665770) (lf 125352379449374) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123160135106764) (lf 15033368672) (lf 123160135106764) (lf 123160135106764)) (node (lf 140204310388959) (lf 693632412101591054) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7969822190145161576596) (lf 139646432690204) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7822338331541218279556) (lf 1080990361923141676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266394278) (lf 1022405086275698708) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309881) (lf 122055723302932) (lf 3309881) (lf 3309881))) (node (node (lf 88858040197222780681601030) (lf 14227767324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062970472097415308) (lf 1135009369000722486) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389500973) (lf 1022425978204897318) (lf 8389500973) (lf 8389500973)) (node (lf 3506535) (lf 990895282449776666) (lf 3506535) (lf 3506535)))) (node (node (node (lf 7379454317793767374980) (lf 138547391594540) (lf 11811668016) (lf 7379454317793767374980)) (node (lf 16174686383) (lf 1008908577555300382) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881991) (lf 9372026965513663807564) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007253) (lf 8559982881516640485388) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 1135024762163740679) (lf 10403111059) (lf 10403111059)) (node (lf 68723570745373) (lf 1144009971319816236) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332287299617) (lf 17046683768) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 7305658328797149446158) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477269) (lf 927837185984806940) (lf 33537319477269) (lf 33537319477269)) (node (lf 7896134315035445444742) (lf 1144009971319881774) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738633) (lf 1022420479572934678) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162439) (lf 84672461881366) (lf 3162439) (lf 3162439))) (node (node (lf 7046832169) (lf 16107044892) (lf 7046832169) (lf 7046832169)) (node (lf 1071978770998050958) (lf 15033172022) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449927727) (lf 16845832248) (lf 7449927727) (lf 7449927727)) (node (lf 3506545) (lf 14765211674) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 747685503234785312) (lf 90119)) (node (lf 15637749927) (lf 1035951066443415580) (lf 15637749927) (lf 15637749927)) (node (lf 44535523155985) (lf 16912449590) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114734831) (lf 1044959920737026108) (lf 17114734831) (lf 17114734831))) (node (node (lf 5033385995) (lf 11678031918) (lf 118759067680816) (lf 5033385995)) (node (lf 3959873587) (lf 1135009369000722462) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 126457662455886) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 7969714092754625363980) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 1089656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576148527) (lf 123151745204268) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401054597152) (lf 9298240000213807661152) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162383) (lf 96766553096206) (lf 3162383) (lf 3162383))) (node (node (lf 18144022454287) (lf 113254932594716) (lf 18144022454287) (lf 18144022454287)) (node (lf 1646665) (lf 9297996778346138517550) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 124809469149206) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342667) (lf 990879889018322966) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204359) (lf 3359103) (lf 882793493264105504) (lf 1204359)) (node (lf 26941055131685) (lf 138546787581980) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151123) (lf 9371864826031473524794) (lf 5839151123) (lf 5839151123)) (node (lf 132507124990184) (lf 124809065988176) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 112709673787531) (lf 131950321729590) (lf 108864268189756) (lf 112709673787531)) (node (lf 12416491669) (lf 1135020364117164062) (lf 12416491669) (lf 12416491669)) (node (lf 53332287332425) (lf 14228062292) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872496543863466033208) (lf 8560136003903971360780) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 84023517546408279848181766) (lf 125353252028516) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12617973936) (lf 112158239719468) (lf 12617973936) (lf 12617973936)) (node (lf 1859779) (lf 1022398488668962828) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 14899331086) (lf 3326231) (lf 3326231))) (node (node (lf 53328528793617) (lf 1008908577555300380) (lf 53328528793617) (lf 53328528793617)) (node (lf 15638143177) (lf 131953073193006) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 1022407286104293408) (lf 811051) (lf 811051)) (node (lf 3490133) (lf 10066837526) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1613957) (lf 1089564) (lf 127554087092256) (lf 1613957)) (node (lf 91277957943850287122169870) (lf 837765192095219742) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785989) (lf 12483231802) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056437) (lf 2056412) (lf 2056437) (lf 2056437))) (node (node (lf 927837190414786694) (lf 963882479369502796) (lf 13153992772) (lf 927837190414786694)) (node (lf 93696104703966975552176150) (lf 15435874334) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622493337) (lf 138552827412566) (lf 123709622493337) (lf 123709622493337)) (node (lf 1139548161054703836) (lf 5682272792713718054926) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5973155865) (lf 112155286552604) (lf 5973155865) (lf 5973155865)) (node (lf 55531042054213) (lf 16107044908) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 1022405085873045518) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506477) (lf 91269397528596) (lf 3506477) (lf 3506477))) (node (node (lf 55528357437477) (lf 954876376337989660) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124497688531386436) (lf 1135002771931463726) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1663147) (lf 1022420480512458788) (lf 1663147) (lf 1663147)) (node (lf 3490145) (lf 990879889286758426) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646727) (lf 138546786844677) (lf 103365233573926) (lf 1646727)) (node (lf 26941189365801) (lf 123151745204254) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 126457528238156) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 990873291277369356) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715085) (lf 1135023662652096517) (lf 127557845188696) (lf 10805715085)) (node (lf 103916399648923) (lf 1135033558256893982) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025162959) (lf 15301804132) (lf 123710025162959) (lf 123710025162959)) (node (lf 1148555360443678942) (lf 6125039686479826386958) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10403070090) (lf 116553870049308) (lf 10403070090) (lf 10403070090)) (node (lf 1630279) (lf 1144052852273938476) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 1022425976996937748) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506491) (lf 118757188632596) (lf 3506491) (lf 3506491))) (node (node (lf 1035923583082487942) (lf 116556286296092) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12322920481182758551566) (lf 13825065014) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980484325) (lf 124806381568048) (lf 16980484325) (lf 16980484325)) (node (lf 3359083) (lf 120956614328346) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 96767761055776) (lf 155659)) (node (lf 12416589993) (lf 1144037459110920220) (lf 12416589993) (lf 12416589993)) (node (lf 53331750395977) (lf 1135030259721961526) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911055) (lf 16846143550) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 1080959577006932014) (lf 103366441533496) (lf 13624254603)) (node (lf 1466531) (lf 1008918473160097822) (lf 1466531) (lf 1466531)) (node (lf 135804653068487) (lf 139651802185806) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 87970325725196) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980732527781374738436) (lf 17046741118) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823216705583) (lf 918836583665713196) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961569) (lf 9298240002412830916708) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293455) (lf 103363622961166) (lf 3293455) (lf 3293455))) (node (node (lf 34636831121423) (lf 123151745204252) (lf 34636831121423) (lf 34636831121423)) (node (lf 7047028807) (lf 113261375242286) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388489) (lf 1022405086678351898) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490125) (lf 747680005676646422) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335443) (lf 3473791) (lf 891800692518862880) (lf 1335443)) (node (lf 26941055082509) (lf 3624239134) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 116560715481146) (lf 14430134467) (lf 14430134467)) (node (lf 132507124957360) (lf 811088) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 112159850864772) (lf 138546787041287) (lf 118759872987196) (lf 112159850864772)) (node (lf 846777896962130068) (lf 1035944469373550622) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 66526963769417) (lf 8855464092651374805076) (lf 66526963769417) (lf 66526963769417)) (node (lf 1040507) (lf 122055186432012) (lf 1040507) (lf 1040507))) (node (node (lf 117657945956486) (lf 1144039658738401380) (lf 117657945956486) (lf 117657945956486)) (node (lf 103366442483872) (lf 1135020364117164076) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598678076773038304280644) (lf 1022407284762116108) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211553) (lf 82473304375316) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164884619280) (lf 1135009369000722460) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5302214667) (lf 8855446057362144362542) (lf 5302214667) (lf 5302214667)) (node (lf 1941731) (lf 1022420480244023328) (lf 1941731) (lf 1941731)) (node (lf 3473751) (lf 10066984982) (lf 3473751) (lf 3473751)))) (node (node (node (lf 581639) (lf 125351036682247) (lf 103365099356196) (lf 581639)) (node (lf 97318524510351) (lf 11677319198) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510599237781) (lf 9371954898024021098554) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056439) (lf 15571116136) (lf 2056439) (lf 2056439))) (node (node (lf 2214731791) (lf 1026932874152804428) (lf 118760544075846) (lf 2214731791)) (node (lf 66524279136281) (lf 17046683678) (lf 66524279136281) (lf 66524279136281)) (node (lf 1008925627905540248) (lf 1035945570093285462) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9335178535360133824700) (lf 675618013592076302) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14563877015) (lf 245788) (lf 14563877015) (lf 14563877015)) (node (lf 97926681115941660810297348) (lf 1035951066443415596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777095) (lf 124804099866638) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506479) (lf 990893083023835156) (lf 3506479) (lf 3506479))) (node (node (lf 15369281699) (lf 1026933971449659420) (lf 15369281699) (lf 15369281699)) (node (lf 130306960629957) (lf 954865381221548086) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389533805) (lf 124809469263908) (lf 8389533805) (lf 8389533805)) (node (lf 3424613) (lf 747682204699901978) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646725) (lf 102263507337260) (lf 122060555993126) (lf 1646725)) (node (lf 62125695672361) (lf 138546787041310) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104419557713788998) (lf 139651667968076) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389566549) (lf 6124994649384040972300) (lf 8389566549) (lf 8389566549))) (node (node (lf 1543675923) (lf 1008923973335646294) (lf 1543675923) (lf 1543675923)) (node (lf 1126003273486385306) (lf 138546787581982) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1144037465621446862) (lf 15436021862) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3547567) (lf 7969714093854136991758) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 125351036813340) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217785703672605851654) (lf 963865983540707374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 1044959918052671508) (lf 62129454243913) (lf 62129454243913)) (node (lf 3547567) (lf 127553281785876) (lf 3547567) (lf 3547567))) (node (node (lf 3288670247) (lf 1026938369496236060) (lf 3288670247) (lf 3288670247)) (node (lf 122609439694991) (lf 1135023662652096566) (lf 122609439694991) (lf 122609439694991)) (node (lf 1957999) (lf 16845766704) (lf 1957999) (lf 1957999)) (node (lf 3539307) (lf 107762474844186) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 101165807632416) (lf 548883)) (node (lf 3959791659) (lf 1135032458745249820) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192721) (lf 1144039658134208566) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 124807723745348) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 102263507337270) (lf 1044956072177893432) (lf 11476885643)) (node (lf 12685090995) (lf 1144026463994478622) (lf 12685090995) (lf 12685090995)) (node (lf 9076798002144061571270) (lf 9298239990318203011150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 792710505600253964) (lf 17114783959) (lf 17114783959))) (node (node (lf 14295441557) (lf 1035951068658057312) (lf 14295441557) (lf 14295441557)) (node (lf 69823216672799) (lf 12482723884) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709958062240) (lf 9372081021903331885156) (lf 123709958062240) (lf 123709958062240)) (node (lf 3227925) (lf 9529966606) (lf 3227925) (lf 3227925))) (node (node (lf 34636696838159) (lf 8053506076) (lf 34636696838159) (lf 34636696838159)) (node (lf 5973352521) (lf 9298113871936450363438) (lf 5973352521) (lf 5973352521)) (node (lf 1049465172316979368) (lf 84669039771674) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457359) (lf 792716001950433302) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1089541) (lf 8926461959) (lf 972865486348484640) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 117653515894814) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933972369477) (lf 8412679170193105797178) (lf 48933972369477) (lf 48933972369477)) (node (lf 958547) (lf 124809469689944) (lf 958547) (lf 958547))) (node (node (lf 81604190059559036492267526) (lf 12483338298) (lf 13288128574) (lf 81604190059559036492267526)) (node (lf 1098981675118133396) (lf 14362001438) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 103972048137830297584074776) (lf 9298194957620464107604) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056379) (lf 118756651761676) (lf 2056379) (lf 2056379))) (node (node (lf 2214797335) (lf 126451891093511) (lf 2214797335) (lf 2214797335)) (node (lf 5033746499) (lf 14362001452) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132901) (lf 124803965648908) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309861) (lf 84672327663636) (lf 3309861) (lf 3309861))) (node (node (lf 123156108083344) (lf 13690830876) (lf 123156108083344) (lf 123156108083344)) (node (lf 13758980235) (lf 1026916380605972526) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 124809335013408) (lf 1958115) (lf 1958115)) (node (lf 3227993) (lf 14765178902) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1630343) (lf 3624124421) (lf 127554355527716) (lf 1630343)) (node (lf 131403384938639) (lf 95665565057054) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206597) (lf 9298194943326812946490) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056419) (lf 639588118269378572) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 1135020364117164039) (lf 127556637229126) (lf 3288473613)) (node (lf 1515673) (lf 1144037459110920222) (lf 1515673) (lf 1515673)) (node (lf 139103322218701) (lf 9372081014206750490710) (lf 139103322218701) (lf 139103322218701)) (node (lf 1720444884832141374) (lf 82472901722126) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12416458905) (lf 131948911771676) (lf 12416458905) (lf 12416458905)) (node (lf 125907840344261) (lf 1035953265466703916) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 16845488142) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473719) (lf 8560136008302017871892) (lf 3473719) (lf 3473719))) (node (node (lf 30239724216359) (lf 1135020364117164060) (lf 30239724216359) (lf 30239724216359)) (node (lf 990904631520952460) (lf 1026922976333217846) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315693645) (lf 1022418281623388198) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 990893083426488346) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384601) (lf 123154228576300) (lf 101166881374256) (lf 1384601)) (node (lf 11216124826914660876304) (lf 954865381221548062) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12618104419007622332438) (lf 1035940072535146572) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2072821) (lf 6936669403027247153164) (lf 2072821) (lf 2072821))) (node (node (lf 10403094675) (lf 1080981567373705302) (lf 10403094675) (lf 10403094675)) (node (lf 33539064438813) (lf 963865983540641836) (lf 33539064438813) (lf 33539064438813)) (node (lf 1144037465621446862) (lf 138554572243056) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3227913) (lf 87970459942926) (lf 3227913) (lf 3227913))) (node (node (lf 33537051025429) (lf 138546786959388) (lf 33537051025429) (lf 33537051025429)) (node (lf 127008023060679) (lf 1035923578652377134) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 1022405086409916438) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260741) (lf 990876590483390486) (lf 3260741) (lf 3260741))) (node (node (lf 3825541157) (lf 15033171996) (lf 3825541157) (lf 3825541157)) (node (lf 1071978770998051014) (lf 117655797940278) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584210991) (lf 1022435875017654328) (lf 7584210991) (lf 7584210991)) (node (lf 3441009) (lf 118757591285786) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 120957016981536) (lf 1204357)) (node (lf 12550791339) (lf 1135033558256893980) (lf 12550791339) (lf 12550791339)) (node (lf 101553901350691461164236816) (lf 1144052852273938486) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992464) (lf 1022435875957178438) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 24740957888523) (lf 1089590) (lf 122058407657532) (lf 24740957888523)) (node (lf 12685041813) (lf 1026933971449659422) (lf 12685041813) (lf 12685041813)) (node (lf 1777753) (lf 123159530176596) (lf 1777753) (lf 1777753)) (node (lf 66528305946681) (lf 101164465455116) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 47832447049751) (lf 1080989263820882020) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685090977) (lf 1135009369000722476) (lf 12685090977) (lf 12685090977)) (node (lf 811075) (lf 1144040757646000230) (lf 811075) (lf 811075)) (node (lf 3211543) (lf 9530114062) (lf 3211543) (lf 3211543))) (node (node (lf 18144022470681) (lf 927843783054671900) (lf 18144022470681) (lf 18144022470681)) (node (lf 14564270279) (lf 9371909855430677545006) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 138003608715290) (lf 893027) (lf 893027)) (node (lf 3260753) (lf 999902481436082198) (lf 3260753) (lf 3260753)))) (node (node (node (lf 565253) (lf 102263507337244) (lf 122060555943968) (lf 565253)) (node (lf 26941189316623) (lf 8053424158) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308434414017740820) (lf 123157785346106) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974899) (lf 16846094424) (lf 974899) (lf 974899))) (node (node (lf 113811198697611) (lf 102263507845178) (lf 14899970110) (lf 113811198697611)) (node (lf 34638441930791) (lf 1135024762163740702) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441764505) (lf 125358687682646) (lf 119311441764505) (lf 119311441764505)) (node (lf 1711436586065756220) (lf 127552744914956) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3825410069) (lf 2953035804) (lf 3825410069) (lf 3825410069)) (node (lf 14161600707) (lf 117655797940268) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 15234859020) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309863) (lf 990879888884105236) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 1080976068271767580) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 9298194936729743179822) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859787) (lf 15235022880) (lf 1859787) (lf 1859787)) (node (lf 3375457) (lf 6493974574551758274586) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1106053) (lf 117653515780103) (lf 990893084231794726) (lf 1106053)) (node (lf 1071953480082866318) (lf 113254932594718) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 9003002018649834406036) (lf 9372080998813587701818) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 1026937272199315540) (lf 15570108496) (lf 5436219409)) (node (lf 94905178124558541550665754) (lf 1135032458745249822) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553499295956) (lf 138553498501216) (lf 138553499295956) (lf 138553499295956)) (node (lf 1148555360443678942) (lf 990876589946519566) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1269787) (lf 3624239132) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 1144040757645852716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 1022407285298987028) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359035) (lf 9932619796) (lf 3359035) (lf 3359035))) (node (node (lf 127005338427555) (lf 1008922871206674460) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695823) (lf 1144016568389681206) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 124805710479398) (lf 7315497005) (lf 7315497005)) (node (lf 3539303) (lf 999902481704517658) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1138699) (lf 95666437537838) (lf 107763951239216) (lf 1138699)) (node (lf 16174686377) (lf 1026922976333217822) (lf 16174686377) (lf 16174686377)) (node (lf 135804653084887) (lf 1144026463994839116) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 84671790792716) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1144031961552699399) (lf 12013723795) (lf 12013723795)) (node (lf 1548475) (lf 102258474139692) (lf 1548475) (lf 1548475)) (node (lf 193520556769360) (lf 139654889193596) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195149) (lf 990883187016384526) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477261) (lf 11677319196) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486430125394151096454) (lf 7527109347266800336942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 1022425977131155478) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211591) (lf 6125039690877872898070) (lf 3211591) (lf 3211591))) (node (node (lf 7046897705) (lf 983068) (lf 7046897705) (lf 7046897705)) (node (lf 1071978770998018190) (lf 15301640246) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8523735119) (lf 1022424880169648188) (lf 8523735119) (lf 8523735119)) (node (lf 3359091) (lf 14899429402) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 8560036935707285307424) (lf 155655)) (node (lf 11879653541) (lf 1080987063388209180) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192783) (lf 17046683702) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 12617277500) (lf 16175194319) (lf 16175194319))) (node (node (lf 9597722763) (lf 1026916381478387758) (lf 14765391920) (lf 9597722763)) (node (lf 3691405347) (lf 1144016568389681182) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631495) (lf 131955220676686) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800679) (lf 990879888347234316) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 16912449541) (lf 1220629) (lf 1220629)) (node (lf 34638576148511) (lf 125351036895276) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025212121) (lf 1035953266674679908) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211535) (lf 101164599672846) (lf 3211535) (lf 3211535))) (node (node (lf 34636831121435) (lf 116553870131228) (lf 34636831121435) (lf 34636831121435)) (node (lf 4899528773) (lf 9371783754641110941742) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404901) (lf 1044959918186889238) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375437) (lf 999887088273063958) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1204363) (lf 3383707) (lf 7969876233336327274528) (lf 1204363)) (node (lf 24741897609229) (lf 139646433427484) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 113262180548666) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587504) (lf 15235514448) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 79174300680324) (lf 8926462006) (lf 12617121852) (lf 79174300680324)) (node (lf 16443187365) (lf 1144027563506122782) (lf 16443187365) (lf 16443187365)) (node (lf 66526963769429) (lf 138552693194836) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643491687329514818043960) (lf 103363488743436) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 83573018345606) (lf 125352379449351) (lf 83573018345606) (lf 83573018345606)) (node (lf 12617973920) (lf 1135019264605519916) (lf 12617973920) (lf 12617973920)) (node (lf 1859747) (lf 1022399588180606988) (lf 1859747) (lf 1859747)) (node (lf 3490077) (lf 127552879132686) (lf 3490077) (lf 3490077))) (node (node (lf 53328528777233) (lf 1026922976333217820) (lf 53328528777233) (lf 53328528777233)) (node (lf 1044953874296258756) (lf 11677925422) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 614443) (lf 1022408385615937568) (lf 614443) (lf 614443)) (node (lf 3359063) (lf 8560181045397803286550) (lf 3359063) (lf 3359063)))) (node (node (node (lf 122887) (lf 229383) (lf 8560036937906308562980) (lf 122887)) (node (lf 91277957943850287122137102) (lf 927837185984806942) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785941) (lf 138550948364346) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007267) (lf 127558584352872) (lf 2007267) (lf 2007267))) (node (node (lf 927837190347636870) (lf 13691297868) (lf 14765555780) (lf 927837190347636870)) (node (lf 93696104730988573316399126) (lf 16107044894) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008925627905638600) (lf 139652339056726) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1139548161054703804) (lf 5903633721598635327502) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268893333) (lf 113254932398108) (lf 10268893333) (lf 10268893333)) (node (lf 55531042086981) (lf 983084) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 1022413881966198798) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359023) (lf 990888684977258516) (lf 3359023) (lf 3359023))) (node (node (lf 10773096719422698307588) (lf 963883575726948380) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12249124497688531386380) (lf 9372080992216517935150) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9224444023323630321834) (lf 1022424878559035428) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3514795) (lf 999887088541499418) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187973) (lf 138546786844679) (lf 120957419634726) (lf 1187973)) (node (lf 62125695688749) (lf 125351036895262) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106587207) (lf 131955086458956) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131109) (lf 999880490532110348) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456909) (lf 1135023663256404052) (lf 1818844) (lf 11879456909)) (node (lf 103916399583387) (lf 1144040757645852702) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202833862871) (lf 138553766936676) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162371) (lf 6493974567954688507918) (lf 3162371) (lf 3162371))) (node (node (lf 12483518610) (lf 117653515894812) (lf 12483518610) (lf 12483518610)) (node (lf 56630151028807) (lf 837765192095285294) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 124804502519828) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522875) (lf 122060555845652) (lf 3522875) (lf 3522875))) (node (node (lf 1035923583015338118) (lf 1135023662652096540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920481182758518798) (lf 1135020364117164086) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 15906676941) (lf 1022435874480783408) (lf 15906676941) (lf 15906676941)) (node (lf 3391851) (lf 122056125956122) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286731) (lf 3473785) (lf 7969822190140798730272) (lf 286731)) (node (lf 15637815465) (lf 1035953265466703900) (lf 15637815465) (lf 15637815465)) (node (lf 62127843418185) (lf 1144037459110920246) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911023) (lf 811070) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403045515) (lf 1080959575597105159) (lf 12348538936) (lf 10403045515)) (node (lf 1466515) (lf 1080976068271767582) (lf 1466515) (lf 1466515)) (node (lf 122609976533143) (lf 8855446074954330406990) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 90169349013516) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981044251920580612) (lf 17046683655) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216705567) (lf 927843783054671916) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709958095064) (lf 9372026978707803340900) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326223) (lf 972855590743687182) (lf 3326223) (lf 3326223))) (node (node (lf 17044242358287) (lf 125351036895260) (lf 17044242358287) (lf 17044242358287)) (node (lf 5436416069) (lf 9298086850338686091310) (lf 5436416069) (lf 5436416069)) (node (lf 132506789388457) (lf 1022418280818081818) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359055) (lf 7305658333195195957270) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597587) (lf 3506559) (lf 7969885240535582031904) (lf 1597587)) (node (lf 33538393350157) (lf 102258474057758) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 954865383637680186) (lf 14430134419) (lf 14430134419)) (node (lf 132506990739632) (lf 1859664) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1171471) (lf 139646903238710) (lf 14765490236) (lf 1171471)) (node (lf 1098981675520901284) (lf 1080980466318344222) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 66526963769369) (lf 1026937271326900308) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007675) (lf 9395748876) (lf 1007675) (lf 1007675))) (node (node (lf 117657878806662) (lf 1080990363332509798) (lf 117657878806662) (lf 117657878806662)) (node (lf 1597507) (lf 1144027563506122796) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 1022418279878557708) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 5903651739295679725588) (lf 3244321) (lf 3244321))) (node (node (lf 10625756950164750401552) (lf 1144016568389681180) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12175202411205714526218) (lf 9298167915131978907694) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2056429) (lf 1022425977802244128) (lf 2056429) (lf 2056429)) (node (lf 3490135) (lf 990910675344359446) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1171591) (lf 8926461980) (lf 11006509092) (lf 1171591)) (node (lf 97318524477583) (lf 1008901980485435422) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704738771141) (lf 8855464078357723643962) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023651) (lf 5534662810227242549260) (lf 2023651) (lf 2023651))) (node (node (lf 3288473615) (lf 1080976069681348684) (lf 122060556255302) (lf 3288473615)) (node (lf 1405154423445192728) (lf 1026943867054456862) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1008925627771322520) (lf 9298194958719975735382) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 2089087) (lf 7969669057857863204878) (lf 2089087) (lf 2089087))) (node (node (lf 10805780629) (lf 123151745007644) (lf 10805780629) (lf 10805780629)) (node (lf 117111747289283) (lf 1080987063388209196) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 1022435872199081998) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522863) (lf 101165002326036) (lf 3522863) (lf 3522863))) (node (node (lf 15369314469) (lf 1035941170838618140) (lf 15369314469) (lf 15369314469)) (node (lf 121509793800333) (lf 963872580610506806) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 1044959919126413348) (lf 7584194637) (lf 7584194637)) (node (lf 3457381) (lf 8560036932408750424090) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1253521) (lf 112159112134700) (lf 14765309990) (lf 1253521)) (node (lf 62125695672337) (lf 139646432886814) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104419557713788950) (lf 8486529206778466173004) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7852564565) (lf 675616914080448524) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812111379) (lf 1026938369496236039) (lf 1812111379) (lf 1812111379)) (node (lf 9224218816401005428890) (lf 139646433427486) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123160269340878) (lf 138553901154406) (lf 123160269340878) (lf 123160269340878)) (node (lf 3383707) (lf 990879888481452046) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 126450682658844) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821732469624815622) (lf 11677384750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 15234924564) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178821) (lf 6125012669280108625942) (lf 3178821) (lf 3178821))) (node (node (lf 3825541159) (lf 1035945568885194780) (lf 3825541159) (lf 3825541159)) (node (lf 131406606491847) (lf 14362001462) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584211047) (lf 1022424879901212728) (lf 7584211047) (lf 7584211047)) (node (lf 3285391) (lf 120956614475802) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 3375485) (lf 990895282852429856) (lf 548899)) (node (lf 3959808043) (lf 1144039658134208540) (lf 3959808043) (lf 3959808043)) (node (lf 101553310987325458780586000) (lf 1144040757645852726) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 1044959921273897028) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 113254932594695) (lf 14765457464) (lf 13624369291)) (node (lf 12416606373) (lf 963883575726948382) (lf 12416606373) (lf 12416606373)) (node (lf 9076798002144061571222) (lf 9372026966613175435342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 990888684440387596) (lf 16577781975) (lf 16577781975))) (node (node (lf 954846693886673028) (lf 1135030260326170720) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216607263) (lf 1008908577555300396) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709823844512) (lf 9298240003512342544486) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277077) (lf 107761669537806) (lf 3277077) (lf 3277077))) (node (node (lf 10551816850933027127310) (lf 138546787041308) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 7047094345) (lf 117659421818926) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110232232) (lf 124804905173018) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490127) (lf 96767089967126) (lf 3490127) (lf 3490127)))) (node (node (node (lf 106501) (lf 9059942428) (lf 120957017128992) (lf 106501)) (node (lf 1433647) (lf 360478) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 8855401027962940342330) (lf 48933972254741) (lf 48933972254741)) (node (lf 958515) (lf 1044959922616074328) (lf 958515) (lf 958515))) (node (node (lf 81605370651179753903570950) (lf 1008908580038639674) (lf 655422) (lf 81605370651179753903570950)) (node (lf 1098981675520786580) (lf 1035945568885194782) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 103972048137830297449857048) (lf 1080980466855444564) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2072701) (lf 1044956069225103372) (lf 2072701) (lf 2072701))) (node (node (lf 3825410071) (lf 1144040757645852679) (lf 3825410071) (lf 3825410071)) (node (lf 13356277955) (lf 1026938369496236076) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1022435872064864268) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326245) (lf 6789122476433113088020) (lf 3326245) (lf 3326245))) (node (node (lf 2617548835) (lf 1008918473160097820) (lf 2617548835) (lf 2617548835)) (node (lf 13893198019) (lf 9371972905825460846638) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 138003608764448) (lf 2056431) (lf 2056431)) (node (lf 3277145) (lf 1044957169407819798) (lf 3277145) (lf 3277145)))) (node (node (node (lf 204807) (lf 3624124423) (lf 990888686185218086) (lf 204807)) (node (lf 792729753094504590) (lf 1135002771930857502) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 121510330671253) (lf 9298239979323086733370) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056403) (lf 7969633027961332547596) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 1144027563506122759) (lf 14496235600) (lf 5435957261)) (node (lf 1531963) (lf 1035953265466703902) (lf 1531963) (lf 1531963)) (node (lf 139103053717709) (lf 125359358771296) (lf 139103053717709) (lf 139103053717709)) (node (lf 1720444884832075838) (lf 6125012664882062114830) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14563942553) (lf 8053309468) (lf 14563942553) (lf 14563942553)) (node (lf 125908377215173) (lf 1080989262411497516) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805189808295) (lf 1022399588717477908) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522871) (lf 103364025614356) (lf 3522871) (lf 3522871))) (node (node (lf 30239724199971) (lf 1144027563506122780) (lf 30239724199971) (lf 30239724199971)) (node (lf 1062962225558880396) (lf 1080966172666970166) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693613) (lf 1022420480646676518) (lf 7315693613) (lf 7315693613)) (node (lf 3424615) (lf 101165404979226) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646745) (lf 125353251864620) (lf 103365904662576) (lf 1646745)) (node (lf 11879702697) (lf 963872580610506782) (lf 11879702697) (lf 11879702697)) (node (lf 122610110882003) (lf 9298194953222417596492) (lf 122610110882003) (lf 122610110882003)) (node (lf 16443547861) (lf 693631312589963276) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013707411) (lf 117655797940229) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860077) (lf 11677319212) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652943757518) (lf 139654083887216) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260681) (lf 90169483231246) (lf 3260681) (lf 3260681))) (node (node (lf 33537051025421) (lf 139646432804892) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023044291) (lf 95665565122606) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227529) (lf 1022408384944848918) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293509) (lf 999883789738131478) (lf 3293509) (lf 3293509))) (node (node (lf 7046766629) (lf 15301640220) (lf 7046766629) (lf 7046766629)) (node (lf 999912930287337614) (lf 1135024762163740726) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8523735143) (lf 1044959920468590648) (lf 8523735143) (lf 8523735143)) (node (lf 3457393) (lf 122060555894810) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 122056528609312) (lf 1335429)) (node (lf 11745452171) (lf 131949449314332) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 112162668904506) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 124809469542470) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 42334217805837) (lf 123154228576310) (lf 12616974396) (lf 42334217805837)) (node (lf 12013838485) (lf 1035941170838618142) (lf 12013838485) (lf 12013838485)) (node (lf 53332287348821) (lf 125358553464916) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 846753701128798220) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84022336846697872777953286) (lf 1080989262411497479) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685025441) (lf 1144016568389681196) (lf 12685025441) (lf 12685025441)) (node (lf 811043) (lf 9372081023002843512934) (lf 811043) (lf 811043)) (node (lf 3227927) (lf 118756785979406) (lf 3227927) (lf 3227927))) (node (node (lf 18144022470673) (lf 954865381221548060) (lf 18144022470673) (lf 18144022470673)) (node (lf 15638012103) (lf 123156980039726) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 1044959918455324698) (lf 893003) (lf 893003)) (node (lf 3342673) (lf 103364159832086) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1155205) (lf 112159112134684) (lf 1044956070567280672) (lf 1155205)) (node (lf 34637904994319) (lf 138546786959390) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308436063486509076) (lf 125356808634426) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 679987) (lf 127558584336488) (lf 679987) (lf 679987))) (node (node (lf 783705509597364358) (lf 1135009369605242938) (lf 1802302) (lf 783705509597364358)) (node (lf 34638441930775) (lf 1144031961552699422) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709622509769) (lf 126458199326806) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436586065690684) (lf 7969660050658608447502) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5972893717) (lf 95660598870044) (lf 5972893717) (lf 5972893717)) (node (lf 8338874188302428700867) (lf 1135024762163740716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 1022398488803180558) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375405) (lf 999887088138846228) (lf 3375405) (lf 3375405))) (node (node (lf 11476983971) (lf 112158239719452) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 9371981913024715604014) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859755) (lf 16845635616) (lf 1859755) (lf 1859755)) (node (lf 3408225) (lf 6936696432321592819738) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1187975) (lf 245765) (lf 101166210285606) (lf 1187975)) (node (lf 1071953480082833550) (lf 116553870131230) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9002984002601856041108) (lf 116561923440716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1728691) (lf 5903624713299868942348) (lf 1728691) (lf 1728691))) (node (node (lf 9731956877) (lf 1026937269984591879) (lf 122060556402776) (lf 9731956877)) (node (lf 94905178124558541550600218) (lf 1144039658134208542) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553499295948) (lf 139653010145376) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204511772910) (lf 999883789201260558) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 32437673631771) (lf 102258474057756) (lf 32437673631771) (lf 32437673631771)) (node (lf 8412670170696942895236) (lf 1135039055815114796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076843046387410583718) (lf 1022413882368851988) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391803) (lf 108861583835156) (lf 3391803) (lf 3391803))) (node (node (lf 783718705347707014) (lf 1026937269984591900) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535523139655) (lf 13690830902) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177957) (lf 1044959919260631078) (lf 16175177957) (lf 16175177957)) (node (lf 3178857) (lf 8560136011600552755226) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1006739467) (lf 837765197128482862) (lf 108863462883376) (lf 1006739467)) (node (lf 16174686353) (lf 1035930175722176542) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881943) (lf 9372081008709192351820) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523817079) (lf 6493974566855176880140) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 15033475168) (lf 14161207443) (lf 14161207443)) (node (lf 16980091067) (lf 112155286749228) (lf 16980091067) (lf 16980091067)) (node (lf 193520556769312) (lf 8486529217773582450784) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244301) (lf 91268994875406) (lf 3244301) (lf 3244301))) (node (node (lf 33537050976269) (lf 1008901980485435420) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 102266258800686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 124804636737558) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227975) (lf 6493974572352735019030) (lf 3227975) (lf 3227975))) (node (node (lf 11342766245) (lf 16912449564) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092016033906830) (lf 15435874358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735087) (lf 1022425979681292348) (lf 8523735087) (lf 8523735087)) (node (lf 3391859) (lf 127553684439066) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p29844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd6a1b0c04506c10d7e022835e86c701141b142e98d6a0ba2175c6b505d50bb635a82ec85df1ad417745418a421502365c6b10d951b1635886c4a3f71aac8fe516f8d5647ea747c05322dd1b9e117822b1d1d00663738018a41b02fc048920b8126171a904d0730c3641aa903d08b210a1a7c83a52058cc2041404c52038b7e088c1108661085b10b42178032a403406c85384fb215902662df85bd013245928ffc093018147f63578c46a28317fc05986d9228209228fdc6ad19f947e678a823d20d147de2ff85f7177947d6213845ea03b3aac7ac8179203947ce0b681791cf147c63038f8587620fea777cfc51f0a063c77751ef804600940b246c18d561b028f6d0ed0f9147ae1868305115d47a64358869060a21b28cfc51b0bf61a3c8f44825861a209240cd19f103147a60ec8546904b17fc3aec6ab10491bbe377875c8e931d2412151e78cd6174c35dc6ab0d751d0e3fc8742a3cb05cc6c646bd8d561af28f1cf411d1a05cc7e451438c0e18aa7dfc6030c4d209635d914310491e563fc87949d03478474081731f7d47860b681791ce91b06360875c88f311e433051df8d5e085c18282daa3bb16ec31551db8e961d8a8ecc4e50a29475e0f58ddea393472402d51d58c0e18928e9c6050dbd4746301855a8faf182413d86268f271f5c40687928f9f1fe43e746f5900a1bd402d51cf883624b6496805aa39b1f34406881ca3971ec438dc8130e351ffe40d87ff0c8147068e0871e8e27205438951c9a3761bca8e3c72f035d1c363a987bb0e1947160768120a277053409346fda2761bf28e1c313170946d65ed91b51839200640688010c811ed640287b48e0b204c38251c1900a1cba8dfc305183946f6346846d229215128ddc8150df946e60ab80e900f546de18491b5861a2de28d9c7a1087546c625b86f780b61bdc3db492d925a1bd28d7c7b5125b20143cd4733900a1cca494c929125a01ea8d6c15900f505a613d832a82cf05a4013816688c709fc13e807a88b7116c3248462a3570cf419b8458a23b1acc88e51a98d661a4c30586dea34f1abc18487c4858f1a44163518ba3161b7a3d5c80d0f551d6e2f984030b521d6c1f147978f8e1e5a8d2c76d0ecd1f663fc87d8a28f1abc1849146a3471abc142830705b52096412875d0da71ab4369863d05b5468688d8816a33f206c3df478f904e1e3a8a5c51b2295467634385f70da1466e07180c0858f0474163519986d215128cbc08f02c91b1e2f086c6a22b177404f9114a32b0bec84d5193874601ea8c8c5630c49463e39887e78dee016a3c8c20b0b2d1d6e3f3881b0f211cfe3dd875a8dc71ad437146ef8dde1cfa8c6c5e30c49462e32982e8a31317c436851878c1218aa3f4c7e90b511b7630286dca30b1a5436e46e98dd220628c1c35907a545de8bb87aa8daf1ab436b518180e601dc0da517f8c0a1b8a3e2c68b0da91bae37587c4a2fb03ec0b2515d81f604ba8a8c5f122b913262ed9150898f131c03b84c8885310a4215803285e31ad41784f8d823a0c440ec8f8ca2f71ad434a86e0a2f317fc356868b06261b4a8bbc80d10550ee61dc83b7006545d635686870bee1b4a2a4c51b0a9145ce291860d06f21a5c2b05171840a07fc29e516f8a46149c0f047e58dde1f942d4516d898a01ea1d9c3b5076600ca8b5c02f02c945a62b28546a2cf453c41551658a4a149c01951638d121b423c5c7f90f1545862e8840322bf0ea404f83c6a2bb1a2c368515b8c3e456640c881b0fe5455e87687f08e8f17448a6861f0e8e209c3f851558be2454e35686d2a2a31afc40b86ef104a1b423a7d14310491bb6376874e8e931d248a7c80d0fad453610982670485452e1b48548a2931f643fc87aca28f0a1416d5145884211b2368c6ad0da1450e41388168e971fe43a551418e961fe44164129818e0314013806f025144fe0ef860f03c51bde3f786f6856f0cdc1be425180a6153c12881e0855b0ab432582b6a27b1c4c89dc8150e5903de07c80f70cc144e614582e8a26f11dc23e8660a05f40b48178389206940b61c58395205944d6020815100f544ce2aa839f225544c60dd81d08677015419d83b106f5164e1f5859306fe0cdc1e9459387360f4a1f5c3eb0b2544be1d885c6a257014c895512d83f20b3a895c1e300620dfa894c48d090e1982893c055073e01ea892d0450c3640e2891c5230d661a4c33040a7807e029a890c1ff00a606ec0f1511f80a608040f2400180220014000805b06d61bc43bdc8130ef51b0637788170d81447630986dea2331ac42f286710d8d1b66356868b062a1b623b0c7610d82205c377875d0ffa0b6c2d286408ec316742d0864105b6200440687608fd71ab4187911922111e363c685a90dd61faa88dc8270eb9446688186d2a22f441c27e511588020ea41e3511388021402880c5dd2201444635a82ff0d8e16cc174510f8bd2136a886c28b056914ee290853aa2171c7c4028708a2131ab4187815f05ea085416f5107a1da1ef2364c6b10d91441629083590a81440e414875f90361d7a880c09f046943fe35886c6a1fb100427e50fb8746165a87cc5630d451e6638288130f3143de35685ff04261b4c87ac5a91052206c3f350f38cca176435d50f18d661b8a877c28505c143b641388248d9b19cc3664181813e06022c9c33b070516462c880790b25) (ReplayFast.packedGroup 6 0x180440d52e18ace33aa96fc22305d94b7610e9294a5b7085417b91a2a5b302cc3008244a5af04bc8ae80fd05d54b5637d8816a447488c563518fa31e06a2969c1d920d14b463329226a447300426e84df13f6488c6218167060e4b3e0af8feaa4470bf4960922285bb0a1416e52cd829a04b2965c311060e2e0a964c0e507ad4b1e1d884eea58b080c0f252c380e201d40da47ef8b5616cc3f752c18c86192c36f85bb05d14afe309821d0fdd488e8d49295051616ec110822305d61b7c0b2865101ea0ad415882d303a20d64911845f074a165a95ec07306b94aee33b835ca573109c22e50cf88d6433a408c6eb10214ade0af82dca56b0a2c15852b38292049a958c7130de54abe03784cea55b179c1af52ab884210e2954d10709fd4a9e14586609033206427f4419925a1062952c82925471ba435c52a18ba619ac35c529f8122031a94ec2212537088c21452998116029a94bc37907e91ef63de84fea52b0bf489c52938d26182c3725177a2ee11ba3dec7bf0f7a1ba487686b90b361b42948c36508d94a3e2b183650ab14a162ac855f0b56183c8b8928503bd4a362b1849d0d414a2e3a786baa513183c2ac52878f4a2082942c1bb0a794a0e19b837aa503489c2009217a42e208293fc6bb23420b7293ec15f05bd49ee3d78640a45f135491752798c161a4c1ce83a50ab149de30586930ac215641028598a4eb109c22c527383063e9205dc21f01760972938d03920660f8477a526f838249b610281dea4d719b491352698692499e3bc805aa4cb179433886c4a4c7199c296526190060fe292fc7f70d4249763d38806a4b740ec819846b1f15496635c86e90f51495e2f383550a7548d62f29234a4ab023c05f52538dd22022928c0fb249f052c093524d8cce159c351524b8422165a924c25d04be086c0f15247843a0ba2922c08f018d488e2f392228ea71be43a98272a487159c8ccc5d52331490640a90eaa47f134428b523d8bb61aea91dc5e50a75048e09192398e361bc291bc6770a7548d6338853aa46713441ac8427097219dc22c51838762179c2689182a463179c8c1522f8bd21b12916c08f233548ae04780c084f309e413b807aa453184c8784181834206023e8c4390f4a1f42913c5d90d7148962f3867724470d6429d52218d2a447216fc21705f21aec8d082dea43f17a487f521d8c22461290dc5e909ae1b1290cc47b0999485e37584fca42b184427486e4a427135c1af520d9ffa060c7dc51e19dea062c76a51c583360caa8dec669094e1a8213ac6f90ea609d28ccc3470a59462e25186a0a29b083c2cb51418312410a877c6110dc9209e07180c49037084c3f143f78b720fda40ad0990d3e438a409c33706fd203622484ca90170064378480589421a823adc3a90eb51d8635587609007013c90647fd8a3646f2264c6ab09911d1e13387468ff30c448a047f78d1a46623f7c6b32315164e02a85928fdb05ec8f047e9809247123e9c5f5229904a602881288f8b1ab43e242df8d5e0b7a296c5190a59042e01c810a8a8b146c2a241c9807607220e5c03b0395071e01d81c6869700f41a54349807a0d221a6c03d0699028e01b80a2814300dc05041238092048a090c049024104960248124823f012408f410f8072043a05ac047016902de02380b68173011c05c41db8096076a088c0390221043601c810c8f971abc877436d809a0db21b7c04d06dd0dae026836a86e301341b846d58d5a1b522a3c51b0a8d1e2640d87888f8f206c3e546fb904e1bea3d3c8270fa51e7641387a68eeb1fbc3ba473b8fde1cea380c7ef0e011c2e3f7870a8f031fbc3ce477f8fde1e023b9c8050ee51ce640287388e3f201438f4715900a1c523b6c8050efd1d5e3b687568f5f1f1c3d747a58f8e1e92394c7c70e511c9e3e387268fc71fe43f447e18ff21fda3e6c80d10151e8e40687a28ed720343e643af8ed60eba3bcc76b0ef11eee3b587e28f731dac3dc479f8ed61e7a3c1c76b0f051e163dd87e08ed31eec3b447538f761d4a39ec7bb0e791cd63dd87348ee320543b8401990260062320c8030c811bee3fe86408b531fb42d443af8f0a0eba02dc6fb00b51be637c805a8de71bcc02d46f18de2016a3b3c7670eda20c48a951698bde146c8b442db8d5e0b6a171c6af05c50b7635782dc85c31abc17046b98d561ae235fc6ab0d7d43ce35590f28a5f146429745318a3214c28ffc04f23fd44ee028913aa3a71acc8e9519b809e466a8e8c52323a148462f19142a2ff1acc8bf46c78d621b1a36ec6b30db91b8e30986e2a30b1acc8c242518402094289fc053227d483e07380a68d9b1ac436651718a4245c215bc055056d4576028915ca2731ad489c43eb80aa0faa898c1ff226144ce1029132a3fb022405341df80a6077a0f0c05303c1078e02981e283cf014c0f3437f80aa0dfa1c1c05507050df602a837c86f701541bd438180aa0e02370c6b30dc11b7e35986de8dcb1acc37241e580a607920e8c04303a102ae01f80aa867f149419f41178082045a061c04f0185031e02780c68ac3148c2b0412b80a204aa097c051025d04b6028812c818b013c06240bf809e02fa060c04f018102a601f80a8815b00fc056412780a2049a29ec5210a7914fe290853e8abf148c2af455d8a4615722adc5230ab51566291855886bb01141ae435b808a)) (q (ReplayFast.packedGroup 6 0x1dc03a912aa827080c0f1541181e6051c095540f89f63c7290dc67324355036148822105d149b62b0926d0ab1502e2a0820b0a754f0633393c0a813039c1eb54078bc603941ec53b7894e19fc9db84fea80b038492a54038d16454aa00c69724054ffe291869726354ff622f83cf08b94c6e213931aa7f74a2c368462f88c618b631785ab0c591fde28d87f6a7f31a0c25193f78d72494c35053f58d2a1b829f9c379262e4fac24d8561227608149f8c02d03bd497e2f9851b0ad6497a9f7c14b02594fb63d38816a7d70de434b8494a38f1bd48e353e98aea1a82366c4d70d994f9e04482eca7cb0da47d451058cee44129dfd3bf0d414f8e350925d0a894f868a985a305b54f7e35193dd8f9a1fd29edc5870c0618928c2c60523094f6634f8438a7af4d1c8a953d586061b229e9c5f10b9e104430e53d18bd24c129d7c5f10cfe15d49d753cf8ce61b229d7d3af22a54a6e32f93a325360bba9e6c653055d4f2e2e686bea7774eec41653c9851644341578151022d4f1e3e387f2a6b74d6c41553c58aea14bc9e1d3bf0d454f062ba852ca77f1f1c40453bd85f21afa9ddc7e10c3d4ee62e686b8a76f441c36853b5a2ae1b429d9c41109f94ec61ac8460a4071ad490153afa2ae18729d6c66d0d7103fe07f80fd0cc14eae04380df014d005600a800d07c202dc1b587830e1d4ea63078258a74f10dc9d2c0ed021d0f6e2d585b907ad0f561ed85b107a90f2e1e883cb0b8d4e8e148822105dd4e860a78116a25f0d7c1ad85e7225d4e7e0698037009203b4379871327314e762d985c507b14e6e016802902d54e660bc810ca72f03bc0b6810ca72b177c2ca53938cf215021fec43706620d221fbc3f707f9438e27d90e28e070d243bc8702a723165c9c7c07509994e3603784cc8027047c00981daa7170e7c1c04f858c223e129c4c6430ca211729c3c5ab0b720f6238cc7790e314e160ab84cca707186c87553818aca0d2a8adc5cd22b54dfe1c686f4a6fb07d401d8049026e1f9a9bdc21126254de629b835ea6ef0404330537581da04320ffc1ff03bd4dce29b8598a6e303d408b536f81de05cc086536d811202a29b5c09502c94da603f80b7014246ec3835367821614c409053658d2a1b7a9b1c44d022d1d8e04380df01811b4e3f18763105a1b4a9b0d1532207440c16d515ba2b61ae21e4c3b907914d7e10481d0a6bb062409a934d01e21c2438f8120a32701148c943638a6e0d8a9adc7cd0d454d662108ca6a6af19ec214845ea6ab166c8a953538df6201a9a8d1cd0a594d3e06780cd20154d3604180b6a697036c0688ee6a6930e547154245842e0912409c39b10254d1e3e6882aa68b1a2c97e53438dae441c280534183b21fe299fc2fb1017176c35f41d783ae202a99ec74f0d7d4cee07280aca62b0524096475781c20312298c7130e390f2630685c6877b02240b242c581be02b2113c757077a0b1467b822709a6328c66084210d120bfc88c8ce30d5a0f2498793148793135463384d319460d1c2ea866f0a3220b441587cf0f462004298843d0506070c08386750569089e3ab83bd09aa319c2698ca3058a33dc35684e5190e17f41d48227105a1b64600422798ce0bfc88c8ce3068e175433785190f9e1e2c3f185310792089c5a243bd8eae0b1467b84f109e627ec66c81a105fe300418a868b19e60ef498ad2dd17490ef688c8ce30cce1464987882d105e1f3c37584ff0a02129c651867309ae43fc6338b450b56172487b83bd0a5a158c2b3931519d51d5e3ab8cf4a67317fc8a942c58fde0b12774c18f1dd14cde87f85b305dd49ee28d927aa66b087488e865305e14cce33286bca65f0bec997533188424bc2997c66d24794cb62dd86dea657127c27f53298e021c5a993c21d05e14c962ec86bea64703ec095532184264b6298fc5bb05e14c7633f92fca63719ec330531980de045a98bc60d262b1a5c1bc8558a6270e942cc5311862a1f12987c3170da94c2e18b930aa61b174c35c530b8bfe1b5a3f7c2ff25821fbc87f53098d022002983c0e903694c1633a9303860643fa980c5a10d754bfe2e985db16ad480e145920322710b9617286608ddb0ee42e345a981660ea412486ed0b514bf635c92fb8e9e1b523abc757158e27ec60092fb19ee0c5486052fb958e1ebc97d83110dc62e9297dc2fd21394be690182eea52f0ec43069296a5ef179c97ac6790a754bce0438032a59f184c37252238bb61ae23eec2fd0fb743c42dd91388eaf33d43ab82c5244630045638cf719820c54345811d19e6199436a882b10521eac37486b90bb2319c2688ca308424bba3abc2c5244630042728ac719ee33d4643875710521ba44fd87dd0bb2319c26887db19451f7667986650d711f6e33686bd0f5f0bec5a247578bfa1b62162d2230a12139c2748cf5180233041628c43158e0c1c4fd863582ce4b3a162c691158e047464391a919d617e41b492f30a921f543ed87dd0dd21ebc3ab84750c6a18fc21082c519460b24268832718ce0bcc2ec86baa5e746a467581d303b22e94309911d043a194c1308259245a0bc2978c11d25df128423752ed823a0da423a5223a4462b1a975c147024d488e67a9223180233dc18a87c510521ba467986650d724ba62ed8b44a2cf459c8cf468f8a361a3c40052e785160baa972c29103bd4b8e1838c589037) (ReplayFast.packedGroup 6 0x18541fc436387460d8aa75d4a7022d53a60a2869f096d002e01e87730dea002c1a454e781ce47f2a72c0e324a91e663cc841687ff16ec2e283fea9c746eca5d54e1a4ee164204ac097012a171aa6fc28d0065537623d84ee83ff06ec0ff54db8c0e0ec42f185c68eeb1dd41a454d98d2a474a953c6b5254d535e12694d581c6200aa69c3a9078952a6a3580f129514e36006811e84bf01cc9c6425784be16ec12b54d18a3617bc3f254cf85ee2692956d2ad07b1532e292852106bd065ea658196a99b038491554cb8e5220baa64c0e523f9531e34684a124bd53162f1820f23260f4a9fdc66527f54dd60999374a9874ffc08b54c1891e04aaa5fc7e70f6e12d29bbc0db238d040e0819376a97701fca5d54bd8b2244162f39104a977032c05054b9807a0e3c3f346fd8dfa0282a5bc39d00f552d6041946ea31f05bc01b80db026a463a680cd0119d552060709480a96701348e354b187e21d8aa57c78300b552b60409492a95750fc37f843301420eec1ad51c982e6020406b91c9292518261d28608a6af009c012801d005a4d5aa54d10b023d18260ab94608a9f153c0f086090b2d5066a0c81aea94f009c05347758eea12c2a52d1c10359528e0b99490a9430e8c1af549f873e0dfaa4ec3cf01515076a0e81a8a93744f40d4549981ca029aa4bc33707360d6aa4ac6132352504c12c549381ae0f0c050549181020282a47c38906d50b4609b81fd023e0b44a46c73f0e45522e03f80cb016d52261ce837aa90f1cb40d754858c2243c2a41c0f526c54dfe026937ea9030074012807aa8ff006c011807aa8fb03dc08b42a7854e0a5c330547b80de01cc2668427099d463e0248183231d0ce619c835ca8f301341989268a72f04ec9cb5477811602342e3546588fe5192a3ac039035e1cb439787130dea001c08654738a6e0d729bcc3a326f151c612080b4a8df0f8405b546d831e08f405a546b831e4d32a1fc039287d51a601c813f072a50faa33c07f0786028a9e7c4d3279d51960a69322a8c7109c24d5461807e039403d477d870e0cc41b583490ee21df2a1ec3f707620fd49c386152879487633286baa3ab13ac90e42538bbe4752126c24d04a6171aa2fc46b02415176077810aa6e70e8c9b9545b8a1206d2a2cc04b28af1be439f82cea8ab0fb48ff536382a64d8aa29c3f1245551463bf87e700060daaa27c1ab227a0432a26c39b07e24a0a72ec08301691fb63f68e5d02e23982a25c95b12860c3449f543ba87605f40b88d28a89311ac6c347c78f8e1f528b2c08f22c94d76066935ca88f366427d8d96a88b13ec6fa5443819a35324f0c65b0c8e0d0421b845f13c150ce2269434a3af356c09f8db2995715ac6554e17826603b408f4e159c2a385c1c78e2a9b9f50cc8eb8dcea883050c09d8d68a87f1f9c38b810c81bf037ca1ec087017d50ee6c8816f1a6150e60a9844d099d50de06e80cf1a99484e909835ca86b051c0798116a86707dc0f88dc0a86300f401d8dc69c2b0e5c1c98e14a85f50bc0bd81711ab150be6b1816d1b2150b6a1686f29413034c06d8d34940b2814504542d8e260442a15c457079e0d82a14c02300be02a2a13d41b022d37a671584fb1c6d374e6e98de903da377a6e9c1fb03e2374a714ce2909f638d2a12cd6909f6359a9d7cdb102da365a6abcd6508d6355a1e3c78b078d32ce3b28e4c9437172c9d747658a42148c50d47278e4e1d92657ccaf0aca32ca78cc121239612c250dca1b1e32508e2b58575141d508606587e6a83f1c1405a46fd8dfa06aaa0ec72b0e36047a502c5210a4628142b38a029a03159c2b58d009bdf37cc6f783c31a5d506e01380a8a82b04d40904d7d809a01246be540f81b209d2895ce4d1c761a7c6fc4f198a42148c50c856714213c5e291852703c5387e70c84371c753616290852508920d7a50fce3b1c5e13ec6de46f780821bda50dc5210a46278e5098a1f0aca286a4f0c5210a46278c4f0856513bd237e0f18258906b387c71a846b1b091bde07a808922c9122e2f8867f22a5015e02480571da90dd637b84b080b316ac2d9825c80af013478c941b00963bfc0268f1900ae0dd40a5814d22563c1c78f85550d3e3c9a02bc8df0866001c02b8375022a016476187b30e26043a1bac37511be19ec0258eff009a3c646aa8d531069016646f843300ae01640a4814d1dea3c7ca0784b686eb0dd40268f19073a0e6c03b88df0cf6117c213842b02550dd603b88df0cf6013478c8d551aa603cc1ba8f070532122a1bac8df009a3c641ce807900ee01cc33d83749def0534241941c91c70cdc1af48df809a3c64a0d88de8eeb1dd43db48df91be01dc09648dfa83e3c7c0268f1900963bfc8998f27025e505401780f31d8619e41af8f17086e238c46f869f0a563c1c1538ef6a83f013478c814d283b0e74265541580963bfc0268f191aaa354ca0a814d09060e7441ac12b005e03fc2ab837e892703fc093437580963bfc0268f191aaa354c1ba81e3005a0704245c48b02550dd678f804b1dfe013478c80511aaa354c2aa85571e4e03fc34f812b106a0dd403d448b8916124c3305415a82a013478c941b891e3c92a0cc72d0e26042aa0ac04b1dfe013478c94150aae354c6aa941781fe04baa0acf1f00963bfc0268f1910263c5c89091331dee14fc793852b11be23bc2508926a257))) (q (q (ReplayFast.packedGroup 6 0x558a980c75f0dd24c0416d55e38ad6560a3b0c2f90ec14a8e9518808a683084c9a0558d8bbe5632af0c5f1254956662199598aad319a42ba9568a77f15d49df93c09fa31abc10a83a91fa1490e3349242abbf08140f255dd83b2558aaedc56b0a89576633f9188abaf17c48b155838cd21084ac155d58a461644726557f884255faabec6fb0f42201cabe55d384f6461aae8c16d1ec9573e04a8162a36719a421084a10df646caae6c2672775572e2ba85190cfe1ab4334882d10561f3c3e695691001572639581acab8f1b7c370861109dd57162ed95c38bfe4feaae0c5db27f54d569aa86b8ab7f17f4368528da62e4a349f555558a3655522a4c5f70a91209617b82150bb62092adec5db25f956ee947881c99ff15d467f55b985f21af2947c683094210843d587cd08da4a3c4024cc98cd23d34aaf8cc8ab6f038406055b584020a02ad9c7e90d711f1641587c48f4b42b4859869f21191d163d28744ab6354f431555af8d2a1982ad6c5e10d8956ae10a9514aa6f5514a9b55a985361982ad3c04300820ad2ad2c3790d2e183493655a386f249b2ad0c5ff25154be634b92f8a3db122c8f69552ab3f3da48708437218d5676abd958aab3717c49fd559989ba42faacbd0ad214210dc7ab559580fe032c05155938742133aac8d0411ed205e475c558f85ce171aac6c5870c51562e2f19542ab130ec41eb5239a4720482ac3c17f1ce52d6e1bb926c96af2d5c2b38b5aaa9f53f41d2954eab0b182c2ac55838d064d4c40247c38fc21f0a31dc4a70cd2554c2ba87d10f9e18ec40786a0ab0344dc2635545808a010c2a05537aa6e55123e8c669068e1f44aa952ef88424bba9ecd199068e4f62984c51b261155fe250957d900a55b6ab68438aaf74eac1fc5579a8ee02aa3b0c2850cda10843b0557782be2802abac5e707ad55ce295834aaae3060c37e556f8a6a17aaab6c563068214eaab5c3a90fc51d863488760aad31a8421a93c0aacf05b421d556580a601542b0473b83b61cec39055638bde15ac3408546aac348ac12e46fd8102034c0b786fc887b00e401e843caabf15ac34086a2aabb01bca0d555b8806534aaacc6810a89190621c87a50c81555e28d85f90fc555562fc87e4900b19a44024f4d8cd23d32aa5c5f32a95554e1a393c0900b1a0c402555180ee553e03a8598aa9b172c2ba861caa97100c30e53c78be615d42e5834708064f049e3861caa93080c12b55478c161a4c2ad435b87420d6a1dfc3bf0c4155169c995450a794bbe34192eeaa8b0e8c1ad554387620f62a95c09f0bba08ca7e8c5dd0fc53c2e7ce81891e153d1e0a893709a430764a954d179a42343668685671a2d346e2ba8d1a9d2f3d1c7e881731d2d550604483d6aa7f1f843104fa786d23e9a9e2c5cb27891f2637d87c8aa7b039c056553b87420d7aa9cc5f50c3d54de0e68032a2d700ac8b54fd5a8ee483a7a6c68309421a9274dcf4d1faa05cc74d437780aa0ddc01947a78f4e1fc2930c5bb0b7e17149305535829a04aaa99c56b1a1554c612c919b04c154be148950b05e154b6a0585970a7545c68b881e0aa571a042f7856b0a8e497435150fb8a7a43ec2a054c78cd2531aa94c7d90a91549e2f18607076247c41fa93ab11c60f5a888c67505164442a92cea71fc2548e04480aaa6bf0a2ca9180f5221a4d7c158552385164f240e880750412045c15855218e961d529e6c6432799547e184830f14bd547616486a2aa37158c30f5519843a44e2a8bd245018e024417754e98ba619ac297433d80620cf4a7455158d7646848d1550585f20bdc4b2535b8aea4d6c245474983b21d24a8255138bc2474c32190feaa2308442cc53bb8be2172c24585752775543e2b3919eaa1b1aec3a79310832f17fc059819722a5542e014802d02c9542636586c90b56190c36f53dfa7be187a9f3c0ab01164f9a945d28b22a554162b2919e995715d465545a98c0216a2a79c20f29e551d609d947493c312744f043c98a460f2297cc6b525f14a962e692a48eeb0e443ba544f8276513aa3cc38728f151460269450a4bf1a3492f52f18d224bc23adc5cf0eb51d9e3458766a55719b495554a9831e52a29fdc67f27f551b6041946c802b034400a539f826a4e7a975c0f325d54e461d29390a6631a4499847478bea1d1aa81c2852a0953a63059502a80717c4a0154b5873253a2a39c0d1296951be068946e8a9f08142a7545f8272517aa33c0d128cd4e6609d9398a6d3032c9b443fd87160ff29d3c139274d4936340924c901b0e84406437d873e0df29abc11326ad4dce1059372a83f0e8ca3953c18b964f023fbc5f90fed4f6e2ef93daa69f081c0e8534b81a24d3a97fc0dd26951fa62e692fe8ea304cc3f44273819e09cca0f8750aa0f053c9b84057808e015a471c39b11c536161d08d848d9b17a4366528387364a0a15bc39b056d44c602191308ecf0c243b39146aa0b085418482daaa071a4c93652a5a54a500aa6fc28f29bd54062c69256a6c3166c2d09360a9ff02cc300831722a620b43a587950492169c1f454fd874a133aa7dcc1918ae0c145e051ad841a46b22aec60f0ab953e6107859885530544154947ca9ef0e5406e86f0a9eb19dc29f54f388c6165aa78c04902721bd20e4d2f503a106de0f8852b036e072212ac21f04aa482aa77c4d109e50df62aa837ca9db) (ReplayFast.packedGroup 6 0xf9c1718cc6aadb129c33487ff2ad9559e17c9566846b348c5148c7f1a2a173c33c8b650a7e085404f82f5046957be33a93d494471ae4adc85cd144511c6026804908e11b2e1f3866908660b8c34282850d5e4f7436586b72bca57bc270881d1c822002af2c6690d0a0b8c1f393dd0d5e0a1496a8cc7140233a4adc85e7103a19e43d187cd2af91b2e17186cb19fa0f9c1718685198e33dc63684a11996534eae58ce88d970b8c67e84d50bd21b2a9eec421198d4abe95792a0a6030c1452947bf8bca5512393c3470f7d06060af92b70e4e0602957c5672be1485e03992ae8d970c0c36547bf8802534a3a6c57527d24f749e343e78e9a1a548e9874d0cd210cc16b83e72bfa073c253960309ba059caf2828523aa1efc1838acb153256e420392168f7f3f940af8acb15320be420393010f7e13f2af2cac7060e5792b04d1a123bd580e9f595fdabf61d321f3c9fb0e9a57ec0e7894d060e1a5434291d5223a27244be84070166085c92e83e713f157ee34a95f389ce1b823a6c2e314021d3417186692bce33f417c95f28e9b0b8c500874d19fa0be433495f3ab72205c88d8acd256f0a1418392b68e9b1d349f5c433221d4f1e2f984070c391e5e2f7861c8e9b0b8c67b8a010d0a0a1435793d118da4c142f28ce916961f246658575278e0bd420f849d191a0c0c27290b327d616422adc81d0f9a46448de43e78c02129c27e83e70f82158c3e691bc87cf182c2ad958503a60d9412483e70f2e1d32af8d25323794976342856b2bba49748de52358682158c91a4ae595ca15ac57451df850a477aaf7c6b9244e173463d556d8df620243d0956d237955ae33485750c8231ea9a9c51926a64fa28c2c4e723094d9e0769366aa9b17cc203954caa0726cc3e489eca7830cdc1ae53bb9936047455847158e2a4dd2171d1a706660b8caf9535b8c0e0fe29aac5f10c392c9e2e78b26937317642e989b8a2db174c97e4f199012201c37490ed26a91bb630386ec996b0c24af04b4182723c6250dc67708c211741ab916c919319ec22c845d06a6580a418c5d92ad50cceafd82f9066625a2209ccb52a1e2e52199c2f72bf50b8e18482e3091620bc375882d0fc21e2c2f8950310624f3c33986cd066627d44da85cf0822187450d85630ad627dc4fc85e50a760d04a6989c9262e57f44f5433386120b8c245882d0f9e540c41886cd0866104c9ad8b4114364f04208803d11920cca9add50322312d0618482e3091620a43af95f11685104e18482e3091620a43af95f12a0620c49e78b4086670c24245882d0f9e20ac34282850d5e146433393bb26b6286c9e0880101ba0b341658413066649a2418c2e310622cc4184848b10521d7caf889da90630c24a819119050a57bc5a18309050a57bc24588290ebe57c44fb42e3abce2d14a81821505c620c47f089fb02be2b1a418c2f513f50b8e184828502ba20c417153e98cce4fa2b03c3a108c15816565811d1989580e08a807aac030d04230550385e657ec1819503234d57fe15b8498abfb128c27e550390521d7c1799502abf71a14afd52b1a562043aafdc665228d1fde2b587f69063469441891a6abf31c6ca0a55698c0e4632a81d50316912e3e2ff8b8ea28f0a1418493610d76451cab455f78bc6574aafac1771d192e3e2fe8b8ea9ef187c30e94f70d4157ce414875f169257c44ff46418a320d1c32055ab948e4c5c52855a389ca4a5a53fca73262e29fa143c51f050e1beaac6c5c304b955fe33c957d8cd255fa3e4c6690a321f22a9bc5df0cf254daa57c7cd0cd21464a575569a6c24a2a8a3c8170b46446c8a347478ad607643a3510f860619d4982910f0d9152beab48800a7931d3c95047c7aa1e1f1c921535f8d2e568a990c26326414a1607e812ea32b1b0416d4d0585ee56aa66bc6032b19332e3348347277d1f1699887ab0f89332633c957c86470ddc2b041cf97f652bc17e94af281a46543f786850cd210cc96e828b22720bac2d995f31a0a335c9e4935f2bee073c19192b5059233244048ccb19b9332633484330d4633242b1869325093416af994af05160bac89c85c50b7e16cc96e940d232a1fbc334843309ba335c9e4935f039e0c8c95a82c92bee57d43498cc91012332c6818baf1a423412665c6e924462d02664cf4d1992332aafac6b5254e040cafa55f78b7e1ad434a810326d557cea5792dd281a46543f794d92352079c96b843309ba57caafac43106a20f4a89ac20d226957ce85f8fb5058641ba66bd4af25ba46543f786430cf2474c5cf8cd90bea19a466e8b4119ae099c2ba915a864703d4a8382a5022e0c8caf4c06f05014f2614582b501ea4f228cad4af2222465296ac51925aa4a828cad4af0866337466f84dd232a27d2accc1550369465696e82fd173e2d041899194a95f52bc5fd557d894219a4abe54afab3252bcae5c5e5260954763e6951ca50b14eca4b9284a95f52bcae595e9187a337c66b89f5235215d42c8816715820c1c0af8fe88f931f24aa955cb97f656641819599223230f414294af0612122cae58cd6a95f57a466c548fa95e523aaf8c2f52a0557beae5848aabdb190c8e955eb842a1d9aaf4d5992bcf178498255e582be3f92acccbfb2b3230f41838ac0abc7146caf15567aace1f2a11ac1c3046954a640f881d0fb21f34af247adaa521eb2af2d55f057a)) (q (ReplayFast.packedGroup 6 0x1526026804b0a91283e01c803d087d263e33c8ce88c8329f417e8a670c8208dc65b8679281a283c0f3898f182a2d640ec906505f6285a4c7c641046e29f417e940d03ce283c5db8a7d0c82283c2fd8679160e32dc17e898f16aa0bec84f4b55862632dc33c898f160e0becae04a0f94fa0bf45338641196e19e46858a0f06263042507cb55213e0bec5074bb786264b4a53ec679187e042433c8bfc94cf190c36f85bb19aa4a545db81cf09ce181465b86790cc6304c5fe8a670b9a496453e4cd58cf218142c887dd182633542b590ea986b13fc27e814101b6515a5dbc4a7196e19e43318ce119962e0633c864323a6338a372d2950b761b925b9c2fd05d5190633c8641186a2edc33c8b7302122e04629c2fd258130d6320867918a62f56321911c94fb04249988c348c83341433c8bd514fa32dc33c8d0d10521ba432089f69a1b45d46704bd59a0a4b7433c8a67061e0c545ea4a7da5ba30fa533ca7d0212299a682c6791741314e96e8c52866732dc33c92dd187e0ccc5fe4cd5982204246204ccb8d0217342b593f69827313c0848c1299931734ab193ed0d7132de33a867919cd32c652b8267147d2f6618a8bd898a730540848c52995f17cc2fa8b90995b32b465b8567196132ae6558cae997f268c084898a977b15ac2b28d10966f205c876930e96435764208911695cb06347904a238cda129c33f87bc93db18441fa49b9873a0dfa4b6c75303f207ec351492b823a3ed2477c67f0da11f7e3ef8bca8fff17842f18c22837f08040df824b03bd1f7e98b8bce8f9319a42e692a310091f069a391628e731e541f440138e3e1ce400947a980fe02d221bd0851e9210dc83e47a1a05640ec21b8f408f0b0a4c1784777827e03bc958476f8e2e043a3a2c56703b23a4a37dc4a325011b2e89e81108d1f178c315466f8a425752320c66d2b7117a61c995728b4b0884a97459d819e51b200ac3890029152634385488b07178cac4451f8cde466228ec3a52495141601d9458887b01c42cc443ba21602d221cc5671a1d10561838a5887cf1b848788643069716ac87f42cb8d2656120d3c3a1099505862ed8d0482130584084842107ce19a44f595b905f2205c88d92b7156905860b081cf094e0f9c21984c70212108434281a719890a1e0df81e6846b057c7fa41a7884219d4181930522321b1c85685e9034e0bd44f689f1199626ca0d3cb3b166e332c590416187ce042421089eb198a19d4181922f166a318c17a809f156a057ca9241098cd21a143578285050e4b5435b816107ce10cc32081cf098e129c34785a50a36167428e851f1c621ae4271881d102e20841dd87a30f561f3488d86eb087a10ec21c91bd0d4a0d041c98563059a0b2c1a587770ede1dc43c2858325ee042423882350de6283c0d384150a0904264f688ef02111a3e33486af25aa200440e95b924461ae42e493b312d91906143816107ce19a4342828509f21a3c2d2851b0b3a1ae440e88170f461eac3e6911b087a390432084a108e23d344028e3908720b34165850d072636ec716956726ed190632081608d1f19a435792d510021ffc37d881d10121e84adc92230d7217244b395830ac655fc2e689b90a762842320c3e7235232fa143c28707ce10cc32081cf098e129c71c4641850e146c0b083e70d0a0a147208641094238e4283922925261a3c5de83051c1d1a3e28d8519060644647038a0f05ea2d52320ccc50a321abc33a830309aa446470386c70d1e0bd459b428787ce0a1c0e784a70866131c9f584dd21c10a1e14286690d5e1a1437d87a10d96128421c83410ffe20247a682c92366041cac1856302c21ea43a282870c821f043578685050a19a43ff87a925e22b72320c6af050a1a140b086690ffe1ea436595830df61e8425084390ac646cc08388091e9a0b241a08745046a4bc457242878ac6128433485290c82159c11a8c770a760a1a3a2c67506064c14364923b055a0ac42d58653051a1b940e885090e83081c19646cb87ce331434282850d5e19d4181922f22321b1c6318cc10f9232f2347d50313e114ee302918c850f19a468695e326a6342211ac693252256120b0c3e705c64f7411a86170cd20b8c34282850d5e1d04365853b25aa1d1440e88170f461f34400868f22360a1c21e843b08721a9435085a50a3a0d041c982cb0ac6160c3ef81610bbe4bd20b0ca171256042617c810905c2058400c4745a44e56e44e1453b8d961d0411a866905c61a1414286af199233545148c7f144619042d2851b1a2a347c33c85df0b0e14f429d8b6503860d0417a91010e8a10e2691cce927b633c266ad5e7046933261f382e32bce3352511c23505c619a434286af09420a143a08c7f0c8234543e0c5df19911d06af2874105c633f23a0c2350bc64c12365c3e705c61284663423587ce0b8c9ee866905c61a1414286af0d96200411a881d14451b2e36581cf094e0f9c21984c71c7108d6af886cb039e129c33482e30d0a0a1435788010df6560c3a087a10ac610e41a087c11a464d4c68a82350bce4ece33c956c8f831b2c0e784a70cd21a14357828510021f04af8958305c657f4ab593b30ce21794ab653b398e24ecc68755fd850a19a435786850df61e843ff88092be21b2c0e785e92bfa19c4abe55fd894e19a434282e3050a1abcafe935319d157f61718cf6abe3) (ReplayFast.packedGroup 6 0x104c0cb81d5188e19fcaec86d515d20c5c96e8bc083ab065c2098675188e263c0cb867f0cea4b740ea8cbd171e1b445d481d71059075696e81970cea2ea40ea864b131e065c96e82fd10ce19fc2ff86d10f8a16cc1744867832e263c33f83330cea47dc368882d0fb2219c5c48be12a1e31da433c98f0cfe065c33a91f70da220b43e781d50666490c67747c5905a1f3c19986750c0631ac8c8851e83af263c3ec874b032e0ccc33a8cbd1692084c3e283132a1e2b2c6458cef25b2180c0eb47c5832e1f121d5c1970cea2ea44168197131e0ccc33a85ff0fc233d42e585750c3e099c5a441978666065c9e4919c832f263c33f819707552196301918c832f0ccc0cb8857903a4a820cbc3332792065a42ac317062625020cbc7cd03aa263c33f8413032e073c32186d10bda17f42ff8855251e215c18a88650ffe2f3c96e8b6c90cb2f2c96e8b6890af263c42b87ff14ee4b74525485794e64b74523485598824b74528831516e91ffe2728a7c8827104c4c787df85c6298a209c413131e19fc199830f0fbe4bec8f347df931e0b8c3e2c6751809104e4c7867508260b8c4cb864185ea2c222cdc2e3132d10fe1718a6c88270bdc17c8413061e24f2209c98f0cfe0eae331916d0665075633d8333131e19fc1d581d508260be4171867b130d07560ea867b087e2c4227fc2fb05ee267a21fc3ab0666174c0ea867b0cc610fc53a899f05f654345e6443f931e0eac199867f0cf60bdc209d1e7102e43b4a8f86d4881343d498743ab8cea19ec4c781d518620b8c5f641d583aa091e33d8675194d075e131868e83ab263c33f83330cf610fc950881721da1b442ff8c10832f166c96e898f0c82166c123843f0cfe19d433d8b95062e07540ae81d70756065a0ebc59b0c8619ec33a898f0cfe091c320843f172a4c2c41587ab105a1f641998bed082632040eb950b03a9075e3068bed24da4d7c1b281d683ab263c320859b048e10fc33a867b172a4c2c41687d906660c5c5f6841305fa19fc28c864b0c860bbc9d18b330b76088c2eb90f703aa0eae0d089e683af326c9dd84a308e50756936836517da2e54985882f0dd6239447388e90cfe13fc28084ad094612bc64d95a516b63204075840929fe0eac1d681d503ad10fe4c7867f066619ec33185d325fa0c5c18a92dd16d5091e2cd8641131e19fc1998663048e174c51192fd03420c5c211d2dd12f9091e4c78641048e166c33a92dd132e2de40d085ff276d0b3633f95d9268e4fa2123c59b0c82263c33f84a7262220ac3e68333237a159c41486e919c220bc375867509fe068450e86430cea263c33184a70cfe0ccc988882b0f9a4fa441486e919c246f42b1882f0dd613f427f81a125ba036c3d18a0f0d4a0b342be857b105a1d2c3e783150f8a108c4be824703a647445104247816617f418a94ff0ff2091c0268213281d108e50787df0de61064389834727b210fc211810a8fbf23ec98b88d48b3719044c7867f066619d4321859b26220c54171882b105220bc3e686e90dd61f7c25387c519c246f49f48c571872158c2b38c410c06474498b855903a630a41b294ff170a09ec87e87ff0c511f7e320898f0b364c4441486e905c60ccc33a867b254230c22cdc6410666166c41486e925421f7c33d867517d91f7e320859b105e1bac41486e910560ccc670898f06661f3433f91bd0afa15ec33184a70d4a1e8c33a8a0f115a30d22cdc98f0cfe467436886d52b7e166c2f6830f131e19ec3218855179a1f7c40e93ac90ab19d45ed47df98821f3494791bd0ac61f7a320c98f0cfe297c32083330cea19ec4158829105e1ba4375886719c22192320ca5f10aa263c33f86750da2166c2ff8857160e19049d64a5f90aa263c33f86750cf6198c52f919d0da21b548bc859b0bfa2c1c53f8a7518234b745244a7f894e4eb440e87ab0f9a46f43528563057e4bbc60892dd14fe29da608d5ab14952c1e54292dd14ad297e19986750cf620a4374886719c22b2a433d2a11561215e33d8a5e90ab263c33f82e310ae20ac414882f0dd21bac199867b10ca174c42a48658f9a263c19986750cf6198c558886510ce129c8de86a50af615f461a4857931e0b8c33a8a6d131e19fc17186d10b3619ec3208855a75a4ef44a44641931e19ec33188210dd620743e6867f14be215442b84a7237a1904352498f931e0ccc5838c112542205c87691a71805304662292dd131e2c1c19992a1102e43b46084ce98d1227ca36bc74f0dad33862e993ac99ab0bdc8a34cbdabee178c33c867b0c8e191430394db242209fc93088e31faa160a65bc0e726d9305617d8b4698271a2c5354c11980645e45d34bd5833a473a369c6ad0bfa0ea436947ad8f5a11d231ec2f902be4a2c31e927e976f4b746224b818aca2b8a5acc3132bc12d562f886d6960f2b245838c4518a633ea583cb0719f62f545d34b07931e0ccc2e9830b0cc649f44fe498f8cea33e2199c67919ca19ec33c8333193d19060fe84a709fa0e5c61a4333866619e45d0898f102e43b4320867f0bfe1b4253ec6630c924a324c7c679196e2d0c99789f686670ccc320c641131e4a4c4c78a7d039e139c32186410c1632dc33c8663197a4a3c40e9223168529f62538cb70c82263c30586790cc6190c8e995b3103a20845c0928f0dd613f42038cbd23aa320a533c60d27e5)))) (q (q (q (ReplayFast.packedGroup 6 0x475428f44d989b23192123c98f066607541a181cf0346338440e87cd0cc6075c1a286850d42158c9f481090826070c1238237000e192c32185050a3e14bc6218ac719d60c4405986e505fa0b2c23d95171e1d14be34285e30c0a156a28fd1d3190d14164c7833303aa0d0c0e781a319c220743e681d7068a1a149f484130386091c11b80070cf219ec2758a5f11d10d16199898f03aa0d0c0e781a319c22084375841303ae070c1238237000e190c27e8345080e474c600434597fe297c5f241a3931e075433a8503131e07541a181cf0386001c19986750cc6190c1a28bdb115a22a453691d30dca306427581a2868b263c0ea80070cea190c282851f23a60d1228fc52f0a3e14bc1238237000e19d4325864323a61b9417e8ae9044e545c18880b31e2114be0e191d5000d147e00386750c86474c64a4505931e1a140ea834303ae073c0e18247000e0ccc33a86430b9615d42fa925d0e9a4fa440787e10c3e099c28286e509d62cb2282c1c3048e08dc00386751852297c62a43438386001c32195f28387190c00391d303aa263c0e183430a0a2fca1a1c343048e07544c783330cc6299c589810916010d0e33a898f03aa070c1a1450382123012123c0070c86474c12385028a0b042461b4503800e190c88e8ba48957042460043ad94f20424531434386862fda1a2cc190212315a123c2470689068e0d18be6868b0754003898f0cea190c88e8b790212314c5c24343821230e2123c333131e07542ba85cb06860d140e7824719c10d160ea8007131e190c88e8b9716de139c08486e516fd0d0e00383430c86485488e8b8c8687263c19985750b9607540038663039e075c670881f103a20843e787a30f9a1bac1448a0f237a1aa434286d1186a226c8ea889685130d142bd852c8347129c2ba81a2848f45649e341d58c86001c88e867b03aa2e4a112d1a123cd075633d8aab038619ec61682170666091c2e9867b0cc62faca829514838f1a0c1b485f911c9070e6298006832f1a0c8c540078cf6065c0038ca88373180c93641a58a320752003c1970cea001c67e41a38b964f1c20387f50ff61dac3e686eb0a5a14bc3548503068a07d40d181a528ad00660d0880510224caa003c3332542263c003868510c9001e282851f0666174c3228663103e1f3c2968343068a53a401d898f103a1f3440287e1102e1f1435581970a321a8435191bd03ae12ac21a86d125aa06e40e187ff22b6187406e80070032105c0e3879b11fa1bd2003c5d30c3a1b44003828929721d6443341c7882e235c3cd95a3126e1bd200cc6a109561aac487861d01ba00eca7b86f900321cd41d681c7044a1f9246bc41711ae24b23ffc1c30a0a20743e687ff14f9070e0e18b108fff263c08486630c8a1a840eb8805032e17d45c48b950ffe29fc96e8b9c972b310496e8bbe971317cc65792dd185529f60e186450cc614144c7881d0f9a1a840eb851f100a065c53e85f317d22fe4ad18c1694fb065c60d45058386065c28285ef19ed141633186ab0666263c40e87cd0c8a207c3e785d30d0214b4350843525aa12ac92683450fc21f640e181970a8e0ae4282861d19ed14164c786810c8a207c3ec8547103a1f3433183330f9e493436894e9032e141406e915b1835147e19985d30c8a198c40f87cf0a5a0d14a74881d0f9a1f843ec87c50d56070c0cb898f18f6136463c86810bde45a492686a1295e187c30e82b903d612ac06e850488271a0495741c394fa070c322819706664a8440f87cf0a3e31b20e1c645032e0ccc33a866319fa174c5c481c30b8a16ec2f18341082618aa5c7c5d317134d449504b5b89ba439a0e1c197159a29f40cb8b890c96070c1778a0118920be40af8fe083870ccc53e85d30cc6065c3228b890bc64a8440f881d0f9e1f34a74852d03860d044868b8f01ea0ab41648b5a971f47bca858165076655025adc645032e263c3318b5b0d452e2e17e81669713263c0cb8c0702120bf4624408b8b76178c045920f0c551f163e2851e96eb0bf41934b5b8d0a301a47dd2a1066519164c783330aea065c67b8333131e159c0cb8cf1131e065c5ad864514463122322cb5b0c8a136453e8563032e263c1998b75262e23ec6634b7594fa191426c83330c86158c8e881d30ba61aac0cb851925ba301c5d58c8d159a0c442d4821316952dae185927c96b7065c33d8ca8882750242094b11832e33da432c197180d19162b18b1110ca1912599c1df05a60c9a322c197131e0ccc2ba8cf68827191c322841296230ccc4c78567032e33c2584cc1b0212316253fcc3b02122fe253ec675032e33f2511c109180d136626c898f1446307c53ac10917bd136633a84d90c86065c63f860b0dbe31fa26cc19709b231b2533c5750bea099c8ad4a5f8c92190c2758a6693cf158c1b282ca89b3288c30589e7131e0ccc33c86750cf6190c94992a1103a4a3c63184e703ae136485c927908f6474c93b4a238cf6317a4f3ca8b2352065c4f392dd1715279e1888be2930f2f941718c2691f7128447348e9aa4e33aa473c34724d64a1c95548e58ace4f8a46ad2dd1751215e42b833290cf1b4416747c5a39a49aa36ac60707e91b462be81f529d10eae1d58c468827171c94c83d687570b8c60241d7894e073a0eac5d71035065e0cb84130cea075462381d725ba0eaa0ebc675131e) (ReplayFast.packedGroup 6 0x524290852728b6142496180e903a2379c1168dca938b10cc0a489630a42149c4e2945b0a124b0c07481d1102127164b18521139a149c6b5946903d207140e88dcc8eb3193c057865b0c8e210432e80450caa48140a494cb0fca2714039875928b612544e38e350942274a079c3650c9e196c43280f30932271c41a8c5308ae14248c094ca98a738cc2358d8291df196c29085250c8e0d841ae83a108b913b62b2862513a1106670c88ef09da10646da85210a4a0f3c1ae8073015910666c68047015e16d42de85210a4a34ac01b88a9019605dc4328db51b5a36cc0828457054640b46d883f91b5e0d84a508dab07c20eec6dc81450d3e1062276c8ef015e3864290852518a6390c6c2810518c213b422b94a1171a31e470481771a7931e6151831f18ef44ac679876b9c9a1dac71744ed9c3202bc721810518c231dc2de85b507f2193c63c850909d931e66b581731a7131de2de85b5020a0fe46c2864f0cb6148429284950a124604a65835d29de31963278c638b6a1b7a082c0450b6a16f432d865d0a42148c02a82b71026238c04c83fb08ae123c0824c619c32390c05785210a4a3184a65835d09a216f470c85b507f23614327865b18c6125436f94ee98c713bc6cd4c6180e601dca2d8d9a98ab07d41ba4c539c3230e60728c391c8513b636f84ec986b16d429085ad0a460e8c61a4c3b8c56164261cc3cf015930de2da85210b5a148c61ac59111fa18aa5c7c66b171d30c60a49322985714842928089079e4af4a4e4c2980a203ec1234c1b82ae06d2477c16705fa23ba2b4c0e5036910662908523192632442b2856908313066a658077022d305e327865b00a2015424c4c11809e4bca139c23f04e52fce2d68bf297f3113426e4bf38c8e1b125e6c04f17992fb607081b4848f149c292803f048d2f9e100824f1d1d2f3e1ee836a912f021c90747ff8b6a16b444b8bcf0ffe189a5e7c5ad2ba52e562b3856519e5239e5e78183030a350221cc8e71bf2301c70882bd0a46149c21c8b949783187c8ac8342887310e472685b50b7e14842918bc104b209ec2c84be18a46149c10081e2979f35d40c78d44979b01042938525011e03d401947d7aaee2b3221cc5ad0ac61f5c21c4bcb850a08548ca4bc18a46149c5dfc20503c52e7629085270c8e4d3c1574b9583ce37825c4c98f12ed239e4738b8911ce2e362d685b50c492e2621c8e4c96272d4c70d479d962636ba21cc79d0a42148c67984391a312dce5b98399072e38925b9d3491c6d2d4e71585431bb92c4e6d385431b712c065808e4c9623148c2939412960337842a18e22941f393470c852b1ba123be2df865d05d1239e29185210b2208442ca88ef2bce0e941cf83850c2e239c29381e30b6a16fc32e85ad0c560aec1908a1f05d2283a53fcbe318c231f40848c24941f283c53ec98f16ca25dc52fc2f9163d263e4c78c5d05f626ba507d4311b5a380c7008dc51bae37fc0a180db009607ac02d91cf0f3e0f8420e8d49275623a24c7c2f705ea28a249bc0e728fe029a496c3a511f922a6454890f82f205bc6ac48fd841e11b247dcdc91a5a0f0c6e348d791ae1aea477c5b50b5a0c6c31548e78a42148c10888e691d334c46fe83c31c01239e1d1859491cb387c6b748d7a4a64932456cd731a8606246c641e1840a0782454d1e51ab5225e2918527112d226e1a0845e912f09f413d81e090cf37042958dd890cb11443f2485789a20d72408cdd11bd608b469e47ff840a3a3a3fdc41116a51e76291879c8fcb0e84a6547c588a20f4a3cec79d0aea159468e479d8a42148ca998d128ed7186c6f5475d8a42149c9a747598b7a196c29085ad0a4a191c1d083d908ba0d823a6c0fb22c91cd600395a724051c9e0e78cda8dcb410487084fb21b11b461b490d08d83199466546a9a1b6434c1f08f248cf7181c02a804f07620fe233cc5fd11dd19d630586932ac9191627492288c6f00bc1bd449b80a2015424d4497a5d6125a2bec24d100515ee14c93fe8ab70154a5b452f85162dca124c2c72a420922121c5fb0485147e2ff84128a0b176c17d86ba89b302fc92a92de88e3061478942898d1a0a22237c8170d7d0b8636082e088db148c290859488271d7420986372205104e8a986310eb90d1618494028687173435d43338d164f82121c30523be07648ed82428407001c0ff81df04060aba15dc20b03a10aa67cf81891e190a262fc914a848f022401941d5800e010c02082b28387001c14595a72801068e53b810914c1006600382af05520ad2003c019131e07540d180070c16190cadd88fb048d00664c781d503460ccc33a86630512073c00c81c319dd00660d18289131e07540e783330cea159c2098acb003227fa144c289000e19d432182bb068648546454343931e068c341866303aa128419985670d422024374930c857748546424289931e07540d184a108421a0c00383330cc6091c0e388e705121eac3e6846d0d424fa41b285630596136429d8cea8513215c123c0072bda0ccc4c781d50346128421086830cea33d49f488070f3a2b2c9788c048387108434184a10d56174c67092d5103e207441087cf0f461eac3e686eb0512283c238846f100a3d342be82bb1869068e4c7833303aa0d0c0e781a319c220743e681d7068a1a149f4881f0f16104c2e981c3000e190c12384d90e4e)) (q (ReplayFast.packedGroup 6 0x14947158de901b6106415b839b1026238c1ee835d08ca10cc1dd8c608833026470c8e431c56036c6f4814316e614842928e21009a106469d803710a21bcc02d91bb0f3e1594a65836100e60eec05094bb082e01f46a883dd0181159604c81431c32390c6f484191a7638ac06d8b731c42013401b86f30e2603cc219845706ea35b423289c52732052c075812a8833388402680991c32390c71580db1bd2050c5b985210a4a50ac1e78d6d06c200e4219871481e738647218b73013214842928b8d083203cc2b28e371c5634ec6f480db28560f3c6b6836106ba00e4219839b1c42013438ac3750de627143898c29272e367a2b2ce191c8610640798099171a2dcc29085250aca10cc22b87151bea37cc6978d6109f6036c1e7803906ba0e6c6f8804d06ea1bcc23587131af24e5c6148d8e8e2b3864721856508ae248c20c80f301322e345b987151c86386422b84330132249c7128d691a6e036c61588f70de6511c3899396924f390c70c8457086602640cd869f124e13eca128d35079e30ac16293af288e273c499c0ef287d249e7218e1908ae10cc04c88f719b6036c4e784d1058a34d2491c5b50a4216b42918039138e35a43ae869f0c52248a38ace191c86106407985b50a4216b429180470e2a1a7c49389350c4a2e5238acd370e2a353a47bce4301323864379805b0e261ee4a5a8d691a6e4e5c6158d988acb3864721841901e602645c68b730a4214941b088e307760f3c6998d371a6a34bc026869f09f6036c47b94351a4a00e42b248f79a66013469b864f0cb61264693846b11ee52fa20cc5210a4e07a420c81fd03ee07446e1441983d2148c2938df703de078c6ef40f381e602640698b8d1c32390c5b9841910a224cc219845728ea35b2499c09901a600dc70c852111c652cc7104851813238640bc816f1ada24cc6cf44199c86026470c841910a205e40b78d611b1e24ce22b80f51831214670c8e43083203cc04c80d3006e2e345b98933296637c220cc0f30132034c01b8b8d1c32390c5b985210a4a281420c8d6908ae532c1b088e300ee0eec70e937126fe366437f816f18f1106604c80d3006e386429085250d3e336c428816f083231cc2198457236201346b24c738a421494a65836100ee0eec5898565009a35f4a1a8d648acb1484291805b0f3e1074676856519c92c4e6b393711b2d214634f885101312816079809901a600dc5c68e191c862dcc0bc8933140a1a7c428c851238d28165898e1c92671484292839b11c60d742688a0481e702645c68e1916e614842918e291bd224cca1280f31bea07f45898e1d1026238c2478433273e3602589c1fd013205e406980371c3201349bf86f30dfe1c4c589843302212c4e01b86f30e261484292836107760284006810a81e7026470c8de9126650940bc8e2909f2034c01b864f171a2dcc022865b0a4613ec6f9869f03fa04143f28e1b009a4dfc379805b0dfe1c4c3dc8c730866127c07994cb1a9a019403c874d1e2e12645898ccc98e716d42de9375096635fc23280510e9a0fe427747e58132386429085231026238c2478433273e35fa082c09902f238647218e2901a6026c29194470fca386c15b83f102091f960778081006e1484292804d26fe50fc37f84330fca0282499c09901a600dc5c68e191c861484292845729960d84471807707764dc4a23808102de028437f893326fe387427d8e1a926731cc0fe9444924724cc5ca892298f30284a5d80811a9e2f346cc4c759a5a0a946974c7383fa07dc6f982a51b9131be232846b282235fa630c395082e46bc2584c53830a51ca477c18311dd30e60a181351b0130c62358374971f01340258dda971b050c4eac1411be9273e06d9442938f00e401d8d5c938b38dca248e2092f714842918c7318ea15d463748ef81e22d023f2c3bb06c11c561e782c4813302646de8e1911de1f9432785b50cb6354c0708e490e2a06d41f8814909321b7c27848ef9c8621962848e488fcb361443288ef0fca16d42de85ad0a460f6442b850b0972204c1fa87631aa5215e0728c1a8e2b038432780c5223a13ca20cc39b10ae238a04cc4190132386429183dd056e148438a85ad0b6a30d4312479d971a1d923acc2e902cd1c562c887651c560f84710465582664d9a04cc4191c32026432a8daf0a4214941cd835d11c6148c40982b7015e16d42de83fb091e35d438a83cf1b691c561dd84330b7a16b469583d92976115c37f87151ab519560578e190b6a16f4290852309da0e8c32a82b710260fec27292c30b2919562de85b5015e0fe42908e1909da0e8c2918595015e16d42df820f040a378c6ed825b047a25ea276c5b50b5a18946594099813238ba079c5210a4a10cc1b08e2707760f3ca5d8d3481330d9420c80af0b6a16f41fc80991c3236d41b285210a4a273407985630746484c5c789d481e7148c4e78521139a16d42d68db90f3a15944e88be10c51026670c8c391c3210642de83650b6a02bc1fc864f013203cc6c284ed0a121b7c27944ed8c9e196c24a8c31106a271a079c523139e14844e685b50b7a16b429283d906ba0e8c2768e3e813316f41b285b5015e0fe470c8841008a16b404c80f30caa0f6447746559c320d942de85b5015e0fe44208045013203cc3ac864f0cb6191c32e8655240a258c07580d1008e36144e28d371c6a) (ReplayFast.packedGroup 6 0x1c3da88831186248c46e866b140a20944584917922e2272502c0410086001c17e910c922f19b44ee85db122e1a2c33687b5140a0bcc17e887f06265682502c0070082010c88688b493bb001c020804310f20b8c4e7910d10d9273e17e886c938f46244bdc74f277122668a88898926b17c418a92a49133575c44c493390f606dc43b49278d163352491c043008a179c2a049198be2187a48bc30905ee2f2a488c16f02da39a2480c66b244d23de8768678909f0bd442748c58082011421384b908bd1f062ba90e88bd319fc020804508b617a424e88c50f821a82091c0490245236e01f80451d7a43241e190dc8f6b24143da889d05c64b7445a48d9a1fa441c33c48b786f2165244fd0ed2bb121d62b5891890c3240c2ba890090a3010c02286770bbe15023dac7b5121a218400e801b02ca2144910804100d213e403684cd00ce06d401f88450342241447584a31e763a140b98fc290a3214499a801d00360592428c851116e21d446c885119b619940b0889e91b3236c42888d9122d21460208045223a48a4321865110a2141c22f48db89f2242446cc069008201140368673223a194434a84cd08bd234e0c78f869197197c230485180820114424c6430ca211823f2cfc11dd23e0a3dfce611e7205bc79847b782823d2a3dad2dd11b2241445a810911391ec645c81b7117d1e7645081b711551e6e2e985db10ed1cce33293f88bd3010402284b908b506de33887be8147035411681b70e6e1ccc3bc86ff0bd20044051476d81c656d23a6c39b27811cee01b804728411cbe30d83970ea51c56003947c8e1f060c09a941c8d3747040d445658886114c33044b78e4e2772234c59b1449106e234841b01921594a53865d0a42149c32384b70d364d3c18f82ae8acb11a420d8565096e0c8434dd4371a8e03446f2456588360324a5345258cfe19b478c86a2896f00fc29385251821106e20d8d3c88d304146de441b81ae38ba20cc14f0369105e0a7945a820b28240668d53112e04121b6c33106d50d8639d811e820b03646f540019c3200046c28e4281e703640d7409981a64e5c994876c810f0e243f3403b82221c4ca4340019c3230d400040038a42149c6e9934f1b9d000600081e901e6148429381d11622373a000c0f31c32390c5b980990a4214940008e250006115ca1581511a6e4dc46cc918f286a3602001c001010e387401d80991c32390c71280db1c6e148429294411ad200e49bf872f020a10cc1b083cf000634da082c0011ad20264a2080f3010e0db470c8e431c4a036c5b987b71b3204146158d36820b000404c8b73288235a471280db01e6021c1b680390de61c4c9cf93991b0203ac92740878076026470c8e430002389406d80f305922dcc29085230a4a0adc1cd88e307ba0d7422b84d107760f3ca208d69082e34dc38a81790f36212437a403b8132066c50f40019c32390c04c80870132000427d80f31c322dcc2b2836d0832050c2908525007600e4379805b23761c4c3c1810506c20d7421980730f6e511c20d936d1a69106e0bc8110820b38647218565013213ec70d8e2909f2050c022864f0cb60eec1e78d3502f2041405094bb001a00446a69399009e1d3424f8499179e13ba01dc099000213ec0798e191c862dcc2b2836d02860b242908525284a115ca15815106c22c4c38a8d3507761bcc8dd876c800303cc70c8e4316e615941b684190132050c16485210a4a00041dd836106ba10cc22b87b100761c541ba846508364fbc6ab441b86da050c21982c90e2a0dd403b87b708ca36843ce81791a6611ac9918d268077390c70c8b7301e61594292852100020eec1b0843308ae1ec43f2835d00ee01cc1b684190132050c16485b50b7a30ac16280a907f2009c01d80390f6e0dd46c9846508d604ac6b9403b828614846b28d591a7e0f8462987090e1e1ed437a879f096212dc01d88d3083611a434d93c48fcb0db404c81430fca359c01c83748f6302644e782c51411000670c8e430132021c7218e1916e603cc20c856500020db404c814305921ec442887151a7a1bcc02d91bb0f3e1db44658d651b26115c7a348cb9196115c0a893711b41232e1ee8d671ab210741f0861b1a7e48b46af48519c321484292942b079e359c6b283e1058a34fa3d8ce431c322dcc07984190aca0db404c81430a42149401c805b0dea1e7c39780031a7a0f3c1b0843306ea46c43f2841d0c2e15ac4bd4003813205e40d7400186da02640a182c91c3201142908525000610cca65836100ca01dc1e78a090e2a1bcc02d91bb0f3e105c70d8d350eda2c4c6cb8179014252ec0008d4d08d61d346bf476d82de524238ac039007600dc63a8d2486db2c445c740038132050c29087150f621f9420b879b0f6a12dc711876d26fe000c1b685671222236c26888ca8fcb119404c81431c3601342358d7f02964c8c6cb87b718de359a3dbc16d12651ec670c8099010f03244e78a09010e527238ac14309621ec43bd871501b603644e78e1b1bca0dc45f38b528e2b12c43db8c6128a2386a2b2ce191c86026429085230a4a0adc1cd881311c60f741ae84650866115c1dd83cf09a21c5450485648e2b390c70c85210a4a0e6c1ae83cf11c6115c04c8e2909f650943f28d348acb050c2588c610f7234d46b3803702f2212402d44198132050c70c85210a46))) (q (q (ReplayFast.packedGroup 6 0x17cc1f14289847e08f483342839e063bf411d8f1084d73d5c0bc8ea6844b00ac017816a83ab0e441a440a395aa29941848a7a80db04fc06d84fb02f65062035c007051e0ad2033c13902410116843953d1d71010e06883e10171010615f8e16807f4cec010d53d0651007e01e83c3071e49a200dc01b140a010400f82891181007e020828303aa001cad3831b00d61ed400f81df00ce14a4502803f008601b48d4859500420a1443f88bd139e31042b381d90e8a411c11690588043019c45380410506075400395a72352228c16482f3004219ac2e988d680832274020802101460bdc02240a3808a01041358020808b0104033802123ce205c88d8045103a1f3411282c900d61ed400f81df0cd6477c34280a30d4501163da889123be229a020c04100424a840334041940a225445e86850f6a21fc00d88c1044a0b24035801f03be0084033866b0ba6146435580070082011440f881d0f9e1f643e688012a1e107c62095470ac614b43538435093a117c45842258042019c3358a0500361ed40208043055a07543298225118221fc45e89cf14ce474c45d42258086010415682f30042019c1e0822503aa194c0218041055a0bcc03587b5003e077c01080670cd614a400d806d05b6224c43e889123a622342cc954723ce54a444442db940a1ed48f481d50ca60084033866b23d60c148e988a714ce2292112c22505b5019e5028067117a28143da806710fe011445c886d00864e4c2ef88bb04ce17d4003853f0ac60084034c66522b5019e3318021008601142f48067272621dc17b88a123be46944118925243a0082033c6630042001c0338877124621ac437887900d209ae17c883880d3477c8d090f280cf17a401082f70cc61ed400f806b03be1bbc3f9806700d2477c8d288230d761994209892480d322842ef88a480cf001c00d806900ce01ac03686170bea099c30f826b0ac624a44929547081d1bbe010875f0dd2477c35d8665114d1ab6274837a8cc71ed40218045110e4e4c2e488690782008417b87b510fa198c40b911b2346214a331c02105ee1afa2f4c021008601142e493930f35104e02180452726177c010866519e50a2614288ae8473084c17a952b0dde477a0dbc5c507ad008601089088147006c3da88930ac6159caa38888804317a40518239051206dc35b804100d601b4af3859910f224cc20980211ed917a60518289036e01ac03695e727a2166420989050bd20084207891c8bd300fc75e88db02fe20fa051c303008a428401f8ea7008641340db87b500ce007c035806d2bce16640ef82812166419483b90a70786028a28fd0771d3208c482444138f6a007c03581df2a8d090e10b8242881f008443a43c18f6a085c10a88688513006c486405d83b20a22010c5750ace24ba00ec5e10c0a189a00dc01d00ba00842ff801b0082010c1818a05055a0b241e0867f081e22943ce886b0cce172c2ba826727bd103e02e802100360c4c17188bb10da57343d843c1940a00842ff8879114e22f442795ea803b0f0400e805d0f6a019c021806b050241221e0c01b00ba24e41e08020803b006c02e8939004200741e0c26710f50d160b98fd2803b006c010803f068a3a6443d821304620074010434580ce01743da806b050109ae02180452a8a14fc2e4951a84d3001c8864239808200fc0218f43046239a202ed5e700ba0bcc00d80410086001c88688ab117e0b8c49d405dabce00844398213003b17fc00d8a0511561d9c45f401b940a007402e826900361ed411c887f196a21f211cca05047109a6331866d0cd6248c46e405d940a007400d87b504722204441887f24d6205c876805c8473007400d8239116222543368b588473006c2e6830d04720be400e8843003617c433692a5107508e6186851e80bb0d1443e401d80ba007440b90ed0036233c8c4405d803a205c8769179003a205c876801b2bb2229a00ec01d00364ee49508665008623448828924803b006c2e6803f00860074208904f1d62017440f92d10d7e08c443c405d803600fc00e84111d62011486283c10086413c71685f100ba173435687b50fc21f8c30e86210ac614aca7a8925110e08e4245405d882217343da8043008a20b441487e10dd2187431089010ac653d4443826710ed007600e88fe806b104486c401d807e011401a83d50082011401a845b093a007400d85f10086234433285e9059a158ca7a88cc806b007426888c6803b007400d85cd108a21cc17d86be803b006c40b90ed003a198c31888c522aa00841868035140a22ca01ad5d7003500863da8884803b13e400e8677103a1f3440f87e10866006c2e685f10c2e1ed401a8885120a20cc01088610cfe119430f861d0d421a8c134826b081e05141ba401d902e43b400d85f1118a0072010c81721da226400d401da2c623aa00dc903116a0eec3da801b140a00745898868803b22d41dd801b140a17642ff801d10ee22e410982f70825007650288c30cd6209400e82fb10790076335882523ce205c87691791129006e02e801d003600844289536919f1ed433f8890916b22d4439451f842e147a461c9dd10d522d648b87b5008622d4470888d119e441448e866b104a281445d4413861a104a45ac8c310a21ed450288b51627221c43f887d0cd6249a45ac5db0d9e17fc10988b523d6282617b84129187) (ReplayFast.packedGroup 6 0x3eb476a8c531f512f7678e81891f592f3e0a081351e552f2e9a592ff1e012f062b58cfe8d9704ec36581a8807704ec01d4b8d874a13325c3c5cd0cca2f025b9cff12072060c7d64b6b8a6617aa12dc21f2416096a5b3c0cf1dd519d62cb867500f50e6e02a839b00f52d8609d81a890eb012443a4b599f760624793411183123eda079c13b022244f4079489181e222425a9c13b02da4e5c0c1949a8a631334267846508661d442989374965b0e742418b29829a1332589c46b11e52c3e19082af269e00a4a4c47c385a61f0a533c5c10b5e1ac426e84df08924b2250dc38f23911bfe35984f0816b0e3c19880b48deb16b42de83d68acb0a742b240a181ae1bc437a87050dfe522c20080a0853f001c14f8660942b417c0f69074941307c40fe9002940f401c0f79012940b54f405385e728ed11a623489ac859f08040ef404182660afc020948d059d1b6634486d88fdb1efc0be87ec93c31a5c24c49dd82ea05dc72f47bf9d021efa4e7cf731f82062476d47e58fca064c0c381911d8d1f963f2818503063b32006c23d0019234e4e788d303063b4a4e7cfc711a63bc24e5d0d91d720f0c863486f9e0a0f8483f46e783ea07e48244005871e001228fc51f0dce21ba1a2c3451d31269e1a78032849307641b4824892f307641c3434b8ca6192c181834b0dbd231e46389638516268a463c653118e447449c493f8b220e7c15b952c918f0a2c463493b860e266249cc93906160c1c4bc4939927e0c144a0493389d25212458c8b10cf10f162e787e10f160f1491a861c925f08545044333a23643b4142830906651d5600395a88e73459c8bc45a7884e12ec22f42c781ea0ef2124c0b30c020b1c12487550b4e1ce2494c64b0cbe116209fc13f0286051479b49258b6e17041fc4923888e13721afc35f06ba10cc1dd80988a6f14dc89848d3830a234a48ec0752bd1245e76c8fbd03123dc2486c6890fd51a46210869125d907060e081e282330464777818303123b72484c16d1ed524167dc82bf2131240e27d8ff09203038c03d48ff958223ae61e815f13e9238607080e3065518361d8860d07f12376029820500f5236e7b5816d2085235e90f84da91a305fc0be8f3e8473099c11c48cfa1c6436a466c41108022742464ca07136e100c4e548bf9d463d4c0bc90188147028c18788be918f28044d183091315231628490b0846308c42958b42918701cc03c828091833f4c7f8861b1ffd22fe6078307189922f645a8bdd062e296a45dcb87148a0c545b344158612105245cc311150d22d61868305061629ba459d46100465262458c82f0dd6444a457c28d03a1074e0e9917288cf1a0c8a787cd2612151423386a08e8307441698740915703d40b247fb96c21fec59448a7aa7e20b2452d531011e0982451c20b04220aca450c7670c551e5e2e784110f2d17de2fb84c88ef3581c22e475b81a605bc3874735855e0a340ef472f81c2514a381c2bf035a470408f43bf8b9e1f841df87e2896b04e425a91cb00cd0d3606b94a2802f146c1b4875a8013002400b805b0ef20d321b0c9a705ee285205ad49307861c0a009c2fd0e69003e0fd872e801b07b40098709016a003400783609107220caa4412583160afc09247c3864a081c15744fd89fa1f0c30e489d84ce54e244cc0ab015a009c98c48958b9a4cf4aeb46d9823a45dc36c489381ce0a02448c191026e0afc08f948d2259156e07a81628037006c2ad462f803618ba446c01b1191222600d8a1a8ddb006c376432380360c8a443c01b25f10dde00d8376910b006ca6f4883803646b2440c01b29e521fe00d929c90fb006c94d43c980360f22216c01b085909e600d827890f7006c8dc44638036118a1dcc01b07710ece00d83b28853006c21448798036449a019c01b006501ee00d807a90ef1ad40b34875827230c213ac037045e09d2439cb0f165a0be44b1486f9d4e08b4826486d8cb65804000486b8d6656ba324c65b0ca2195c32494168daf16842d186d70d7121a68f08195031a3e2a08fc137023d021e02680868c3f055c30f470f81e21c3a38ac1530e291cd6145873490c3199453341c78cce071a429c66d16d520fe303883e907b170c41e483b9076000216dc40305b521460a481b4909f0524a2d43878cca3322005c13300150db61c3836c8edb093c3b647a981961ea2422c0072569210e00392a6855f001c15742b5800e0ad2158c007056120fe1d8959c907b16cc93047498bde1d2241dc10713c120e6a65912e83030bd40c048318d5620c2419c667277d042e01e9478803f173caad401180360e9410791b8801703b408540058786002c37f80a1000a004400f482581ea465a043c0db010d200682190c1031a3c923dac2f9256d1ec67da8f21031241023cecfb5031e3c823cdc1851da11e4e0c18fb48ecf16ac2d883f8880b190c324849881630ea420280b107c91d1679291411f711bbe1f983ed0b8d0ace00382b28d4f11fc966414b82961a8e093812d092203fa335c82707e65352331c58b1f7d187e8c084cc8acb054c2b2871486d73a7475e869f1d6902de385877f016e00441b545e9827a0b3a296c331070e0d32254c45102a6564a21ac04d0952127ca47441f8d6a0a2c9ff441380e601c42cb440f8d0617cc1b4856b0a8a1e4c1f143c18cca19b465243498d06128c9f442db8752)) (q (ReplayFast.packedGroup 6 0x834263435b841a142c263420d86b6185c1068507179e34d426f894d22324b3465791a9073a281a69acbcf041a141c12f844d06b625125e7c20d0a0e187a106c35b179e142c26284c31a6a0ca4966894d064e08343f24d35979e34a6285835b17012f3e30f8bcf19c334dc4a64bcf86b6187c12f80ad179d31ce01a879d8f3a3fea5c0d041215e05c47fd4945815a1efa01ac945006a253a5b9c83d1182060c5b98c730c363eea2bec17102da3d521adc35b02a62e042be84c7099613a4285850724f20e941d094112a7a045c00382ab004e14fc8cd87e51a5115f62be84c30a1613a41ad94110886113422984511702054c30b953d19c2453469a8d291a721f92694c94d15b640fc6948ff8939f273c7e48f8b0322408a2bec35b02a613348c092790afe2e3412f9411089a11445c086b32b8e193c36d84ef2bde15f2503ca0720423e240c88fc89a5305bc75b457d8c2e34a42be85eb1a6b0aaca7a4d298ece1f9491b8c9395b643a25c0c6171702142c2838d3f074a3512640ce991d7a186c7584b8186b6054c5c684c7089a34fa4e7c9cf1fd6062c7bd49cf830e49ca33ac06500c213321adc30306b515de6a18f4886b70d6c28384de86b719d4263850b09d213e42bb86172a7a35043f68d352336209c127802b004e46a41ad89b92a6a341c5c08c81063623344e78a071a52324c0f8906e9a6b131c2858d348ceb19d426184c509d215dc9668d390aee0c7ca9e87e51a831fb44a64675abde185c2bb86752a7a097c18f886d0d6613bc3f68611129a34d42bec3ed0af919d664d85eb223a0c6c32988490a720aca2bbcd41098e13a42858d091a0a185c69f83a50cea05343c985769a9b05641954d478a164e126a2d1a924960caa6a1cf6d0c363d8a0c2c1851e2935066a0850b0986185c8d4832b249634fa6a0c617235224069c88d3e841b08344804d3fa1b2421c30d90e89a5b34b44a64d39920209dc4134d37a59a1e4a69ad2cd023115de86c8d0f0aed34ce46490d8922f245c699818503063b2a699cee7031e3dfa3c9c793208134be7a4861b1ed931ce6398fd28f271e4c7fd4d2d9fde3d840b6903699ff40e47b1816d1fe11e6e696900c823333fc08c879b1ddd1fb63f690409a1f3da4820816d1ff50a26460883d02da3d8a141c2890506343c83c4d2d9e9205b47e9483da24a403200dc90f04be133400d83a111960ba4923883c8e672544399857512ad277694c83ca8e67255c4a7894b0e6625624e7cb81139e27724f6c66d02c1200e30886b3076e200c05f85b1005626e44f64d299fde060c7d54a07940e3fa40c18fa29a4f0ec4918433787aa4e741d883a110720cdc1fa4d2592a6252c4a48947298e255a006c137001906de2d981b69a3f0f5401583b52559332e0bd8fde979f2f3c6658ea102de3f6a665c171199534760e3839d0221070689081c10565346e66480c09a334a0c1ac92769a2b0afca2b4577928e100c4a24111822215da688c5ad0b7a0f4a156c2ad0561269e2249386915f0ecc4d3833e855b22bc1564d0f8482415a5f8c88505612a6e34186850d022fc2546cc31151a100c54d400d85820032686c1791191341603c8d049a170a341594d0980e601bc2654d07874a165c682c075099533fe08c8f749437197c15949dd9e7a3a1c80890371f8a40a4818813d009a286a3f6d1f31e6605bc73247bf8fda1efc4ee95871e5d243e03c938e915322a4695890f1a4a05b469440c7818e2b6a670c29d224533564098848999b083c4804ccb82fa39e25e7d0171d0e05dc7e24a07830e062c7bc428985120a0a4f1c9450822253a0e3c95312a2252c4a381c712ad0e7630b839c919b2f3c50348c98c2e2324466840713610e76a1189e287030e741c040c783422f02049c093018d0ee61dc83f8999300a404888de867f00cc214833e997b2d8489e9396964f17342e88b26977b2ef468d8d08996b013402580471df51e461d28790970300e401e80371cc5034e0698b80940f281c79481371e6d2a366188a8c995f0e942cc94e100ea15fa088c1111e4531fe1bf89ec81a703640694b8181a6037406a8e82876f0fdc1ce83b68aef3bcc2bb8f8895b72e0456d856b15ad15fe1ce92188aef0654810456d8aee15fc2b68d0698fb31fc0fa81fd20a121b6323886c98230afc161905c95bb2b7456d86c115ad1f963f28c10970315d45c048cb8c96232a2b7c6170b2231f42b790129937230c48e84cc876f18441fd83f7076e0dfa649c0db072e471a640c04919012f2e06c8bca9923184c9244b6796ce2f2a5e7c13b179d2d9e06e8b66990301340258f8e98ff412c0fb909498fb07d40fe900098f7014c100807a98f33c147e98193031e3e5263ad00d1e0a06247cb4c73a01a060c7cb486990d23c5481181891f4931be06b80cb1e39318601c942c8f6f04fc3db4c5381ae036c7464bc19782336a504d11d0dc21b7c2d5866a940f04f409d81331f01273e5048a068e031c5c38094a28af3036c841456f8b0215e42b78d069203013c48047e58fca273c0c6818b1d8930d620a8b7a871b30d486e838d219530d61cb838921a930ae103820d055930a691281d081a730a406980db1d2930a673f80d72015306660c8c2b185130c62088407151130ae06b80d11ca130a674180cb1dd5306606980db019a3952608cfc91dea063c7c54c0f9ef6) (ReplayFast.packedGroup 6 0x10c40448d19082602a2399c01b21cd0d3e289834f28790d7e088801b25260d7c9d583b686bf0d7c01f811100364a4c30b87630e66346440184d11a1234948fe82889007006c9498381093a131c26b87588e670444a91873302211d6635488de8e6702b430b803f00364a4c20983f5851225321afc03f00364a4c30b85131201071e949835f1a1e071a1adc6a9153100fe1fa801b252643c42dc85ab0222055c30b861f0a1a00fc68c83d30742132c87885b924620c7c3ed8167252648a406f835a807f0c7c01f43f58c2e006c94983f51a320aa430f43f5a67604421a7ccd5098d0446966834f00364a4c91481111a120fd43ac834f0222131c26a850d00364a4c24e8f8507022102088c34f0eb2006c91486172526346490d922509a2097c30f811107eb031405f8611076200ac4dc83f482231ccc0889043018e0e723acc34f00364e1c878434fa59a006ca42834e8e07097c401434f90da185c00d9229069e34146848280869f21b4381834f0eb2006c5189293070212742698841a5261aa443488de8eb3185c00d922919350d3e381801b0a260d3a381c86d02ae03a4381850d03691c0e00d886d25260c7c3ed815714620e0438184cb0742059c3ac4703803621b487886e10ca20c7c2d592930c861f6c0748a3107021274424877906824e140b386170ef2453438186a90a7a069c1038841111121b600d92932452185c4368d091a0e0314488801b10da131c30b92931a0e0aa2436c61714e22f745388433003648a424e8a9f089226c44369245252643c42d592371a392a7e538801b0dc20cac321865102b21de428984cc94e3006c94983812452185c3ab861f0a1a130c69f87910c2e4a4c2cb820524521aa414190871d72414c1168af2946348a441349cd8a6616424d8c86d0aee20f40698b73197a2302488c86d0862349246fcaa515461b0454f46ad8d5a1b82135c26b2035234e18184de90db31d441e4833a3c6244469b8f348eb3272c35481a713611c0e35481a713a6273454d88328d5b43c4329931e8adf28c417a8a70888717342e789c0871b05f40bd8e6886a304ec09a8f2c860304ec0a08f4e8553143469f420d91a63ff20d3cffb1ed205cc75c401b841a006c07a83bd0552083400d948302a6069a154c20d0036054c9b88c650c2e0aa43498301074a45346a38d4486030aa436d86530036083407a830106734dac3ac43018036114c228820d01ea1acc30b82ab0a7e05940b38095060217aa154c20d0036110c421816682630aa480d401b841a006c04481310a0e097c0534131841a006c0988d0923f904c630b820d0262006c43683391a321a4c1de83a50d6600bc0818677195e1ab463e4339841a548c00d4131841a006c098850704be47f2098c20d003602249078d3e82171d3419c83f88037185c00d8703041a04c4047801b077651941a8850709de059ca8584c704be243c5ac861107e210cc90d9225089202fc16581b7257e07440f1825906362334399810b071a0e74861818b1f750e360638d531d79042e2b79039206640ac629810a86a30834098835109d2059ca8588de86a30834098801b270e1acc9ce83d506a251341d08d4728ca131c48784cd08660564a8581d107190d461d0922506a2342441c922a8263006c30b81310e0746a468c41319aa213a4106916b2912141c5ac946502620b2c4348c9282633544106801b0a0e0f541d084f916b251949128d1f09960594098815901d63064434894d203a425c82087031f693546106801b258e13bc8b58d508e671ccc56d8ebd208a354e0bc8f6c9aa318441fc91a9137131f61d294e08037006c0b3820c98eb32040bc857696b3142c30f401b8036142c2748507041a5194a8588df16b12f768d483a5229a35125bacf97031641ea5acc86916b1237e8d4922b245a49140388613043a237a5acd5911299006e26384ef16b2056417e87ef09be006a5acc61f16e90e3663e8eb920823ed47b4838d273d186e26f834e886320f45ac8c750c362f7219ec33d0861353e0bc8e9885230a440194d43a9ce0caa124c31104912f765ee90389a1b4e1c1ed844909b9172e75881791ec50d3e8208eb921b234347b4420d8b960d3c0a985070a1613a41068d430ec6069e1ea8451034d071e91281c69a8750443f28617235234640a98d4309960e8497b8c929a871f948d49225192534661d28d070b2e082ca5e494992ae25244a08109128532468d48c9086bf343c692434fa59a172c2858507069e343c274876306bd0d3e10685cb0a0e0f541d084e90a160d3c68f8d0901821fb4265814d0b96142c1afc7e512990d3e1ea92830742185c1a783591a3253843f6839d1d7a41147b6835f1ffd172e2e584c69a5f05b40bd8fe092a30ec4a764289907a2304144816d1a5d239e22883d48e671ccc4a885d312b122b647388ac9a83147c49e4d3988920f5a56ec17302ea3a9a2e5c20d09de0ec4308921b0c2e46a49669391244a172c0a98451089a15fcabd83d48b97185c9c8861f093a273c56d8add1eda3ffc82285cb02da1cca69bc1791cf934d675e8f6d208a02647ff4d29826a05047cd4ce19f763e5c30d8fac9797186c8614b6797962d9a4d3c5b90b5603944d34bcf85860b048474a079f4a3e4c15e8f9a934f269c964435b8f3a324a106ca07041a141c1ad8ce0940f08342838d28841b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x436c8608fb92132222469481250e361cac0d6840715310d6e04c8483063e20041ad416b9f7641146828ffe822317c42f78ae681df05ac18988ba813302643b5861701de02646c286470b5a148c08846239202422204cc0ef1192109c34d80990c2e306c961841326261a5c18184df1836188c3aa9104920347e411d823f1dfd010683a8f971e92010483d481990321afa464c0990d36055ca7e47839eba3abc0b98fea868b0d147a447518ea21e0c0c881931da91e0e77181951ef51d4678a8fa5031e3faa34dc0ef11a603bc3c184490896185c04c869b0ea1215e1bc860c8f070c0c3c147518b221c362f381108d371a5c34d435186a21c1438d8c0f02421d440788f348d87275c4e9899d05c6261234dc32b26f60a8414a93930b5e4c6a229c9091ff90fd66a78f488133335407783f5089a02642298857107a548c34d445381de0fd4670844d0aee12f421384bb0896320454f847d05ca23040b9853116e6063c0c88c1b01c23c521fac09909b603ba04cccd501de026454f847d08ee215c41e83f508961134172869a87eb338404c885708a6485c63283f488a720f40c4818b27563c521fad1fd07e9034e0b988c0813303bc6408a9f08f611f423b8ce10776034c219844b097612f49128449089a0b941ed85771182156404c8173107a0e742988c1b01c21c32069c0ef190211f423b92171836034c22984dd0d860b923c1c4dd01dd1cce3a880b70e410dbe02686f300b61dc43c1833127020dba34dc2890aee1a6c06c85788d3733842328b7317b9114e41e846516e623040b78ce1026a03c434d81208647324c6db40ef9c8603ba0d4c47b1c4503be30b8d3f01de0e940ab84cf084e06a460d92c308264c4c34b867705c906a630b8d3f01de306c20986971a0e185c69f80ef18364b0c98980e106460e940ab84cf084e215c53881a9165a0fdc464432388fa11fc07788571836038468381a988ca299a077d0e708fa11dc0d48d3f0c2e03bc229921723f903be69f847d1a0e03bc687832281df11fc23294fd02a6056407746599b4636fc6c5935d1aa906a68738d3f0c2e11dc23e8d110352114e172832b0cee4dea0d4c47d1a2206a423b8d3f05e6071c191845108a61ccc32c89cb10d62402191c47b08fe11dc30b832314e21b1463e84f286471e4c01a41a9a43606a41914d119a7e3534a7e40ef8f2603ba683ce450ac931ce97595908e1b3eec793818f1ffd1b166938c7288c303ec1de4323a4ca185c38684bb084e19cc36284610b560d74015802f006234fc9898591040a0c8a386c6170e1931ce9898c730b2134169ae8f2698e708148b94b59a17e3ed40ca8f2094cf299c0d38c7294cf0eec3ce8a671d72421c5ac8f2096e72dcc66ac47f153d299e7b487511f6925664ab8a6712b125064ab895b12860b8c4a04a678d82254a002c0d700091ede7859018851b4b14146413b82761eda311c50d14cd1056311956e82d70c1420a4097812e05aa092c135024922762e8889c999717349e345e983ea17a265ec13327490ede07283b6995f053c2b4463d861e18f23bbc0390eed003e06e800e86471a5c1914c9b9cfa08b47e54c939c1a061c6ce4c75a0123e4c0c48efe97e70c5c18788ba97972f2c85b42e585ca059a3bec1c71a650c06819877d205506a63588bf30ac903be68790411ed23fec69f8c75060203bca7e81a9029a1cacafc8fb498eb036406d908098cb054ca75497392e6257c171895c919343640d388c88e1b553c69f42719ec6424485b80411f5902e606780b90e1a09c2629d07b1f2e0afc83a42e58d6a0b925eec7510e361cac5b04b598e3a1c848dd870b2b2a099c3d44af3857e0af47c84337aa864e1c2d783368e03035c3804a9fa1b64e0c84446598cb219742b24a718cee4ec22aed2890aba44c49e649c385c62ff24dcd1551363455c48c49118b5616cc12c4901938617c44e089c3137e17349fd488981b6033478d486d93160b8c4d148419fee3d9c0b6903c900725644ad89570eb31734acd47339a2215942d785c107a51c0e94c82f0851b07fc0f3828d055d18861d8876707a515f652284151485156e9da8620807f3b0472c81731db9006e00d9485007d0d3e770823d1f9d0aa69069042838f410475c816f1ff500fe00d81c70c2e00fc6848d0524520a0201fc03f089a1cca0e3c01b25260e0401f8153093a185c0e384c71a0e156c1a793710552144c26a943516e61d8c3ac455b838e342401f8153284e0d3a1dbd41b27410d3e01f81c7098e185c00d92931a0e32041548513107a520c460816f28222dcc69242a9838e185c00d92931a0e0aa4263420d8112156a0e3c03f089a114c228801b2526185c87885ab1a7e04461d2952d0b2102a654690d8807f4b34088801b007e02a491480df038e539c10641c7869e071c30b801b25260444054922901be0edc073880309a234141404431874a45321afd0450afa332c79a434f822254f405441c7822202a4073803f00364a4c1af81c7069e43ba0e3c01b038e0444054803f1462539c08c435f838e0444054803f00360d7c073801b14624db410641c78036071c01f835f8a2643bc327929324521c0a0e3c1110152539c1af803f0036185c9498d19093a071a1afc0a90222039c9b6803f0036144c5468d2c815300fc088835f003602a4a4287628153006c94986170fca) (ReplayFast.packedGroup 6 0x7b41b3840b07be051437c87e306ea1cf410b82190212076a237c68b050a0be4184833386664d84237489d8d26474a3d3d5dd0f4e227215cd55f0572119a5efd29510fe210a5eeccdb039e32723ccc0d10f324d325ebc56b170d25ee332897b2bb1291666d8a4519bd2f4e0a9857e979750bc6d648db9eae406c0b68fe091a3236c7fe48bf91a222fa484c909215d23464688e8902f6399a5e0c44d215d2c5e83281ff209916e632f8b1681ab501c2f18d38819f3abc83d80d517810036067800c817744fc05d45b18b6216e43124bc38f860a025e0d07b1f4a3c54847800d20d1016602c918697072f2c83d40d38aee034c6404b73889a131a5a8d0bf1f6a425c84388911ff51d6e7d8903b1fea42ec84982bf0eb52cb60f781f920b5226e323865b1136000237ac00106821bd258bc87f05e10c2e618830a9613200c52a4ae795ce2aa40c88ed29207240c7e448cf919e410a2c7c58f0b1a01ea0dec1bd269d09c61389042810702040418e5a95cf064c5544abb8106064c1394aa99e263f9c0c78fa0951f3fdc7d98191217923761d188dc917b0c4445e4471951e061c2384a8f9fce063476f4a7b84f65392533cfc91dea064c811475b9f621d6c75a411f857e047a524d0c103163ee2513ca2714920bec17c8b1694932d4417a8c4a948b30f4514c2e317f5289e50594cf12d5028e0518c4d14f60c545e94a25893e27ca4ecc9e5094627624a8c20f10f2254414049e3a1c23ed423590d093af53ec17c8bd717060c4c62c49d388d61cca4d4c74d19ae204a4cec65108b125c64d48a2105ee25c20adc12f02b5266618a830f130126368578965a08205f475c4909a08205ec7b44839907233ca42ac97d10aa24224acc95912c925d62e685d112e910f6039843c930b29045858307163d259660092e315d52566600830912b122e651f830f16390cde45e88b501de22e2172c33705c9256618a8a8092373ecc161906c917730d445d41a39552068c55d490992b60c444cc48e7a8960c5c4be44ff89fe2592470c30f062a2f6a46fc2f712e5166e4d6859b144923268db88c915092336332931c91930c5c5c2443f887e2bb2253c4a711b122a62ec93fa911303d4ae74839961232e241bcaef150e29bc0848ab289c7138c51348039492290c0848a448efb16c42dc862a887f10fc542472b978e46fc62e470f9fce3d6c0b98eac86df181c1b7921087f74eac055808d07f51b2e95486788d8b3ff475d81731ed5186e60f82e317bd172e7ac8fe502e63aaa2cdc59b145106e634b81b886a3263417189a4866f0d4418783368b17162c11d823f1dad162e76d823d1f9915b6761823d1e89138e4f489af0212266225ec5b50b5a30dc3124453874a18a2227c6030b1615621d5ccf9075633f2225c3a50c5910c60128023009e01440b288a9115a20da1b7d4d707f10d46540830d14a50cde18b8b8286172a3c2008aa085cb3164575830b178506a600083411c2a36e47158d3b1b3e463c6c340999602246a01ac099006a1d7429085230c2e0c6c18f866f0ada000401e85210a46185c2328dd11bf236f43378e2f03ee05040828bc108220dbc0d48e48849b47fc126412586a2410a01ac3030069031e26f81c681873c847da8ffb26ba4102054c2bf1e9d00d604c831b063e02a406184bb097a031ca9e8035009e238413c925509be410486c90bf1ff6071c0c389e2806b0f7423284df2082425c85f8eb91e420634a4580350e1231cc38f81251f69031e04c80a9018612f425d8433063e0c6c1dd80c7009e23846668279017e4c5c91293ab24aa009c172936311cd0b9669a8bc115b60e740d091e2818f02a41d880990186109c18f8617093a031c362931705ca11fc23e847b10d224941fc89590aca113c68742e58152185c06180c70d8a4c5c1d88099063e12741fb83fb100212042db8d0d12b21594a738d0e818f0eec04c80a923aa030c21384bb08660f7418f861705e61194224844b066e11fc23e847b05ca21a430687670602200c218952d018e05aa19bc3b107ba185c23283f707f6200494b8483090216ac218952d05ca06b656d816a8187026418f80c32a7a138c82090bf1c8a1c3c23f847d1f6a1c540c595910069030e04c80a9063e0c6c30b80c309ba410484b90bf1c8a4eac19b8d0d273a0f5475c847f074220e43b68fb522d62bcc3ad8ffa818702a41d883dd01320c7c23284dd1e42410485f818d018611dc23f847d08f63ed41fc935d089e3fea061ce4507ee0cdc4a6848129ce1c5468740a981320c7c18d81ad2a7a02a447080c316b648b422940c3809e12ec25e82790186023c26f877c815302640d6953d063e02a423e84f30d66159430d40a9983202a44008a8d20724364219844d1ec6172c36540a989c62004054470f89c6439a34dc4bb097a51fa0d6c099063e0c6c0d688e10d3612ec5ad922b08a711f423f84528d3702640d6804f2336209c3b18279097a137468f445389ba3ed4820909721b242fc7fd8e4501b60afc38a8d0f0e1d0d6e22991e286a33dac0bc8eba84e3061c86041ad81320c7c18d8617035a11dc23f847d08f60d6c359911d23521b7c2278d0d01ce0a040f485650fca127423288cd04e20d4446f444f8b7216aca7382e507b20f6c22784dc86b713cc0d64351a4e2101c20583512b9106b604c831f06360d6c23288692086)) (q (ReplayFast.packedGroup 6 0x2cb49658c00827f2b4426f409584fe16ec2d9858f0c49022e2dd85c30b6602547ea8d47012a170c2d985bb1faa001c4448095171616ec2e185b32af206fc1e7808b1a3a4a64038807327563f5417e80070fca0cac1508541192205b4a8882891659022e0df8b8b012a4a6403785bb0b8616ccabc93ab000e299435185bb0b8616ccabc8fd506064eac3f283cf16ce0bf4179808b15aa1e6c02b816d027e25641368d58827f33fc48184fb1e821e8409f87772075299603785c50b76485c2bf83f929dd22260a5832a837f2e2c68740958b8a16ec2e185b305fa001c04a8d3505460a7497588891aaa535c0df86df0fca1a540e38d4314ca1bbc6964a6594ca2db43ad4d559a6a351e151832a911316ec2e185b311112cb66009301150102562e285bb0b8616cc69a82a3012a535c1954095800e170c04a8d35053a0c0c491866105460bf417992eb02ce1f9433e832b1a5a2cb40df86ef099234ea6a1c44d2b0134fe013812e9a6b0bf46aa4095838e0bf42dd85b30b8602540b180f52b212cb66a38d60942b2cb450a4d25a15a3d940ba8ff494cf299c0c681871dc5347630285e31faa18aa5bbc47b26b52b46a6d84f290c321845684b71858e24223acc75919b52b3e6a1925110d128b669e8dbd02de3682264ca6f145a29b42f884c88ddf1bbc15f82bd1cda3dbc0b78f7c8ddf2b3c1608e91200a05bc7e640938b8e1bbc0494b6d94d6128c5304ad396ee2db42518b70959f3e0c737816f1ee5295652a86850d162bba52aca6b0cfe29ba11eca4314de29b411e8a2c947b29545778a3d047a2bb254ec4f32422137a527d5ed2b59048e09b8d35024528e669f8cf31467425c870869f21d1218666d8a4f15a628e44308ace9027291c5528aa1154628cc4308a9c8e7b46a430884eb07620fe436f88130e792b5666d88690eb32b44569875915a9240e4818ff4982741a45e78fa48e6713ec92d873291b7236c6928d1d1e8110fe6ac8837087e176c26493fb182505b68118f5d02da3faa6c3c58b0ada08ec11f816d1dc936164808a4e9b0718b49ca862a892705242494d81a42e306a6bfc0d319e61a7c75e8fff02e63db26bcca8d06891656315862d0c061652006cb59001935ce24884929ae300d44ac4a8d8ea224042be80ce90af2a3456840c381be11941ee81670186137c26e82e5220a215c0b54d6f806a006a6b5c0e9083135a675e904502de3ffa6b3c69b27f935962c183b110260dba6a3c4dd1a8e137a5decd2f1779358627794d909e5345e6798d1714a5357e3ce800c916f18b43be80e100e201cc27984f122864d6c2ef88b69abb13bc34a84272bfe47d26acca2f148228b41718a3c9aaf4d94277473d8c861cf26aac167106510a62148d18807f1e7401f4c638b221f941448ac695b70394acc41ad8d2a318c435416b8b2206b2061c46507ba030c3f2846507ba137426f8857220a16440b58adb138633cc5758ad90ba623326a9c51d1a3216426a8cadb0d3e33ca6a7c16709ba1e741418b089a9b0de44f04d478b06115cac54d45961220dc189830d14b534ee6798c0115d60b8c5404d398cfe4f5c35241799eb605e480f4a2394463122399d02f1e823bd47c592710e6640ca69bc1f503fa415269ad08f1a670b0c82f4d2f9a5e57d47e44d2f82e205f473e4d2da02a3f5c0b78e9c9a4b34bc0ba8fc8871b09ac1c68e8d02fe3d0268fd0a71d6205dc7f84d1d82e23cd268cc3590cee117a04bc45701ea025c1eb4c65a676069a54fcf691ff605d48574481953e319209bc1370901345e480920689f713ecae88ff4982335c46d1816d1b7d2d76480907b20b609047824abbaba62d72331d3ab0d8900fe01f8e9a84e7198c0ef422d8b66477204ecabb013a08b41398ec89577393c55d8e6a96bb18ac31686032bbd198e33181e6801b3ed48379097210e00347904b0b95f62c2c0ec8b5c83c315540f04af398222bcc7cc436786ce2f1a01fc5cb1d2e00fc0fc8abb04e601fc73c42d1857e1a7c1684d0d8d6a563a666cea1199a3f6a240c2bf024511e62408478827f04fc81a8391204904fe1ca838f204d04ee09d813f1a1934467f181771d513436807813d02823cea683ce571dda05e475f4d05a87636b25d8c56b0aea2ec266fd063213609047844cd7a81a4e6a66ad0a908d63e724eec0e713b933360b98f5099973d3c7eb81731d392ffe650810917fd32e62b593b922b2332a62ec2cb18811bee33286fa98b30e0462c4bfba3424cca4e3cc5d138d0f7e1ef8c3e970b2fec621436786ce2e1211ec5ff099102e611e80b8992741c484c8f25001a3ee2640cbab19e20764603479987c21e623d3c56b0f4d31f630393ab23e20fea632d24119e531763448bc498b346ac1c14c4d8bbe18aa592c66527710f662f183d89017202c99993251649312e307825c986b2fbc64c8109198530c6644810917c92bfe59282e315fd30be65282e317d5303e6548a23944633ea5fdc2e318012fd61718b02978b19fc3458bf494eb29d46344bbda0363a9c0b78fe0970f3ae4857817f1ed1270e5de8d168fc746dc395473d8ca2117a37cc6650d4115163368665185d102e40e951d06550f7e4e18ce486cf2de41718bc4868719e43a7933285bb19fc99c4219a2360b720edc51b0d561734332856b0d020d0c5c3881f103a1f643f087cd2ac6151430e955f0d42) (ReplayFast.packedGroup 6 0x475a185c22712a90a6e8da87e32385050e0a281431b5508f66d981391ae9086e02580491aed07766ee81eb1b9102f65e5942f1b1a05d46ad4097a876341469581771b1900fe01f80970c0a1acc05e80e7015a178c7ea41d1804a018408b41cb85f628aa0dfc0e713ba02b204bc009000e1b1c0df84dd012d0706551858f14b906fe01f8097017a06fc35886ff09e6137c32b80e7000e09f49d5920f124a1a6c1b993fd022a24da0dfc0bd012e00fc073953d2532536ca7741418056527a04bc009170200fca7380bc8117059c9b59138807f00245de803f0012001c363808b09be137422b81b72272025a067c2f505f62a12062c17102fa39ea05ec0090651027666d89130ace2452045c009131900fe1c6800980120274657803f00120274155808b0a42148c2c8800106820c7c051ca0f10222d0a04ec03f0a42002432e8527063a0acc96181d0811700fc2d68009063e16d4315404180ca018c2364009807e000401e83410c9e16d432e85210a460bcc18180410b220274045831b0eba1b7c1598439286a36f43378df91ba2283c219810513860e4c69b814100121fa435f81cb1c86205c39b943321da1eec895919d0b09027601f85210a4601042c88001007a106c045831b0eba2f846e78d891b7a19bc6fc8e11009204d41c98d1481170104181803f0c9e16d417986df0a42148c2c884390ed619bc6798ceb13862d5c33f85f6808300fc32791d305fa16d42d680410c4a24b450f80a31c21010601f85b50b5a18aa01fc08b001a16dc2e086b3063e0c7443b8da31c2637b46fd88911b16214437f84f301c2123c1fc400d81160bf418f831d019e003407093ab23024b0c4288c1b083200fc02084eb24421d5a020c16701c2106460d88512586460402080c5013a02f42cb40c5837e0c2a05ed17327520244adb409da4aa031424491730b2d0106070841918362144961804f053607040ee84f31a9a02f4216403f807e01043ab89112ba501061f991731b0500fe316829b157607042aa81dd0bbe27840e88a1a801b022c067831f05fa0c0c003803f001a1a548d49221258607942498d4f00820a7498d4041a352488496181e505fa059c34a86df09d60c7c18180071a9e357460d8035134e039427d84df0b95003604580cf000e086c04592c3019e0c7c006809d0082492430a84f28083095c02980070d2e312c0ee821f085a2784330828f06ed003604592c3007e0c0c18e80cf063e0bf4179809d001a32bc14e814f0082059c3a88a8d14aa314c11e404183ca077c01694c2801b4b0c003829b142a00340b387511af229546ac8d3b00824cec1e78a3d04ce47d4401429b83fe342c0ef409d81160c74067831f05fa001c60d9137006a11f42b280e50536059c04e403f819e536401f421b829235ca01fc08b06060bf418f831d09e6185c9088167153a22dc99d8851083200fa067c08b063a0c7c17e830309e246a406780e123024b0c30f8419080e165c10d87572b6e184c664421ba35207049d5804f0c22059cae384890ca602f412c82b31472086c26e84df08520742067c08b09e246a418e831f05fa0c0c8c092c30c3e32445c59315087e32bc06784078c0a360a067c1e50b2e1d44185840716da033c68b8a0718a60b0c904443f887e13ba244c0d309f61e0a21fd2c31922187c8d480072b8e4c540e086511a9e117439e84de880f336c2038d85240d101e2038cdb240e24045698b99023a281a203cfb11e3e065485d43fd8dce515a1e5c31f16a10c2e7fa8fb12176424c4489084813b1d446658783068a35643738c9b112202720dfcd7f199505ae9ed8d82827f4e9c38c83fc812718142f18111253e024a088c3ed0c0e535c31540c78922122442140c38616215a045c1bf1716031c0458e450606137422686b329de4bac1ee86ff08ca195c326849907e21962045c007037e0a741818407124619846a180c717160a8c04592eb018646a443586db258e0f2c2e385e30bce16446b489cf1a5a35443ad40c3837e4bac003829d080e350c181892305460cac0638b8b0556022c17e82f3027e273c08883cb0bda10fca7784f10c2a030a088c9cf000e198433e8d2d09e2119489489e11a760444264843f0dde53bc882876d07ba05aa203c1bf0546031c5c5808b05fa0c0c17992eb080e46a42e181c727561f9485f90411ff6425c7da8f211a5223fc15f80cd14da29a46008a6b295218363328cb88b870bcc181808b037e2e2c06384071a3a071a203c4f329b6071c97593ab09e61f943ac86e509522f4c31040c797160c0c203953d018d101e6a381be87a32bcc85f4295940e0afc69940978bc6025a140c2bf1f6906fe69a93ab05fa0c0c00382950d6606fc0b385c32a7a039c90789dd1a3a0f441e780270c261844140891d2816049c3f28861102605b467f840709f5170e17e81bf02ce34d414a86b32756022c00385c31a3a0f2c1e883cf0c160cac150814b2726318a2e1c8d3037d15063028c4c852b34d417e8303000e0a54a73953d241e343c2a0816d09e213742138d7127f9150668780e7000e09f427884dd084e359a14acd3527560bf4181800706560a84169829505aa170c0b38b6709be0f441e79393153a05b46088a67014625640a5860d0512150427a460d99fe44a489b87328b87059c687458f94e60b8c55345418b2210f443c860c89f7))) (q (q (ReplayFast.packedGroup 6 0x1f9211ec5ef2bb507769e581dd277108ce3678bf2817702b4a9e8071017507262d981c8839f17c4a0181cf22a508c6144821baa7a20ca0f8c0010b225544349947c83bb0be42a241cf8d1229820e2cab918022ba45578761150106be5488403154506a69dc866d0cca27920c4c67f19d102ee16280ab015a095c01480ba82f32a0c1848a6a82bb05742388fc703263bc20aec471203d051e419816d058a299a0a1c83301330b1404c410582f23ab2051caa508062a4a050c93b135d027618789ac81331f94096955d025d025e167827280eb0574573406180f20182023c047014101961c4843480c70c7c587406180c6220a02fc68d0f59014e1c588748097176c497404186a2336a002c0ed0312513a000ce430c9e196c000806500be018400280410a1a4e14a2d849a800b0004025800500e901060008c170082015402980510a4638ec6c48b011626388a03ac04100aa0144327865b0a42148c24d8675106a23e447888f30ace391a002c04b0002010403284ed001201d4a1c8005065101d6020805500a214842918c17143e23b404e89c480970004025865b0c9e126c030802500ca1454265936309a250a4218404b800201042838065097a012c3b5805500a61d7404c404b982e010402a80510a42148c47a892112622e544e240038d8e1642000ce490096000419080030bed000600084ed000616b432390ff00ea000c0a381dc80eb012c00180058cba148429385ca8007000c00484ed0003012c00188fd2302012c2d68647000243fc47e839f125a0ddc00185bf0cba287c2e1814705de289c7008dff1b22001404b83d6800b54f49d583bb1a9223ac3cc40018606012c001831f125a00242908a1f096e226c18d814319b6073c50182f30ac6098c00081471416174c8f3881f0f9e1d0ca74896b038a01d411980051c5d01d62908a030ba6336c2d18213042a4fec4bf89a5266a10e2025c04b000616b43238075035243fa025c075035e012c00185bf0cba051c1778bf90b5a16d4313876b19e644ac15280a3020a16b42da86270c9e16fc9d586df04ba38244eb8e10828f000c37b862080db31044b782f71439012e03685b50b5a012c229821b0c51012e0f885210a461644025814683e301b400185b50b5a00240f88453020a086e32e88a308d907c629085230b220412025c65d009506be03a800303530024082c5b50b5a189c659406d913616d42d680750c4e01b203ac5b50a4216b42918c3a800716f4001406d80020d04472866f0a42148c65582b2809716141584003800616b4323930280072194001806d25d6012a001c06d0dea000c03a84e1113602f607a808a80eb08f420d806d00060ddc27c8001068216fc32e85210a46149c04b82ef0926041403a81af17c2086c0d485910c2e0aec05e84c91bde07d447d41a98b6a16b431281f10eca06a20d7c0970b7e197417784f909260a94118864f0b6a1b7c21c841b09f200041a085210a4630dc2c8839f0c2e1ffc6be80bd12e6132447d81c506c101d62da85210b5a148c315859100e90416025806d80da4bac03686f7000619742908527020a4d3c157800300da1bdc2da85ad035e189465981dd9b7a38240b88da0835f000c03686f7020a039c0a885210a4616442da85ad2b621344a7541058b7e197417785b50a4216b4291862b020a1644152876b275622b40d7876512e238120d7c5230a42164451d8ad9019e14aa05ec0bd091206bc3988781083a077205ec001007a016c8e3879f083a36c2036c003017a091c07594e7113600041a085b50a4216b4291862b0b221dac03688e5056714842918cac80db148c29085b50b5a18ac2c88e051c6e36e4715806d1ad9051e32e82b4817b000c2df865d017a0bbc32e85210a4e172c2da85210b5a148c3158591085a01d63b5897080070ddc27c851500061bd402580750eba0c6c0a182b301ea2f3460c84e108660dcc0a3932308ca123c1c98001007a38ec6e88c551bf10dce32785b50dbe1d7432d85ad0a4e2f8410d83730c4a12f41cf8499077213da1b9c377000200f429085230b2244ac6e791b11c750ace001804b00ea0c6c37a84e108662f843ae8143145a00047178d3d087e001203ac2a30209012e37a864c800716d42df8003009613441518105112e039ca758be100ee01d425e8261112504162da85210b5a148c315859118ed012e2da85210b5a148ca9e862b0b221dac67982a32255000e326865d00061d7418d82b280070eec1b9837709f200041a085b50a4216b4291862b0b221dac679912b05422c4400181050096247c4338dde820b148c29085b50b5a18ac2c8876b020a000401e805b0f3e1074717464d91361382310c6f509bd14ae0008dc50a5638120f8c62103fa07c46ea46219bee07bc6ef45f78cba2e7204cc001068214842918a0f0131172e9a782b4846300042908e091c9a34f41188dd0814700041a08521014516f62838e4887270e4c5f38b8e87af00041a085bd0b5a0f5c4db8a2711d1170e44d84dc8b0b00041a085ad0a4e08240e44105820a36c406e8da88993000401e86f3238e46ec6d88d8d295a34aa249cdad1b2235ec0c18001068236b44748d310dfa3642244cda503d6369a21fcdd103d63782216ce031c0a20ec6b1423d987208f20a1c14313aa36ca1c9c04d008e352a1bbc001071e0e447124373a882) (ReplayFast.packedGroup 6 0x10244ff4189800a028c50084691402102c0a1c9ff031227ec0a188292311001629780050a2906be33f868b1329050e37489fd25a226d2079ca0113fe0e1c4fd4005a2d6026405184f9000900ee2d985bb0c49001600086b508aa115c219821305fa4b740a5826910aa507c01d8cb729ca306478a8fa5204600147ae403b8c5a0c2c41e857701e615e401d40a389c2028c0a181a589ce14520a1c1430a29056e55a8a63158a2b1c1448ac882870264051815b09d24a0c22a844502861a4c30591230ac20b2c88e926e8287059c22b81431066086c0b682c50f360cac05d92c51b0e29320b5c6050d26448c2278561223a4b920adc15b013104ae565880b102e43b456383f3039d028e28a8361048e026405184e108ae04ac2728833015602b4a9e802b00e601c41ae816b0bda2b3419482f3086904ae27b88330c0e0b6c2d795b081470d841238099034a13840008457182233fc41988db043602ac05682f30f36009c039807100de04ac2728d3b1ab208c45938619035e028c1338b6b0b2e4fec52c860f2af104ae0958acd056634ea1b0c1a502cd050e0b3845702850b6e0008607058a56c40df89a90ecd09ce18a831716dd067e0cf8bd4848f14540d2809909c2115c22a800102ce091c60888330286124407f812700de02b20d2c1a50131084e17e8844834b13840adc45705fa4f9c1c6409982b627fc0ad894d02b6069404c889d042627f43328249934625a40b0898a842714542749185042625f44fc89eb1392262c10bc5fb06d2092408e81d9042d084e302825882b7056c1098aca842f18fc02f42138132069427086050dbe190c328837308bd056e0ad81a5013213848c2836102ce09cc545415b834a026428a84e106c2059c0ad840f23520b6c0b483770426293488e827b0c861944218832884271804109821685b7461416d44318546117a207c6050bbe150491b858d2b6209fc18d91350f7d056e270836108da056c0b4c2fb0861056e04c81a50a2a13a48c291a902d2138454c8a4d0c02084c10b85df02b648da10bc5d91592199435d881f081e205a109c217042628ba0adc15b0a8111b60d2809909c246141b082da86ef13a454c41a58a2a06941bb84e508da27fa204c40913fa199435c881721da19e4361447183b2084c2d44377834a27fc04c81a506ee102a236ca0113fa19944e4867910521ba491389b4881728040c4840908da09ec316856313fa199420586b888db239c46689fc8813176c2ec896086ef0d8427041a586ee026428a84e509c206942048acb08730bec51b440988122b3221acacb086a0d0c5644435951222a4551440995962b241a18a98834b14548b784e5086a102421c8cf90cfe322c5a48c6b05ea17741d481a488730bec60a866516562c8c33c874f244d10262048cf90cfe31ac64585fd07522d242ee87eb034b311c46a8213261e20b40d2955719ce4f6c677440988120d0c405881721da4c445f2440998d21024ae985df191217f45a38ce50a32479c40f8fd1176d10262ec8c890bfa0ea45d38b47042610e428286310c66102221cc81f102e206c8768639261d10d628a843909ca33f417982fb086a2cbc9f392dd083e0a2c57d828d1616545c0598ee502fa394a21cd16f09ca33ec67e8665191a31b42ec83a90d76207c40b911b169611b45d592dd087111b610981a52aae348a1bbc37709c110c617c8a2e885b0004162953d11121f921bbc09906c2059c28a84f708624d5c1bb842c88a7316c17a8b6286ef0ddc0a3c1471591110e17d843f85f22c521bbc377058a02b4037812b0fc90dde1bb8832885b33f421a842d102e446c5a58acd0873312496d8c06885b479c2168b430bba31c221ac2fb14bd10c62ef93db04a6450c0adc58d11024d5c08a82d502b510b635d91e70cca344a20ed15d10d1106e17d8a40881f0ea42ec86ab1062555428c8ad687e7298c1898a4c84b309ec10e862d04b216945df43ed970a33da1ebc98719190f1e17d82f91635026604c8cf5013227ec04c8cf30cca319c2ec8515158e089c62182f90d76205c88d87b518010b6e0b38272813302644ff844313fa26d433293b9103e1e543ec87e1070e280428a84e909ce27244f587f705b6552c4f389f8870f27f4332894d057324d44c542898cca4ee440e87cd0d5617bc2b582b9070d08f6340823c833b15ac8cf88d4828f1f7c53c409989c210cc27c85150132241c6358acb19f2242c2e7814708ca139c2728cfd19165764201882d2072435c86287e1033a067c1c883750b02552a0a3ccf918d61454662828909ee0eac56581470a290a262748c8b08060ea420791a919dd051e1bb814722ba00040a3886905120b141f983ed08560e3422f8d0d0cee17aa04cc51509c2026427383b906c2059c4e792eb028d0ee6564897b15990e4e636840319190dce975837282df10f405640998b9a145404c84e906c2059c1398ac915162a6433283a908064ee481c8ff1103e05bc1e3427386ee051a04cc5cd06c202642f88273159229e417c93fa84e7059c0a1941104e502660b38acd18da31243eb8ff11fda0f0c04c8e7c86ef50441b9c869104a273a1b0d35705fa022c29743518002210a159cacb04e7059c1398d2f05f20b143f28a78849b26c48ce40e38002038c1264289848e465c4344273a796205c87691892bae2f12123c833058a)) (q (ReplayFast.packedGroup 6 0x310c35880070606572c58a8c3f03e2027c2ba835f11323a940628e8a86870bd42ba8fde83e307c421e89448683001c358922906060c9c216814b1ce639dc0c58e6a861700143f782df800a579c00284d509a60b7c8888a01136a27f44a689fb1346276c18791ed2b9627da16fc4d509a644440b3830b05be2a2c6348c67183e19fc171834285bf0c2c28a816d06820b7c33f82e314c60d0e2f887eb16050b7e2f885cf15920c3c16f8cc3168e13943f582f5042a322431c86d28683311461695d9105a20ac3e7878b0f461f34aa98c3f0bca19c4abe8b15186645842728c26861729fc41c851519f6173c6548c490d5e1f5c18584e516960e4c64682151b2a457c2f983a90f190c2e66393dd09421f44a6942df921a2d1a16dccd521450b365428aed15620424536428994b631041448a82857349543a242b386360ba2063c2fd0651000600080c6854f00046b2400d8002003201fc001007d0a7e000847884b700045ef425980020a7a12ac0010ac909260008a08848f00043aa423580022812118c00104b5052e000814a8433000433541dd80021c520e7c0011fa9071600086ec837f000412a41b98002536a081c001020506de000947c831b0004153418980024c6a07fc00101fd03de00080f682d700048944111800244da02fc0010b8d0176000866080331aec16f881704322dea002c00509a200644ff89db00be01744d180b39316024e08489fc80bb145427389eb09d227244a691a9131627e421186912292017202fc05f09a2276c4d18a010cda262c493896880bf280426889db0cda017c4e489fd0cf220a4374922312d1017e4a685150d6a280426889db0cda017c15c89fa80bf134427280010bc613dc02f83b129b6181c908836f27b6277447181b680bf00042f184f71aca181c4ee92108033017c00c800509a2024c6538097988e140c67c40938a2a025c0b384e709a2067404c809317a206246014099875a2b22049c00109ce13a435984d1023a02640c68c45184e1814afb868f012612840b581bf016604420cecc35186506363368099188a310c99885cd24b105ae5cb809916fd025e2688aab185a32945f582f917f61ed202fc019000a134404b851509ce33149ac851509ce33142748c8b2352301467796050bf20da402f81d911a9025e00c80970009044676794351a0d025e28a84e709d213448d48097156a2aac54c8ac508420da42fc8ac902b6128429d85630ff9025e28a84e709d24b7404b40a389f6071204bc52f22ba49144344019812e2b2c04b83ab02d6001404b811123b2322c28a8cf90cfe56fc41687d90e9613446028019062a57dc0dc8ba90c0606346774019814633e4602819d003233ba0dcd5f717521a3c9908b48831b4d045a4409782d6025c0c68ac91532069621c8342833f2b241d68aaa831b4764088416d87da33ca04bc16b0222001428a84d109ca0694afb809702ce08cc1b9816c812f57dc27283c109f2063404b819f0bfe0c5c16e86d7119a20b4414859f0ba61d2c3ca86e90d7a0bcca0681cf01664b641f4826306ca18b419681b90ac60b242928ca0839f32149ed8c82833f2dbc5d1831527b623342e98ba0812f178c30b919d105a20a43ec86e90a92141435e86b910e20bcc2d0940d012e2bdc581873903b215c42b987f92012067c83541a5878206940e785cd0be2077431e8817113e31120e7ccf3190e310c17c8342834b089c49a93b9102e43b4aec8c02831b3294601868b0461006600086970d6a001c96e82fd0516210ca06888704060064894842f24da0ef42af937307b505ae67e800509a202c4088851509ca05ac67b93b9103e20743ec87cd19f632a40588a230002001c5668c8d0d6a4b74063828b05fa2eac6039129281a545c10180b30d0a577463a8ed519e20b0434b90f90abd05ae28a8005022200042728c8d159a57dc5d580b309a232a40038b4b05f6176c4298c490d6a0a2c17e940d166644a4a8b8ef903723202088c0050a2a13440b58111194e33145658cf9084212840c68cf52bee2ea42ff86d91809063625095d9059a20ac67387a30f9a179cabf411189ee13441e089c7034a04445638ac92bee28dc0c68a4c834b330c66095f7166a2e5c0c6c2fb2b89044600084d107821a240d285e32ad257dc2b181cf046212844028e3d20763c64088818d1e3d08c65a38ba7166e4cba0e7c3c117262cc418b95bc834b33cc1138ca302ce310c0c4c4a1046905ae67e80010a2a13dc1d884d1016232a46638acd19f61284341816b19ee178cafb8b4b17564cbc2ed8853103a31243d586b5228a0d941b7416b99f64ee440e87ab2662301a058c6650cda32ea051c22715d102661838760800b138400281a5014602644ff89fd0cca09244a64099813211542228457000a028c1a0851509d24a0c0c4830b13fe1454274928302d61aac4e480b1136617644f7851b1312252c302896704b225f418884708163145427489c9250610cc4da894d13fa19943419227108e262c4fc881f103a04742fc83690f2a1f643d59559219a432c7af80b108ea15cc2129468831314540e789eb046246a44da84030312432c1b48952831317cc2018189031a40e2118d1a9216a42dc1b484031375073e27489c883130ea400f84030f0e1e3c1f2400589c2028c0028189039e145210dc98305c626fa0e7c4e51402) (ReplayFast.packedGroup 6 0x40340838f49195e3a64179804702ee02f47e94047802a05ec80681071e9232bc74c841901c23c1403f817d210a420c1ca803701063e5c09c894f1a82011c84382a520ea28540fe81bb2116074438391bb292652ec83e845706c5041e0bd900d002a05f484280831f2e041c83b811f1d3205fc4a786550946255a08fc10702f6403400a8adb0649041e0bd900d01063e5c0768107007205f4842831d20ea41ec62982d1023e216484587230e3a1c8439f87130bd241240c3806f063232f40538433086e00ac9bc43199d32420c0bd900d063a020c62990751f2e03b483d811f0e461cfc2f490490e421c2c38e871323761da40be908505a2422c01c813900920e5406b87e7142a06ec0e88f05068a3f4ca02823706320b5c0b34345869a4dbc219836283a301fca3787a920fe08dc0f041878e1605ec806801523024b0c0418f9702fa421409c8049036a518484180c901c23a641ca8f050fce01fca3787a9142a41fc11b81bb03c105f60bd900d01063e5c00a8157210e061c83a81b52302420c07080e51e0a3a64a1c8f4901da41ec08f87210e16522c0be9088830f00540bd900d210e061c7a4815701063e5c8c08adb063a3a6483b817f0a61061e2268d8082fb00541ee94dd10dd002e0058b6082f705ec0c3894c82f7422400a817b1d3205f40e8417ba11200540bd8fd302e20742163c54d07de4e2a0bdc015058e3d240bd81d1801241da085c7130e5a2d82041d083002a21449758f4907ea0c7483a813d20f601547e980390292005403980e101ca074478280831d320d140c99369129e251c1dd83c30822103483e8955008e450c30386e70a72042a1fad07700aa3f4c0a4812701fa0bac83d82d925d63d240ba89a283a30f7443790892982123c31b4015a10e110400a8f9700a2127421880c480ab03ec9594015a10610e48428395086a3c141fa842d201a061c84384f9018a01540e8907f086611ac00a8b40887310e48434435885a421c027843901890fd6216900d01b604d40c384f91e9210d41fa81ab801606aa21ad087086a110684284398a0e422221acf49085a403406d8187210e12741ca93ab018a3c1402a907f10de274a218c509211110b68448509210d06de00381b6884b25cc4bb4187830e2dd21b1c3bb07860d8c83e4187a38a493c07d8fd3030e41ea211c0ed26fa1dba207c21110f1102e0d981b100f5073e2f18607039e4842204cb9117d20c44553400b8e5a1c4c00542b78c2a183c15b43f395c6042455643ed80362a821f4c2f905ee24f21edc4c50986118a100c0ff227507fe10081fe800b1424283800487b303fc09743c7884e19cc0d64393a2322d0a182c5ef17ad090e05e8212812703142884017a35227e44c589690726579c00b897d060a024c3a389fa81270c1410a8cf304ce090c3a482f32232284a00bc3930126005c4ed921b1369005e9108393042a27acaf3839313f61abc910801713ea006c4fe894d09460c1c85d4017a442579c32289eb13f6005c4e440b38a1202ca1c9c7ef13450dce2f095d286bb197c22382b0858b0f1c22941ff83fe1cd215cc32110d109ce33993d484e309c45ca8bb90aea2eea138cbb517622eca0adc4d107620f6426883b10bc6181c33d9143231a039ca6284c5036248fa05bc0d107c202da0a1c4bf0982118a095c66527ed03ce0b38ffd01631f5c62440a3829a3bdc26586d5074a16c204cc507018900861388ffc8033031400c80990042141c3ee86b709c20ae40518ac707264b741e082732bc1028e5598cf7157e2bbc05893b90f9220742ba80070f461f3456f85e72af9008604c8019018a141c268844d0146056c35b8acd028603cc0958021071904ae179812a81e71adc566814301760492051c7dd259a1adc0798745058a049204cc35d0032031428392cd02ce028c15480990435028e35b8373106e252400d922901450d7600c80c50a0e1344226835d02ce1adc468814286bb059c96682a9159a056e949815a8033031400c835d0d6e138417e8d0925ce520c8fe821302b20f6a15ccd0925ba0ae21edc80d09960f6c1d2918c86bb0314283801922fe1134220852f2a160bf413483510d324f6c3a04019818a141c1ae84c509a21134261816708c618bc1f483f307da006436e92930ca6228c1de401986ee2bbc4ad8a95150e199417c85d90fae00621f9d22906e62b321f6d2cd05510fa60b392cd0d9e0aa4468894086bb031428383e906ba45fc41b435d8a0e0d7468482b9a59a0ae21aed22906b90fa606285070d9e0fa41af90c087d31adcafb84e085730ae415443e58b9219942b193f6877b112c203439397d619b49dc881721da0e4a1d5c2a9158d0e4eaeb8bee86ef22ec45a88bd150d0dce966816705510dbe0fb904c86c30bdc52042538bbe094c2c391430b1a2202139c27307e505e60bc830f17b22a0a1afc2331a890d765668ca9180e2d2c4f68c488687328c62184ab19e50c2e6188c2685bf0b8c4fe421b985e30b20f8c21b1335057e57f8b0c818b001416f830b2bce02ce06289a309a602cc4ed40c589aa134c0628c1f14ea317a062c0c509a6067a062c4d309aa03140b3835d02ce057c35880070606572c0f8835f02123004581834317f90d7e0af8cf3168e300c04f823906822e9a1aec15f194a328c35880070606572c5988c9f03e20d0a062c167188a)))) (q (q (q (ReplayFast.packedGroup 6 0x27e2020c9ff003f005c4fe8373003e57bc0c290da803f27241d485f306e6007c1e283ee803f1adc02089c9003e0b444ef84a7142d0b4631d954d13d223dc3f8401f86e6272435b80410866007c4e486b7008255343f890ed07b1007e1d485f30b9e285c425884d0cfe19e446c88b1105a0b4425684af01b21e2c3ca87e1003e0f8c9e9852d0b02499a1f7c82d07b319e45004291861a099c148437388062722020c0411415086e1ec92cd25d64e220c4c42b052601720c1c4a31669058e4d08189133d02ce08e8980801b058c1b98183001a02cc914400d8306311410d83bb07de1acc9148017001a46a40b391190b2210d21f7c01724523114359800d223210c41f7443588ca184c35990f1017602cc04d800d094610d48558eb302ee3fca21acb730c3e1efa0c1cc450776499400b91a90176293c6208591030610c62b3856b189d060e75b809f1629058e10d8c45188e060c61386fb187a29e45e8811d086212840819229235200140b144318cca17643419227025620742b187ab08e60d941b48c5c87df46a46204183988a060c3228c3c8307086c0b383bb09f2137c251846521c23fec30f92cd20823ed40c18a7884374884619416398820eec0b183ef223a19143218c5917a229e410d8c2685130a2454043efa8224b34097812d0c92117422d802f00ee4aea0b1c42709721a54273849702c502b60b380ac867b20b4aec41c597ba07144ec43138bea13f210dc11d27c9040e59882dd194e086c1798103185a2aac5f592db234a208c1e0923c85bb0c0c10dc10305ba329c6169505043642ba16ec31305ba32a2189d5090437040c10d833d2a262cc45f5833d194a446464f8667062632746518575235232841f793d118bd0fbe0818c2d050a1abc3d385ef0f2e2e4c3fa922108ce326219ec4dd06270c4c19e421b843632a219ecca7194a040c616866517d62aac0b08b3086271354af38ca52232327c62f89db020630b46518575166205be17a809f216605bc75342dd8436040e4ed9111020632a496e8b9317d60c4c6528ca707820b744148b310dd21412081c2fd25ba2e4c94a911102062fac5988287194e328417d81d920c20c44555410385fa4b7414580070d6a1a4c89192e70386040c19e434f85ae0c3c31a423b886208ec500826189ce45ea11dc9fd086a10dc26084bf069e19fc1308669093a0fbc2b186a1101e202440387d90dd243b493589b5002a19fcafb868f12fa17b4301917905ba08ec2a38990886b10d44ff4437886a27f433f82610cd210c435a84b9093a27ec21b86a50d420b242b589f90d2e0774109443793fe27ec40486e9035110d6888843193fa32fc130c4b913b5040617882eb063e08b2071c0e304c1008e01181008403008c1004185804606121edc02307b5026601180988817008c20540ab804602aa009c0230025024e0118092800b008c00242538046094a0a1c023028500660118018818b008c062409580460252214c0230851096e011825a885b008c2dc440d804644d21fec02317e10cfe011833e87eb008c4574011804600420e1c02303850fbe011862e8793008c44643c7804618221dbc02310fd0ece011887c86f3008c8c9436380460f2213cc02304f10d7e011887a869f008c231434d80460eca019c023006501ee011807a8697040c04542a7801245fa0e7c1cf054d0d162e283f883b717cc0ed4341815a13c2027c1951eed0096285850d21cd008e4318023004a059402743198c0a017a168c5f10ab50a46453848a80a30b0c9c69470809f013c028875084e70d7c1bb4163a7124ae422d84950cee1d32080c1010522058a119ccb115d10806003888500b9074e17c9609277906264b1818883a3179ca9641c583ae28920c2c5090131051e22b83cf076d030e07080e90c0e01c40398d8306f22282056c27309ae579c0568017008213cc4fe89fb1402576441687e1136a4f4c2b1856b262e27e2056c0c3028e02b452240c3828e13cc358800d0186579c13984d7015a06140e880bb038a074c058898518920bd41838e75013e2f8a0e9c315061e2f420e2c1a1038a17c45aa9343105210443af815f2212307a0e8c1a1030e07142f88b55268620b441484110e961d7c0af910918422df45e487a70fa6074c62041c5834202c47ec8fc12676344420887fb05ea30920c3c23306ed06160a395e7015a05b20a3c34b078d030eaf3827309ae02b4358894d001a051c27580c302e33fc48538d1f02e24cec81c4147828e2b320bed023030a3faa08fc0e1083102b6145867305fe4cda020c017141a444402040ab8d6217840e2409b81364c142d595cb0fde23fc0b383032bce2f7433986b123024b0c07f85990156047c15640aba5862b04190959923522304070924903ca2eb42c58c7881371fbc0b38303177a572c3f788ff02ce0c0caf38ac117ba486c66d809b275602ac056953d068200a4013843d065a493c5cf8b332a8e230448b8d01069d03fe95993150d2a03fa0bdc201090a4b3208fcd6b0649041e14782b08107190c4ce4047a7562ef200ac17b201a020c7cb8015008e3f4c0c8907a808f05ec8068167008e4b74a02404782f640340418f97002a3c140ca907a802b05ec80680831f2e05f48428139009200540838f49195e106474c80c9210600dc1ca804720ee0c7483a8c5305560ff2023c01502f6) (ReplayFast.packedGroup 6 0x34472e4053808600f47ab80531fc22a7c56e80e505a1014e0218157214e06d407081dd01f23c32021c2370216429c0268f9f007a3d5c07681332036036c5a98fe1036e3c34098805304d60224a8c8cbd044a1c441fe870502b2010c2bf90a483bb059c95f84f0836f01347cf803d1eae406c06d80ed0266063c029818b8316427a0c7c03d028f4eac135412180724ac2085c43306e503e60268f9f007a3d5c076813308ca11ec09090a50e4202de1c480b681af001c19c400ba14e406c06d804d1f3e00f40058f5680a7042c086403da14e014c01e804d1f3e02f47f080d7019203a407080e5002a3c34753818f006e03e48568139072a06dc1ee83e1214a4a0c85081470e3a1c848dd870b0e76519c1328e5c828f014c05e8fe101ae032401e80e9002a038478680e51d4e00dc07c90ad072a06dc1ee807307c242941bd8031009a3e7c0c7807101e2019c0a38e5d0b3a08dc0eac1df20c9051e01e80d701ca3a9c02980bd1fc20324074801501c23c3401b80f9215a0e540db83dd07c2429494190a1078601cc1bd832f216201347cf818f0e121dcc0ea8147093e2b020dbc04d1f3e063c078946b0e121c7ca78945f03f607b48528115a16644cc83240f980a600f4857850d16e5039e1b790b281af42bc01e84172161014e05e90b1007a051c7f080e7214a123407c8487009a3e7c07880532142035c85683910272119401e814f1c1607dc003825900ce05ac82687210e4a0a643dc908d09664df43d280c910f2083c19240f9807a053c7058433036d039e0268fe101ae0d9420280e708660d9a073c05321420cc40268f9f01e2035c856839108ca07dc0338b410e3a1c843b8877f03aa0db420090a681af2f041964053807a014c22883a1215e053c28684ce80a742c401e814701f2039c7538053215a429c857839508ae035a029c053193903e60738ea7215a10cc0ee84a501af13e40268f9f007a541c7f080f1006e42b409c84650092382c85380d7274200bc016802701f2080434b81f700ce1c843f381e903a2078c152811483ef00f40268f9f031e10640708f0c83eb064484f41dd807a1c9c0a3c509215d039e01e8147215d00f60ee803d178242b201ec1dd007a4284029c457215d00f624e901b051e0f1c0ee8433009a3e7c09a839100a641dc073803d03ea42340a881f7081e4294900846b066223bc3ba8fe107764db20fbd0b303ee0f620fac3c701ce382c0fe81f503de42cc82690650376094411a913080a7406c06c803d03f20f8c846403d893a0f1c1d881dd086642c4900804d1f3e00f40298ac1214a52c409843e383e60f66152904c878f0774857844d24020774857845721423a9c1e383c3214d0f1e753804d1f3e406c09a83c72ae23f821e3c3b1009a20940988ac0876342c404c90ae870b061485741dd83ba42c41b980990a2d0dce0038367a15e0ce646b84dc83bb42c470581dd215e11f428384c6865b42c4705847d03b90a5e2a19064809b0134858414195ba3f82075c50d215d0136353804d01d603ee75380d7214d01360268ea701d70a5c1b390ae809b03ec84690ad028a0cb41b98fe1052e052402690a5091e097ca60941101d63d5c853833900ee0f0c850814103a250fa19cc037211a42b40a284332b2e0504a2681d1292e3c3437983bb29c501361968fe1006e03ec84690ad028a0dcc026838b06721f9c38b92eb28ba3d5a19cc32d1fc202041b980fb25d6074405a90a6865b015414b40fb9c16052c325832d06e603ec19c4373852e4bac7ab8fe1153e2b741b3c0e5109d0cb61968f0d052e253484f819300aa3f82196c29701c2213c85740b5a142565c05a4297852e1a9c90042978d4e0a5c15d41d1a11a07d40e8904c857742bc06289f4852f4bac46d846107190a3e06d90a684bf0e5485341eb869a55d20e8d08d03de07f48328537216505060268057289a429209fc28f055d04ee29a82ba822b41340f5906480ef1c049b74041876219dc1ac922523060454020865708be0e9403b858318fa4eac0e8935b014e11ec0a04077a44a045433b83590082195c386845e8083010403b806f244a179c33b83592816165c2c19299037102965ae897c80830d642f392250cee502cac493ab022a349c26b910507620eec0e6813b05420a5c0528073074a0e7c2c6929923fa25441fb94ed07f201041778611002a097c427890116fe25f41b382f91a4a3d5c85090a5027e3e7a12fc01511b6097a052c3590bce19dca059589022a029209dd105039a045469385e70cee0d64a059183244a0ec4ac493ab027622cc96483c7073e163494c89511a320fdca76804106ba0054004825f920225f209dc3590bce56249d59105039a045469386772816460c91283b10866097c0398385074a0e7c2c6929912a204ec68c83f729da01045b3835d196a00244be8015142a31842b6425f86b2179cac49105039a045433b940b014b460c03d80a5085207462f3958927560ec40e8825f16ee31f208ac5e70cee0d64a05832d2a02160c08a893722850cb61ac91050bce562408a922505560a941b980e701ca0a94155832c86e74eac4a88324840f081c1af4363841e0de2168c50d18350b2e9619181029252049594041a2e24fc41b1401f803e27fc1c38a0113fa27241b98041075217cc2e792d1103e1e543f083e30c3a0d942b1856b0596)) (q (ReplayFast.packedGroup 6 0x14e0118a330589014618f93cf003e03a40de934f252a00a49cd92eb017e1d444a680b50045011618f832118560ab41ab840a803f06c418f832104f209dc00f804500a2115c1ab82ac80a30c7ca8c801f008a0c841ae818500a601440d88279098601f4003845f02ce25349758077171226648604045836209e400f84c300d2021c0224069a67601f418f951904f6014c028802312e22e240d88279003e09dc074832100d2272c0f8406992ea098c1b1839b06ae1574036839d0499014e0d88279003e130c03e800704f609dc18f80e906421acc4998613223a48a48d48651279a06141e4845922420d5c2f581bd01c501460d88279003e01f418f951904f60c84131805109a24cec01181670986010c0408b2700a6158c48c87f121da57641624053858a0dac0bb8ff51fae1a7c7ff405180fa0c7ca8c806501020c7ca8c807d04f6010c2f882c5036209e400f84c30642098c85f909721c21a7434f915b11722384067404586a6014200fc31f004606c413c827706420c7c0298069010e01f4a8c827b04c601fc4a6897101ae01144d6801f1381011635582f709fe266c0068b890be249ac0228e41103e08a41df40d792be258400fc01f0c8a2e2418790be80ff546403f95fb262a059c01c879d016b05a404ec0cf147d01fe043807f05ea0bec611809f0089021e2f3835507a60f54046949880ff020421f808680d30c8418f807d2a3209ec13181850a1a48a403f806500860b1404088150cfe17c40348087019e174447089b8810f28fc1a78b1c8103263c58f82f916c901fe18f8023129a0614914827706420c7c0d8805300fa5464003827b04f2098c4b88975171201fc92b85630b12246403687f30d0e1ba44dc81a9013901fe270807d84ee06c418f832122324f3c02940779f3a3f740c8909c80cb0c7c0114053855a045c016934f027d01461ea892900c501365a182f505f63142021c04305f20bd45af404396320bec62b403d824e04b421780fd035900e69d58ffb034e071c75c8177007a0a8c97583ca8047003c0118f0d01a2429a011d3ab01f6003e0288043240200e484684f9064200548568023093e003c786804d1f3e00f47ab80ed15b63a9c84f807f032a08fc21d8066807300f402180232b2e0144856849f214e0e540268f9f1eae03b401c82c903a204dc84f4023809a3e7c01e8f5701da04cc0878043215a01347cf802308d6429423290a721620e5401e8f57026600e40248e0b0e2e1f9c029908d084607bc0fc81fd209a419483b90b3037615540f082c702760fac125805e80a701347cf8049007a3d5c01c8133008642b485383950e2e1f9c011846b214a11940289201064200540fd81ed0229008e02190ad001e3c340268f9f007a3d5c076805300461c42029c04d1f3e00f465e8f5680471c6c0858066801f42c402190ad04be01440218053214a429c900800f011e50140b3916b0046491a007c0e1008642b40268f9f08d600f47ab8133007201247f0807d07ba4eac753807700ca01e41d1800f216602fc01480810de21dec0ef829706e1020604381d080cb01dc0288043215a00f47ab804d1f3e036c0768133007201240b98081287e035c197806480fb038402190ad009a3e7c235803d1eae56dc3ab8763005601f47538add016a003c06b80db83d207440aa807a81af03b40998039009253c4a55400f846e01347cf803d1eae03b4099803900920e8c859800f20ee0c8412781d10246427a029c05100864804028805307e20384a58872f2b6e515475387571fc202440268f9f007a3d5c07681330092382c85390af00ee0adc02f83cd292e1d3421985330a72039ca1f4077808601347cf803d1eae04cc8509597078601da029c04301ae4802028c043215a00f40268f9f01b60144858846b214a014c0a380d7807a3d5ca58872f0281014e0268f0d1f3e042c01e80db2162014c5608185153e0266a648b8680a700f4026813112120264560405181b6010c856804d1f3e00f47ab80ed01d601440298b4101ae3c34085c195213d035e01e818f275642c40708b870a125662029c0db01d6010c856804d1f3e00f47ab80ed215e035c25a805303ad035e02680d7031e04c206bd0af086642c428480d680a303ac02190ad009a3e7c01e8f57026600e4024810b06ea52fc02881d68217010c856804d1f3e00f47ab813303a24284acb84b10f661c4c9d340eb8086097c85640dba15e036c46289f481b7010c15d408783f60c8483b4051870a42c2021c04d1f3e00f47ab8133001613e4021901b051e01440d5800b008600f44848053830a42c2028c043203601340c58f9e808703ac005d0b10216429c0268f9f007a3d5c07681330092010c029800b02ae501478680d1215e516c0b3950b258603a4888801509ba1124850838f03be41940f681208017014c021810b214e01347cf803d1eae03b409980392036002c09894e5248a063c00a83f1021a429438b808703da07cc58b400ba14e406c06d80530086042c01e800b04d6242406b93ab08923c34850804d1f3e00f47ab81330092427c66b8cbd0e221c5c382871b297201440f481d480a7042c853804d1f3e00f47ab8fe100a6406c06d8b5280a73f8401e8f5702ae014c4a6856915b9014e02681f51f3d010e029804302ae42bc0268f9f28b6427c07081951e19014e029894c81f3) (ReplayFast.packedGroup 6 0xc74011801f002a2534212822f1d5e5264a6493ab004e493c3a840a193320282052c2570149011e02387e4822b299c0be410f83f607b4839410da5d6343a085d3c324c5041697592b881af007c00a40a9843e08c40df825c814f2d7403e8a4281474954922807318fd02460ae8ac080570fcc6204019803e028c048803f02860f6c00c802b02a650449b887e50a5e067a00cc01914f600e2015c02b0032007cac8402b84fe54f405383b50bc6006405180a929ce007c420803f07b609fc94c953d014e0ed42f180ab0032007c051802b007e050c1e9953b27b6164c41f84f681571acc18c40a982a61f14a7540a38032007c0488517007d024687380198122006400f81070249024600f810729ce234400cc01f020e579c048801917f2233c5604019803e03140a1801915950246048801f04f6041ca72801f1001024600f810702ba028c00f810704f609fc05f88270052009c04880ab09be0c8c0dc40a3803e03140a1801907b6041c13d917f0146539ca4188bf01ae0bf405481048147057415480a3104d041e0c2803e81ff09f413f82d506f2189207dc50b21cd03be062851681db0bf401140eb827a1d4a073c99313a227c4508927729c2047450c8b951f4d038e9fd89fc81bf135c26889f501be27fc500896913fa1994911881d0f9a038c2f1860501ce53644f540e7a322065a071c96909ae27fc26889f513fa1994911881d0f9a207c3f085db01be28044fd80e713d6038c8ea89c881c7553407193c681cf065c1a480e38ac648944fb40df931625a407180df12fa45e441486e9244619944fe40df81be4b744d140e389ae27fa06fc4d713fe262c06f82f712d1037e18482850d160cca06dc5e3039d035e17f816681530a6c395408b811602a2056c4e70159010e021897081ab1acc07f40cf830a137205ac18509bd018603880608167038420b40af8d6a0622028c0510649019607280d480a30c9c00fc0af063e008c028806501160c84074801f08320c7c422406586420c7c074801f08320192057c051131502a64c0899705ee2572032cc2b00c9022e04582f90c81022e57e82fb17b5021e84c82bd20e1020648290c080ff42fc140909680a301440a7801f260d01f614a8c1280cb446415640518642084c028405380aa014a028c08104f601fc00f831f01d20c840da91811836052403e808700ca55448a691a90c1e008c709908f2176289c11a80510946075c022855300d2058a043c31f223253e2032c07d003e4604040827b229a46a403282c5010d01f6074801f1836020413b807f063e0c8403e82ad22320ac40328653058a4474043c0691355020603f831f064202040ff807700a1020603f8321211d01fe18f80e9064201fc04080870046022c02a92b3004e03f405f82eb20be3f5c78382d904822dfa045c321063e01fc04080871a663e6a043c2cf223e50348d4808381de0dda040c31f004609dc11b807f063e0c8403b82b1108a0ab432995cb223a020c7cd82c320be093c7838195160e05a4463407f8642084c032807f06420c7c1588077057e0204a648e7102fe231a041c30706120d84578408186420c7c032808104ee0ab403b82bf01060b647bd40838106572c54281691285020e1908a07049e1d42040c2bf063e0c840ff8077140d01fe03f801f01d2214203fcf5d1e5a0c840544003a232000a028c0511f4901f684790bb0d3e430a029c2eb05264aca026c167153d0116757817f1eb9007e02281b1063e0c84029807d0a5e0134022801f04e6430203ec52f009a0c8418f8077003e07fc02281b1126657ec37091a922fe0f9c41386530562045c017838300fa25340368aa880fb01fc2868751059a068c03e82da80ff1e7458482cd0346337c03ec2f905110136190831f00ee007c0ff8045000e0614364804d00fa14bc03f80810f3a0b340b48cde8103061401c407f80fa14bc18f832100ee007c02281b101d201fc08b8027017e1d44584407f80fa013418f8185153d01f6026831f030a01140d8937129ce2e1a026c321063e01dc02281b100a6013203bd2eb020e4aca029d371108a059a026c045003e098c297804d00da25f44a6819b09c606bc98785ff0ea220b441780af0eae1d2c39484e5048a066405989ea809b253400f8933104e1d42022c007003e0c7c19093cf008a014c08992eb009a253403b81850a1649d449484590106022c15787c30cae102c03e82490ea101f64a684f70ea2037c10c83f107aa10541d34077809a0c8418f804500a6044c00f808b0a5e4304036c97d129a24e41888980809b0c8418f804500a6044c9e7801f01d201340c2808b0a5e008c86080630dc245fc3298bc280c70ddc0c388c901de0be452d404d863e013402289290f86102c190800708b2014c089808b07660abc041927525d6007c0d880e90046230c8e9850f09ee094c0ad934f00c600a44e580bf0ea215ba026c31f008a4f3c00380e909860b441af801107b6081c3e1853f0516008c02182c50f820132029c0070562197c465850d08bd01461609068808b03a40d88363063e4f3c190804508ae1144028840b0f860a2c9758053063e102c3e180e9036231ec19088c7211e42ec7d2906921862f3c34f899480a303a40d88363064201142288457063e4f3c00f88c306ae01449e682af04b6474c0298963004601a62cd88df1711))) (q (q (ReplayFast.packedGroup 6 0x25496e869512fa1e9c4f840fb8d2a04243498137031205cc96e8181012a1e9c09a40f99f66433c86f40f1a756023cac8811302c903a60e9894c807300e4039814f03661332065c1e500f9017608b913880730b4407d8c1a801f06b40a78e451ff600e487080571e424cec75c803702ee032c007829d00ba0a8c84b8145036201c407490d9002a0e540fc87e70de21c8438281691f6a1e746af80f128be03e486882370aae07920d8c0391e423ae40658ffb02ee003c01b801f02d200e48709097028a015c00a8d5f03f2237487483990d3e46c427c81af8012439a0d6cc651a1d05a697581a682b3090c0b3409d82d2027203dc3a502b201ea0d5c15527fa03da001c00316b506a60018a7c80d3000c034408b8006022a04ec0030139018e0018062834b000c2cd40978006025a0d1c003144d010e0018042819f000c06740b5800602d20ccc00310e5063e00191fa8317000c602418980062fda0c1c003157906060018b9a82ff000c52b417d800629b20b9c00319a505c60018cdc82df000c4ff41638006265a0adc0031441055600184dc82a3000c6234147800630320a1c0031a0505060018b78827f000c60e413d80062eba09dc00315d104e60018bc6826f000c667413580063342098c003192904660018cf48217000c5a4410980062cfa07bc00309bd037e00180b501be033a015cac90206005407b802b02160424098811904ce28d2098c2610759042655c82610211046652586e30345042e2738ab48057128400a80f702324a4c098810b02121b040154131800648a4119411981ee061425084650216042400d90e08217128423291a912661f740c290e107da1194870801b07021b4457040f781a2040c5648605230a2ad425086830c5a0f9431540d180062b2a015c02b14d1025617e8094819b1d5c28b40678072046202dd4cd0a2d001600184e5000a016c03380cd00aa53345ac40cd819a31ccac8882510d103363b18ace81530bcc5b8896480cf139c2728acd15322b2400181a51595016e00180a900b6001423280391e423ed402b810b019a217c03340cd80061194054800500b63ed47fd80f100723c8427c9041019a505409a94a4816f11f412a40679ff603c4722846509f2142c07290d921c203441ca806702722d043909239086602dc0f490d1091a03dcacf81b1073503de9d0800701ed042e00180051ff603c401c8057038e069c75c850b006e05dc63790d921c2007c01183950272005491c81f90546425a054c00300b60014042c0390f39016e001800500b63fec01c8f21032642fa02dc003000a043427381b30292123c27292eb024e436401380fd2b6e434479081a707c21c0c0e040178f9a1f843ec85db042a0b8435586810ad60c14a68823d2abe1a843cb826d04de0cd4042838b028a0ebc02d40038006005a006c6130151000e00686cf000504260848c00801b4444006810b27a204ea085d5cb001a0f7c09f81310bae57bc2698103068e042a098cbf51629042e09f8667001a19fcaf3830302da01442ba82c9021500c6316839f0aaa08141be8d830062153a084ca8102122aba07fc211077a1472079c31b292902b693d869080eb2924821404f80ea2aa40278ede813705645c6401d826e005e888800d0606443c366801d013604ec00b813f001a0b8caf38c00802f04fc006801706061b3417185cf082217c458182f5013e0a445b780bb1d3d026e00e800d145204fa00ecc3d2bce0c0c88786cd003a04fc00686cf02da307c208833d0b9e00342f886cf027e1f849aa85630aea15ac1ef8c41078a4c5c1d483d6803b0c0c366800d2bce1b3c09f8c3302da03fc60f4017827e0034888886c801b000c5008003222203cc00680032222007400b8bdc803b0614af7401782ce0d02006d5e7001a000c5a5400d8282027c00b83030019005e0018cf6801b0eec20881712a463ac2001c0172222000c5e8813d1605000eaf7814309a6026c0988003252600740a085292bce1644006841121b9003600681510281007609f85630aea159c00e8cea800700340a18673028257bc26981310a520eec888813f001202b4af3809b028e055405d91a90006056c2ba92e082b704fc0ad8b45013e0bd4752415b8776006c0b7818321c9055629483bb174a2bdc2ba816e828f175409f81510aea051a0a8cb4503022b1a0a3c4110bea08e40c184fc801b0504af7814309a604c42ea9111027e003461e8b7f028e02b4af38c331886128c2ba84110625051e0a081430ce604c48888b15013e00345bf95ef09a630f41dd813f252631042b381d92a1e1f543c49115184e1844181828d07f6000c749414382620504af783bb222204fc26d82dd030a0424949922916fe1f1c6204131a222005c18183932b9604c461f401d803200720a0d11102824f4460f414182824f4400b830300460bd4591414198da486c607413fa22231145a389fd027b0bd418180228277186c634413789be037c26e41338b6e5632098c2f5004503fe2518b20812b00ec11691388077014413f8095051610340a882b30b6616ec01d92e701fe0e7c07a811726e1025614582b1056a0acc16a80950379048e16a82d300f5048607a806b04120ac208bc5c50446088419f40a1803e0c740d9894d022e04840504117863a06cc00f811702435034a8c828b12fa13641018b5c822f) (ReplayFast.packedGroup 6 0xe5c0fd8cf318020124575813b0bfe199469c40499f4a01249838015023615a413a8eae80cb0054003862d00ca01a470990b721862e0c0bd80dd072e07ec5298c011116223c7d2811b0ea501a600380690d6a4b9c89c828b02220a7ca0283ff0d522a645b48315081101a60c3857c80cb001c0ab86b323524fd48ea86950dbe00f4962847708f61d5c2d5810f031a14f413890dd21863eec86a905520e63c9c1f0822b032a02e2022c15717da055c0da831d02ae4c1c91080110c5a008c96e82d3093a066c0729217008a022c02181a9034649245c181790c2a0c54365858e80c70bd40854011842201ec07083a502ae22cc267809b0022019428e831d008b008c8d4841f00d2107c01191a90d2e109c031818d0af6147c0228b0300e23562031ce130266018a032c21100f6055c1d284cf0136004406194d90efa0194459822d01c2016400a831d00464a540d481a30116020c85b8eaf045e0664200815e81230bdc750809f1515023e237894c80ff184c0074079811e45f2039c5d9103101c618a81a880d301a44d1406d931627f44d1894d02de19940b0896880c30be4011405b803e247404c812d29ca273a009c695002500a6003817a8037128c332925f1589003e0068d5721e10036006800f04f601cc036400d80f2003c91480290a16130c262802b04f200340308c90801b003c91480290a1601e40c289330ec6003407881c6801b003c91480290a1601e426184c504f20ca4015911d0c861acc0c295fb043601f400685b301e64e6c4e7894c801b003c91480290a1601e426184c504f20ca48d4802b0036447432181852bf624cc62c86b30436003406080710542253487d80e6805300a4007801b223a03ec56340299266003c914818500f2447400d8c010c8657ec359821b01de56dc00f8029043e525403f401b801e44743219229030a57ec49991a900f21acc10d86510c26006c22c809101f6016c4e780e12b6e47fc10f805f139a007c5c188c103223382048d5fb001e447449991a900fa2b2404884f9156e21740c18a9710b629dc1f481da8123003c03c911d2452061432195fb003624cc8d48c590d66086c4f14079801e447403e819f001e447403e867d235257ec499834300f2025c0814079831e040c0ce83c10616108403c8091180633b414280ac8123040ca638bfe80f33104a638c4480e7003c30991a9126601cc03c8d1b192101b60078613235218ac203862d040a2442015c2790655003eafd89330122474c00780fb025249143ab89ce801f02448bf8185217e02448e9864322fe0614afd8933235200ac62c800f00fa01b419592c501da2d7406d90d080db0064036402b8122474c03e802b01462c22007c0a70122474c321917f0a1601f4328818508b210cc302801f129a059c347800e814f007c0154091812246a4afd8933014e3002076c0cd01fe18b2051d1a9223e45fc0c28933104e028c4a640a7814e2b1a048d5fb003603bc048801f01d90246afd801b021224cc07c809122ba2d6207dd5fb01f5042649980f92bf6061437080fb812201f40b340f9819a1d5c06240ed949a00541338a3681b7292c5288369148d032e8208ae5217d029e6608ba5190e085c67540a380320a0a04cc41d022901f62978099059200cc02882e7014624cc349869522ba4914053801f0b4a079c03e8b5d16dd029e01989330a5e0264164805105ce028c922869522ba21a405340a3806624cc349861302110266297803312661a4c04c8613043a042204cc653006624cc34a915d248a028c434801f01320ba418e908f1e0e06547cd4099806624cc92286930b760a1c17390f1014a06149b580f50131028e0198933248a194c3498695014e007c4a680a3050e0b9c5ae8023039605fa051c2e9014616940f340a7a52a00cc2dd82e721e2008c0c280a91299028e00f9315063a029a048c115262a1d42019c033158200cc66d80db0cca1a4c4fa809100124b7404a802300a20bec1648b05169a2d3c6908af8812302440198cdb0d2645fc05192c32302165c3ed80cb21d630242b58c0a81470244329803313ea036c076869305520bf492382e9050e028c3db82fb160a2d347c68af88147194c17485c5248e1a4c34a916b0145024601986950ca6190c96b80d5007a04bc8ae80fb00de009c99380bf0121036e019869515821a4c076865305fa051c0a1924705d24b5c09a813c806703e401986930242058c4c889950d82036a090c03316060bf401182fb031503e601980ed0946300a06dc033012a300205ec329280a2d72019c0ed0d261a5401980bd01b645748b585a501f2504c48d90bc81f30f440f18079121e0dfc07c40db8d5a02f6019865301da1a5405e82eb0012051406d40bd806603b434a915d01b6002405e809881b724ac4a640998046026405440338ca61a4c34a86510d661f7409080df016a13bc8b5800901b600ca090c65305d6002400e40cb8d264b0c18e86e3019501ae2518ac880670ba411182eb281a00cc0aa80f711560564090806b1aa630a20a7c01d21cd05163288643282205142638779165105169c481c521c104de00e86e4826b0a1c7c64109aa1604240f188a4821301c413b956081f700244fa40ed81f61a4c34a809501da2c0c59e8b39167625e496e8af481db03ec08482fb01d9042634a89f30d261a544f786951312)) (q (ReplayFast.packedGroup 6 0x6aa01ac2a9001d005e5c18034802b43040c98f24802713cc00284f6801f003c006807c801f01ec0078013150e0bf403d80d10046106c4a6401385ae01ec0078a6f01a2253417c8a41042a4cfc40b911b01621f2a007c00f252625340138009013a008a007c0170026005c00a8043001d00565648ac5002e00645318043158200542b18567006e00ec561401580320164545868501a2199400c80150bb2489c095881f103a208425684a3095e1f643e686eb10b621748cf896d01b20374280401794c601fc5648083153602040688ac1002e01ac59280d1159220743e686f90ad62b1200bcac9004e034433285cd14ee216c42e8ab7050a253417c93bd0c1a207c40e8817002e28d2041c0810d2601fc040802701a22b243328ac10b9a29e49dc8a63033e2ad440e868500d61f344a693e90df2074c5618563149a489496780f7017628dc004809080ff020403f860b26c901fe0138ac901a2475403f8a63010625e4526408381a2173452880e9188102061dc80d080fb2b3403dc07b01a229e453192dd149a45e441486e9146e4cfc4a6407b81a2023c5314079822213c2009d4d9002501d604a801280e71654009406f8156004a034c1070025019608080128043008400940198032004a01fc03f0025017e116801280b7185c2094059a422004a026c6170b2d010e30280128083178c009403b8bbe004a01cc6170b3100de3138012806b18b4009402f806e2c0a015c6b50012001c1a54025825a04bc0378024804f01f499692948043003415340138026046401085d90ba6009a010c02b19e6046467b816d00424b74ae18ba48057004c6798c01023219940158c43168a0584563402b80fa096a009c0130205009e671802718cd008608c87af13f5004e5638c01002633dc08c866d062a4ba49a2401399e612ac621802b09f2008400984ef0fb9008660091d519822b1c01584f903ae10cc8ea84c70072089c85c8311023a3ebc0108ba4805727ec66c802b05fa04643d78022805700340b64027804e00bc02184d1005648942b18cd9023233cc3329333103a1f340cb8cc0805f44140e6803514e210ac0174035a20a0734089802f869a48c2013c6b5005648942f3803b0b12009c2a8833b0a9a0d441db805e804f00ac91283590cee0bf401a802f004e02bc089935707fa2124268809a806b44141ac81cd05fa0a2c08b803507e900ee1459105039a489410583590b2e1e441cf935703d6045c1fa808905e100ae882922504160d642f3867700560a2c0e6841f0082165c3c8893f0b4e4d5c08b83f5055600d60f5808905dd00ae0159105244a082c1ac86770b2e169c1558034805700ac88284270d2e091c01ac043004500ae91985c12462007402180230012392a010d28522ba4c9a00cc02b0032253413d801f004200d40c2894d0476013406680ca8057006400e802b00762f7400f86e4805700644a6803b04f6007c263802b08fe05543d894e50f2500ee01d8059003500ee01d801900d9016600f83db01dd015e028801b0655013627285128097426c7ac81751fc90126acc8050807301f48774037862a0c4457d40338c5a1202018c0e12566009601380be803700dc0198031003609ec00c802512fa0c342ff89730096069201bc033003600644d14033812a006a018c01b003200c200dc01b0066002401840338066006c00489fa8067006c00482f30be205bc2e680e280632804012c01b00122534019802529b200d2012c03700664754413801b0012007c012803113e900de02d803380360024019911c806b09fc00f809914f602fc69f89ce806700cc03640318036002400f8136804b21a4a32811480370c6c00f82f3004a45fc91491a9223e52149fa8263146220045608ac901a22a64018801b2182021c600403195720c1455b4025804a00ae00c894d0043007c0108a7b10010096012802b2822007c8ae812f004e439c907835b003900ae012831b003e0bcc03a8081180205f4537889514c1009600f80250062008456040258636007c01b8039006a43040128003097600ac17e82e4804b00e401b8035003e053401283aa8073007c4674025803e01d401894e7129a439c0aa8025119e50e409240378032053a018c01f00622b0403c88008063007c03a8ac0804b12ec467400b8072009400f800b02ae06d49618d8101c20124061803701ae00c4004894d01be2d62018c059006243047928fb9032a324a018c62d03ca00c42a99462806f00e423f848302ae00940da80e100160394064803501ae015c75d90992182436c8698f2525d600dc0fc8389047e03ac7b54049803e009401c92c302ae06d40708049006a12740cd8cf3009a019424183f70d52323c64b81310cfe19943de4065809a00940058039006a0204600404d804a007c01c92c302ae06d4070947b01ca360401a82f3093a066c23f847d08f600244fa894d02b602943a8807310ee037c4de80b7134e29c49ce843d04ba15640f24049a4424fd48d4800903ca0292022c1911f7100e6012861e8023430479281951f71002e005850d03660c7400680a105a6048c03d84bf074200e40269295281a0724134400b8c3e001c022831d02ae4c1c00882c900160194034804923524754962875716b9012619b804880d3070c97392c5017901260ab9307002a18b424e8e13216e430c5c1817b01ba) (q (ReplayFast.packedGroup 5 0x4cec02c80210026000a005c01b01de002c28986a70029002e00080690005001e00880170f7e001c005800d0055002e001800f030a002a007c017001e00741768011199a012c038808a8017004400b87bf000600a400540178006003c00e82ed000e0044000801726760394a4c8041011a01bc011808b03520c540258185079e0b4427891f502a90076000801900bd006e000803f11a200460088003000201a40078011000602cc975875080234bac042800e80030004002c00f0022059a000c0010036003c0c28025000a4c54042401b801e004400e40018036009c00480012526007c18e8d6f23024b0c0268032804f009c011402b81aa002a013c01b004e00ac03181508057006c01384428037003c008801b0012007200dc00f00220074000801b0053001c03b93150596123c0a589250025006e00780010022059c005c00f00a2015c3a840018056002c00480070036003c0d080291b7e005c0b380b5019e0a2c2788013077610cc2328001084e05ac1ee830108ae00da014c00b0012009c0b380168037006c014400b801e0044005402ba1ce00ac3728030805700ac004802f121203d4254815326e22f4c02e820c806300bc015802929ce031a017c1af131900ae012800e80530074004817100c230f200bc8db25d6005a00dc011001d005e0168047001d0046017852f0022006c028925105724b74a72401180ea00c4297802f018e0154013802901c2005c008802d00b600ac2a586970aa24a541a284f4806300bc06382fd009100be0178029217d00be0c290c100530bf496e8027001e008c016802905f600ba014c02902720c4409f402d931600b44d1803100e900b616f802c806305bc1c3802d80da009c5004029862e0c540a0400b82ce002a012c10d00cd00760b38002802b019c007400380524bac00186631ffa00540074003a182000c006800b00523ff4007801d004a005200ec00f003a268a014cffd001e011486040258062087401d401d861e02c2005ce4b001e057400592eb0069002e00593ab0006024c419823a801700d400593ab0fda01b496e80248017003c154800300520312001d0e7003a013c00192eb11a1000e027802d00a600b402792c32302000c00f800b063a010c01e864b0cee019401c8032807b10b48c092c3029222cc00f92eb020a117c07b801d079a0d64039803901a500b60278e4b0006052416592c3230200f4459801f25d6003c0968127005a03f49ff81e304ae188c4be81870e1d00f6003803c80af0384acc404f801e2a3c01a800f009e047c9d586c50039010e98a8056807701543c292b2806f008c00780a9071a4eac3a2818500f2) (ReplayFast.packedGroup 1 0x5a0014003800100160024001400b8022000c0c281a68003002c0008019000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29844 : (runProg 6 (evenMask 217) (s29844,get4 s29844 0) p29844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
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
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h86 h90 h91 h95 h96 h104 h109 h124 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29844 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,Z7409,(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),(R (R (R Z4882 u45 45) u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2032,(R (R (R Z5484 u45 45) u91 91) u109 109),Z2032,Z2032⟩,⟨(R u53 Z2822 53),(R Z6546 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4206,(R (R Z7674 u46 46) u104 104),(R u1 Z180 1)⟩,⟨(R Z1231 u86 86),(R Z4975 u79 79),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2223,Z5715,Z2223,Z2223⟩,⟨(R u57 Z3001 57),Z6783,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4626 u45 45) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1533 90),(R (R Z5093 u86 86) u91 91),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5839,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3376,(R Z6976 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4799 u78 78) u91 91),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1816,Z5229,Z1816,Z1816⟩,⟨Z2684,Z6214,Z2684,Z2684⟩,⟨Z3647,Z7191,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3878,(R Z7459 u95 95),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),(R Z4899 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2086 57),(R Z5529 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2883 u64 64),Z6646,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z250,(R Z4346 u91 91),(R (R Z7747 u64 64) u128 128),Z250⟩,⟨(R u90 Z1325 90),(R Z5008 u79 79),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2245,(R (R Z5763 u45 45) u109 109),Z2245,Z2245⟩,⟨(R Z3073 u64 64),(R Z6844 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z515,Z4680,Z515,Z515⟩,⟨(R u96 Z1649 96),(R Z5129 u86 86),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5869 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z762,(R Z4817 u78 78),Z762,Z762⟩,⟨(R u68 Z1859 68),(R (R Z5286 u45 45) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3707,(R (R Z7262 u47 47) u95 95),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4008 u78 78),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1146,(R (R Z4920 u79 79) u86 86),Z1146,Z1146⟩,⟨Z2163,(R (R Z5561 u45 45) u109 109),Z2163,Z2163⟩,⟨(R u57 Z2929 57),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4418,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R Z329 u79 79)⟩,⟨Z1349,(R (R (R Z5029 u45 45) u79 79) u109 109),Z1349,Z1349⟩,⟨Z2275,(R (R Z5792 u45 45) u109 109),Z2275,Z2275⟩,⟨(R Z3183 u46 46),(R Z6897 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4736 u78 78) u79 79) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1712,(R (R (R Z5165 u45 45) u86 86) u109 109),Z1712,Z1712⟩,⟨Z2611,Z6034,Z2611,Z2611⟩,⟨Z3530,(R (R Z7081 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z851 65),(R Z4847 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,Z5308,Z1931,Z1931⟩,⟨(R u117 Z2749 117),Z6350,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3760,(R Z7298 u95 95),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4090 u45 45) u79 79) u109 109),(R Z7588 u95 95),(R u68 Z161 68)⟩,⟨(R Z1181 u95 95),(R (R Z4957 u79 79) u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2187,Z5671,Z2187,Z2187⟩,⟨(R u121 Z2945 121),Z6738,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4574,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1472,(R Z5047 u79 79),Z1472,Z1472⟩,⟨(R (R Z2399 u78 78) u109 109),(R (R Z5823 u45 45) u109 109),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨(R (R Z3260 u95 95) u128 128),Z6930,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z607,(R (R Z4756 u78 78) u86 86),Z607,Z607⟩,⟨Z1763,(R Z5189 u86 86),Z1763,Z1763⟩,⟨Z2665,Z6126,Z2665,Z2665⟩,⟨Z3593,(R (R Z7159 u46 46) u104 104),Z3593,Z3593⟩⟩,⟨⟨Z966,(R Z4863 u78 78),Z966,Z966⟩,⟨Z1984,(R Z5452 u91 91),Z1984,Z1984⟩,⟨(R u117 Z2781 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3799,(R (R Z7361 u64 64) u128 128),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R (R Z7422 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R u68 Z1010 68),(R (R Z4886 u78 78) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2039,(R Z5489 u91 91),Z2039,Z2039⟩,⟨(R u117 Z2836 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4234,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u57 Z1251 57),(R Z4991 u79 79),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2228,(R (R (R Z5729 u45 45) u109 109) u124 124),Z2228,Z2228⟩,⟨(R u57 Z3011 57),(R Z6790 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z447,(R (R Z4642 u45 45) u109 109),Z447,Z447⟩,⟨Z1566,(R (R Z5100 u86 86) u91 91),Z1566,Z1566⟩,⟨Z2484,Z5855,Z2484,Z2484⟩,⟨Z3385,(R Z6997 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z710,(R (R Z4804 u78 78) u91 91),Z710,Z710⟩,⟨(R u4 Z1825 4),Z5256,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2695,(R (R Z6230 u64 64) u128 128),Z2695,Z2695⟩,⟨Z3672,Z7200,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R Z7464 u46 46),(R u65 Z29 65)⟩,⟨Z1084,(R Z4903 u78 78),Z1084,Z1084⟩,⟨(R u121 Z2117 121),Z5540,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2908 u104 104),(R (R Z6662 u47 47) u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4361 u91 91),(R Z7760 u47 47),(R Z277 u86 86)⟩,⟨(R u90 Z1330 90),(R Z5012 u79 79),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2255,(R (R Z5767 u45 45) u109 109),Z2255,Z2255⟩,⟨(R Z3078 u64 64),(R (R Z6850 u95 95) u104 104),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),Z4690,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5137 u86 86),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2560,Z5966,Z2560,Z2560⟩,⟨Z3465,Z7038,Z3465,Z3465⟩⟩,⟨⟨(R Z779 u32 32),(R Z4822 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u53 Z1874 53),(R (R Z5290 u45 45) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z6302,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3718,(R (R Z7277 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4023 u78 78),(R (R Z7511 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1155,(R Z4927 u79 79),Z1155,Z1155⟩,⟨Z2173,(R (R Z5565 u45 45) u109 109),Z2173,Z2173⟩,⟨(R u121 Z2933 121),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z334,(R (R Z4483 u45 45) u109 109),(R (R Z7817 u64 64) u128 128),Z334⟩,⟨Z1394,(R (R (R (R Z5033 u45 45) u79 79) u109 109) u124 124),Z1394,Z1394⟩,⟨(R Z2291 u124 124),Z5797,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3207 u128 128),Z6903,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4741 u78 78) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1734,(R (R (R Z5170 u45 45) u86 86) u109 109),Z1734,Z1734⟩,⟨Z2639,Z6062,Z2639,Z2639⟩,⟨Z3539,(R (R Z7117 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨Z887,(R (R (R Z4851 u45 45) u78 78) u109 109),Z887,Z887⟩,⟨(R Z1949 u46 46),(R Z5419 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2753,(R Z6378 u104 104),Z2753,Z2753⟩,⟨Z3775,(R (R Z7306 u64 64) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4122 u86 86),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u68 Z165 68)⟩,⟨Z1189,(R (R Z4961 u79 79) u91 91),Z1189,Z1189⟩,⟨Z2197,(R (R (R Z5684 u45 45) u109 109) u124 124),Z2197,Z2197⟩,⟨(R u57 Z2949 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4583,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R Z1495 u95 95),(R Z5052 u79 79),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2435,(R (R Z5827 u45 45) u109 109),Z2435,Z2435⟩,⟨Z3331,(R Z6937 u95 95),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1782,(R Z5211 u91 91),Z1782,Z1782⟩,⟨Z2670,Z6150,Z2670,Z2670⟩,⟨Z3611,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3611,Z3611⟩⟩,⟨⟨Z970,(R Z4867 u78 78),Z970,Z970⟩,⟨(R Z2003 u47 47),(R Z5463 u91 91),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2787 117),Z6486,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3806,(R Z7368 u95 95),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R Z7440 u46 46),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z4890 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2044,(R Z5494 u91 91),Z2044,Z2044⟩,⟨(R u117 Z2846 117),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4242 u124 124),(R (R (R Z7722 u64 64) u104 104) u128 128),(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),(R (R Z4999 u79 79) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,(R Z5740 u124 124),Z2234,Z2234⟩,⟨(R u57 Z3015 57),(R Z6809 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z466 u26 26),Z4649,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1570,(R Z5105 u86 86),Z1570,Z1570⟩,⟨(R Z2502 u104 104),(R Z5860 u124 124),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3412,(R (R Z7005 u46 46) u95 95),Z3412,Z3412⟩⟩,⟨⟨Z717,(R (R Z4808 u78 78) u91 91),Z717,Z717⟩,⟨(R u4 Z1833 4),Z5267,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2713 u124 124),Z6254,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3682,(R Z7223 u46 46),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R Z7470 u46 46),(R u65 Z33 65)⟩,⟨Z1093,(R (R Z4909 u79 79) u86 86),Z1093,Z1093⟩,⟨(R Z2131 u109 109),Z5549,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2914 57),(R Z6673 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z290,Z4382,(R (R (R Z7767 u47 47) u64 64) u128 128),Z290⟩,⟨(R u90 Z1337 90),(R Z5019 u79 79),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2264,Z5779,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z546,Z4696,Z546,Z546⟩,⟨(R u1 Z1663 1),(R (R (R Z5149 u45 45) u86 86) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z5990,Z2585,Z2585⟩,⟨Z3472,Z7058,Z3472,Z3472⟩⟩,⟨⟨(R u96 Z803 96),(R Z4838 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 Z1900 117),Z5298,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),(R Z6326 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3725,(R (R Z7286 u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4039 u78 78) u124 124),(R Z7562 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1162,(R Z4932 u79 79),Z1162,Z1162⟩,⟨Z2177,Z5575,Z2177,Z2177⟩,⟨(R u121 Z2937 121),Z6716,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4502 u124 124),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R Z1419 u32 32),(R Z5038 u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2385,Z5812,Z2385,Z2385⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6913 u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4745 u78 78) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1744,(R Z5176 u86 86),Z1744,Z1744⟩,⟨Z2647,Z6094,Z2647,Z2647⟩,⟨Z3545,(R Z7133 u46 46),Z3545,Z3545⟩⟩,⟨⟨(R Z913 u86 86),(R Z4855 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1970,(R (R (R Z5423 u45 45) u91 91) u109 109),Z1970,Z1970⟩,⟨(R u53 Z2757 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3782,(R Z7339 u46 46),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4157 u45 45) u86 86) u109 109),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R Z1203 u32 32),(R Z4967 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2213,Z5697,Z2213,Z2213⟩,⟨(R u121 Z2977 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4600,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1499 u95 95),(R Z5056 u79 79),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z5831 u45 45) u109 109),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3351,(R Z6943 u47 47),Z3351,Z3351⟩⟩,⟨⟨Z655,(R (R Z4764 u78 78) u86 86),Z655,Z655⟩,⟨Z1790,(R Z5215 u91 91),Z1790,Z1790⟩,⟨Z2674,(R (R Z6168 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3633,Z7176,Z3633,Z3633⟩⟩,⟨⟨(R u4 Z980 4),(R Z4872 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2021,(R Z5476 u91 91),Z2021,Z2021⟩,⟨(R u53 Z2808 53),Z6506,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3826,(R (R (R Z7387 u64 64) u104 104) u128 128),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R Z7450 u47 47),(R u1 Z18 1)⟩,⟨(R u53 Z1041 53),(R Z4894 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2053,(R Z5504 u91 91),Z2053,Z2053⟩,⟨Z2869,(R (R Z6626 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z225,(R Z4334 u91 91),(R (R (R Z7731 u47 47) u64 64) u128 128),Z225⟩,⟨(R u90 Z1317 90),(R (R (R Z5004 u45 45) u79 79) u109 109),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2239,(R (R Z5753 u45 45) u109 109),Z2239,Z2239⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z6828 u64 64) u128 128),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z493,Z4674,Z493,Z493⟩,⟨(R Z1574 u32 32),(R Z5111 u86 86),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5865,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,(R (R Z7021 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z4812 u78 78) u91 91),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u4 Z1838 4),Z5278,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2718 u124 124),Z6274,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3689,(R Z7244 u46 46),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3978 u78 78) u86 86),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1131,(R (R Z4914 u79 79) u86 86),Z1131,Z1131⟩,⟨(R Z2157 u46 46),Z5557,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2920 57),(R (R Z6685 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z306,Z4398,(R (R Z7787 u46 46) u95 95),Z306⟩,⟨Z1343,(R Z5025 u79 79),Z1343,Z1343⟩,⟨Z2269,Z5785,Z2269,Z2269⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4714,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1692 65),(R Z5160 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,(R Z6018 u47 47),Z2605,Z2605⟩,⟨Z3501,Z7072,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z819 1),(R Z4843 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u117 Z1913 117),Z5303,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),Z6342,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3732,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4064 u79 79) u91 91),Z7576,(R u4 Z147 4)⟩,⟨(R Z1177 u95 95),(R Z4936 u79 79),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2183,Z5583,Z2183,Z2183⟩,⟨(R u121 Z2941 121),(R Z6727 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4558 u45 45) u109 109),(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),(R u4 Z351 4)⟩,⟨Z1450,(R Z5043 u79 79),Z1450,Z1450⟩,⟨(R Z2395 u109 109),(R (R Z5819 u45 45) u109 109),(R Z2395 u109 109),(R Z2395 u109 109)⟩,⟨(R Z3237 u47 47),Z6920,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4749 u78 78) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1755,(R Z5182 u86 86),Z1755,Z1755⟩,⟨Z2660,Z6106,Z2660,Z2660⟩,⟨Z3585,(R (R Z7141 u46 46) u95 95),Z3585,Z3585⟩⟩,⟨⟨Z935,(R Z4859 u78 78),Z935,Z935⟩,⟨(R Z1974 u104 104),(R (R Z5428 u91 91) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2761 53),Z6418,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3789,(R Z7353 u95 95),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4178 u86 86) u124 124),(R (R Z7656 u46 46) u95 95),(R u68 Z173 68)⟩,⟨(R u96 Z1216 96),(R (R (R Z4971 u45 45) u79 79) u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2217,Z5701,Z2217,Z2217⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z6775 u46 46),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4612 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1510,(R Z5066 u86 86),Z1510,Z1510⟩,⟨Z2454,(R (R (R Z5835 u45 45) u109 109) u124 124),Z2454,Z2454⟩,⟨Z3357,Z6961,Z3357,Z3357⟩⟩,⟨⟨Z663,(R (R Z4769 u78 78) u91 91),Z663,Z663⟩,⟨Z1808,(R Z5220 u91 91),Z1808,Z1808⟩,⟨Z2679,Z6190,Z2679,Z2679⟩,⟨Z3641,Z7186,Z3641,Z3641⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4878 u45 45) u78 78) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2026 u104 104),(R Z5480 u91 91),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2818 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3830,(R Z7393 u46 46),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,Z7412,(R u1 Z7 1)⟩,⟨(R u68 Z1004 68),(R Z4883 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2033,(R (R (R (R Z5485 u45 45) u91 91) u109 109) u124 124),Z2033,Z2033⟩,⟨(R u117 Z2833 117),Z6550,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4214,(R (R (R Z7677 u64 64) u104 104) u128 128),(R u1 Z186 1)⟩,⟨Z1235,(R (R Z4976 u79 79) u124 124),Z1235,Z1235⟩,⟨Z2224,(R (R Z5726 u45 45) u109 109),Z2224,Z2224⟩,⟨(R u57 Z3002 57),(R Z6787 u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4634 u45 45) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z5845,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3380,(R Z6978 u46 46),Z3380,Z3380⟩⟩,⟨⟨Z706,(R (R Z4801 u78 78) u91 91),Z706,Z706⟩,⟨Z1817,Z5231,Z1817,Z1817⟩,⟨Z2689,(R Z6218 u46 46),Z2689,Z2689⟩,⟨Z3651,(R Z7193 u95 95),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3879,(R (R (R Z7460 u64 64) u95 95) u128 128),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R Z4900 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2093 57),Z5530,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2898,(R (R Z6650 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z251,(R Z4350 u91 91),(R Z7751 u47 47),Z251⟩,⟨(R u90 Z1326 90),(R (R Z5009 u79 79) u124 124),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2248,(R (R Z5764 u45 45) u109 109),Z2248,Z2248⟩,⟨(R Z3074 u64 64),(R Z6845 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z517,(R Z4681 u124 124),Z517,Z517⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R (R Z5130 u45 45) u86 86) u109 109),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5871,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,(R Z7034 u47 47),Z3428,Z3428⟩⟩,⟨⟨Z765,(R (R (R Z4818 u45 45) u78 78) u109 109),Z765,Z765⟩,⟨(R u68 Z1860 68),(R (R Z5287 u45 45) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),(R (R Z6292 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3710,(R Z7263 u95 95),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4010 u78 78),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1151,(R (R Z4922 u79 79) u91 91),Z1151,Z1151⟩,⟨Z2166,(R (R Z5562 u45 45) u109 109),Z2166,Z2166⟩,⟨(R u121 Z2930 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z330,Z4474,(R (R (R Z7796 u64 64) u95 95) u128 128),Z330⟩,⟨Z1358,(R (R (R Z5030 u45 45) u79 79) u109 109),Z1358,Z1358⟩,⟨Z2279,(R (R (R Z5793 u45 45) u109 109) u124 124),Z2279,Z2279⟩,⟨Z3203,(R (R Z6900 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4737 u78 78) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1720,(R (R (R Z5166 u45 45) u86 86) u109 109),Z1720,Z1720⟩,⟨Z2623,Z6038,Z2623,Z2623⟩,⟨Z3531,(R (R Z7094 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z864,(R Z4848 u78 78),Z864,Z864⟩,⟨Z1937,Z5309,Z1937,Z1937⟩,⟨(R u117 Z2750 117),Z6358,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3761,Z7302,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4092 u45 45) u79 79) u109 109),(R Z7593 u46 46),(R u68 Z162 68)⟩,⟨Z1182,(R (R (R (R Z4958 u45 45) u79 79) u91 91) u109 109),Z1182,Z1182⟩,⟨Z2188,(R (R Z5672 u45 45) u109 109),Z2188,Z2188⟩,⟨Z2946,Z6740,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z366 68),(R Z4579 u124 124),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1473,(R (R Z5048 u79 79) u124 124),Z1473,Z1473⟩,⟨(R Z2400 u78 78),(R (R Z5824 u45 45) u109 109),(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z6931 u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4757 u78 78) u86 86),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1764,(R (R Z5190 u86 86) u124 124),Z1764,Z1764⟩,⟨Z2666,Z6130,Z2666,Z2666⟩,⟨Z3594,(R (R (R Z7162 u64 64) u104 104) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R Z967 u91 91),(R Z4864 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1998 u47 47),(R Z5453 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2782 117),Z6466,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3800,(R (R Z7364 u95 95) u104 104),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R Z7428 u104 104),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),(R Z4887 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2040,(R Z5490 u91 91),Z2040,Z2040⟩,⟨(R u117 Z2843 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4237,(R (R Z7687 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z4994 u45 45) u79 79) u109 109),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2230,(R (R Z5730 u45 45) u109 109),Z2230,Z2230⟩,⟨(R u57 Z3012 57),Z6791,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4643 u45 45) u109 109),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1567,(R (R Z5101 u86 86) u91 91),Z1567,Z1567⟩,⟨Z2487,Z5856,Z2487,Z2487⟩,⟨Z3386,(R Z6998 u47 47),Z3386,Z3386⟩⟩,⟨⟨Z711,(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),Z711,Z711⟩,⟨(R u4 Z1827 4),Z5257,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2699,(R (R Z6232 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3675,(R (R Z7201 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R (R Z7467 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1087,(R (R Z4904 u79 79) u86 86),Z1087,Z1087⟩,⟨(R u121 Z2119 121),Z5541,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z6666 u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4362 u91 91),Z7761,(R (R Z279 u78 78) u86 86)⟩,⟨(R u90 Z1331 90),(R (R (R Z5013 u45 45) u79 79) u109 109),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2258,Z5774,Z2258,Z2258⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6852 u46 46) u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4691,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R (R Z5140 u45 45) u86 86) u109 109),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2576,Z5970,Z2576,Z2576⟩,⟨Z3469,Z7042,Z3469,Z3469⟩⟩,⟨⟨Z780,(R (R Z4823 u78 78) u124 124),Z780,Z780⟩,⟨(R u53 Z1883 53),(R (R Z5291 u45 45) u109 109),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2737 117),Z6306,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3719,(R (R Z7279 u46 46) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4025 u78 78),(R Z7518 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1156,(R Z4928 u79 79),Z1156,Z1156⟩,⟨Z2174,Z5570,Z2174,Z2174⟩,⟨(R u121 Z2934 121),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4489,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u4 Z335 4)⟩,⟨Z1403,(R (R (R Z5034 u45 45) u79 79) u109 109),Z1403,Z1403⟩,⟨(R Z2292 u124 124),Z5798,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3208 u128 128),Z6905,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4742 u78 78) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1735,(R (R (R Z5171 u45 45) u86 86) u109 109),Z1735,Z1735⟩,⟨Z2644,Z6074,Z2644,Z2644⟩,⟨Z3540,Z7123,Z3540,Z3540⟩⟩,⟨⟨(R Z888 u26 26),(R Z4852 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1959,(R Z5420 u91 91),Z1959,Z1959⟩,⟨(R u53 Z2754 53),Z6382,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3776,(R (R Z7319 u64 64) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4130 u86 86) u91 91),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u68 Z166 68)⟩,⟨Z1192,(R (R (R Z4963 u79 79) u91 91) u124 124),Z1192,Z1192⟩,⟨Z2198,(R (R Z5685 u45 45) u109 109),Z2198,Z2198⟩,⟨(R u57 Z2951 57),Z6748,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z387,(R (R Z4590 u45 45) u109 109),(R (R (R Z7852 u47 47) u64 64) u128 128),Z387⟩,⟨(R Z1496 u95 95),(R Z5053 u79 79),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2444,(R (R Z5828 u45 45) u109 109),Z2444,Z2444⟩,⟨Z3337,(R Z6940 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4761 u78 78) u86 86),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1787,(R Z5212 u91 91),Z1787,Z1787⟩,⟨Z2671,(R Z6158 u47 47),Z2671,Z2671⟩,⟨Z3613,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2014,(R (R (R Z5465 u45 45) u91 91) u109 109),Z2014,Z2014⟩,⟨(R Z2805 u86 86),(R (R Z6490 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3808,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,Z7442,(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R (R Z4891 u78 78) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2047,(R Z5495 u91 91),Z2047,Z2047⟩,⟨(R u117 Z2847 117),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4250,(R (R Z7726 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),(R Z5000 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R Z5744 u124 124),Z2235,Z2235⟩,⟨(R u121 Z3036 121),Z6816,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4652,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1571,(R Z5106 u86 86),Z1571,Z1571⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z5861 u124 124),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3413,(R (R Z7006 u47 47) u95 95),Z3413,Z3413⟩⟩,⟨⟨Z719,(R (R Z4809 u78 78) u91 91),Z719,Z719⟩,⟨(R u4 Z1834 4),(R (R Z5269 u45 45) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2714 u124 124),Z6266,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3683,(R (R Z7226 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3943 u45 45) u109 109),(R (R Z7473 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1100,(R (R Z4910 u79 79) u86 86),Z1100,Z1100⟩,⟨Z2136,(R (R Z5551 u45 45) u109 109),Z2136,Z2136⟩,⟨(R u57 Z2916 57),(R Z6674 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z301,Z4386,(R (R Z7768 u64 64) u128 128),Z301⟩,⟨(R u90 Z1338 90),(R Z5020 u79 79),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2266,(R Z5780 u124 124),Z2266,Z2266⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6876,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4697 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u1 Z1668 1),(R Z5155 u86 86),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2598,Z6002,Z2598,Z2598⟩,⟨Z3491,(R Z7064 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u96 Z804 96),(R Z4840 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 Z1903 117),Z5299,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z6330,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3726,(R (R Z7287 u46 46) u47 47),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4054 u79 79),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,(R Z4933 u79 79),Z1165,Z1165⟩,⟨Z2178,Z5576,Z2178,Z2178⟩,⟨(R u121 Z2938 121),Z6718,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4529,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z5040 u79 79),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2386,(R Z5814 u124 124),Z2386,Z2386⟩,⟨(R Z3233 u64 64),(R Z6914 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4746 u78 78) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1749,(R Z5177 u86 86),Z1749,Z1749⟩,⟨Z2648,(R (R Z6098 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3550,(R Z7134 u47 47),Z3550,Z3550⟩⟩,⟨⟨Z917,(R (R Z4856 u78 78) u124 124),Z917,Z917⟩,⟨(R Z1971 u104 104),(R Z5424 u91 91),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2758 53),Z6402,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3784,(R (R Z7342 u64 64) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4158 u45 45) u86 86) u109 109),(R (R Z7632 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R Z1207 u32 32),(R Z4968 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2214 u47 47),Z5698,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2978 121),Z6764,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4604,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1500,(R Z5062 u86 86),Z1500,Z1500⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R (R Z5832 u45 45) u109 109) u124 124),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3352,Z6944,Z3352,Z3352⟩⟩,⟨⟨Z657,(R (R (R Z4765 u78 78) u86 86) u124 124),Z657,Z657⟩,⟨Z1796,(R Z5216 u91 91),Z1796,Z1796⟩,⟨Z2675,Z6170,Z2675,Z2675⟩,⟨Z3635,(R Z7179 u95 95),Z3635,Z3635⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4873 u78 78) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2023,(R Z5477 u91 91),Z2023,Z2023⟩,⟨(R u53 Z2809 53),(R Z6510 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3827,Z7390,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R (R Z7452 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),(R (R Z4895 u78 78) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2055,(R Z5505 u91 91),Z2055,Z2055⟩,⟨Z2878,(R Z6630 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z228,(R Z4335 u91 91),(R (R Z7737 u46 46) u95 95),Z228⟩,⟨(R u90 Z1319 90),(R Z5005 u79 79),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2241,Z5759,Z2241,Z2241⟩,⟨Z3066,(R Z6835 u46 46),Z3066,Z3066⟩⟩,⟨⟨Z499,Z4676,Z499,Z499⟩,⟨(R u96 Z1643 96),(R (R Z5112 u86 86) u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5866 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,(R (R Z7024 u47 47) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z758,(R Z4814 u78 78),Z758,Z758⟩,⟨(R u68 Z1848 68),Z5283,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),(R Z6282 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3691,(R (R Z7247 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3990 u78 78) u91 91),(R (R Z7482 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1134,(R (R Z4917 u79 79) u86 86),Z1134,Z1134⟩,⟨(R Z2159 u46 46),Z5558,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2921 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z310,Z4406,(R (R (R Z7790 u64 64) u95 95) u128 128),Z310⟩,⟨Z1344,(R (R Z5026 u79 79) u124 124),Z1344,Z1344⟩,⟨Z2270,(R Z5787 u124 124),Z2270,Z2270⟩,⟨(R Z3180 u64 64),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4722 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1698 65),(R Z5161 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,Z6022,Z2607,Z2607⟩,⟨Z3503,Z7077,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),(R Z4844 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z5304 u124 124),Z1924,Z1924⟩,⟨(R u117 Z2745 117),(R (R Z6345 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3756,(R (R Z7292 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4085 u79 79),(R (R Z7577 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1178,(R (R Z4952 u79 79) u91 91),Z1178,Z1178⟩,⟨Z2184,(R Z5584 u124 124),Z2184,Z2184⟩,⟨(R u121 Z2942 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4565,(R (R (R (R Z7841 u47 47) u64 64) u104 104) u128 128),(R u4 Z352 4)⟩,⟨Z1469,(R (R Z5044 u79 79) u124 124),Z1469,Z1469⟩,⟨(R (R Z2396 u78 78) u109 109),(R (R (R Z5820 u45 45) u109 109) u124 124),(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3254,(R Z6923 u95 95),Z3254,Z3254⟩⟩,⟨⟨Z595,(R (R Z4750 u78 78) u79 79),Z595,Z595⟩,⟨Z1760,(R Z5183 u86 86),Z1760,Z1760⟩,⟨Z2661,Z6110,Z2661,Z2661⟩,⟨Z3586,(R (R Z7142 u47 47) u95 95),Z3586,Z3586⟩⟩,⟨⟨Z938,(R (R (R Z4860 u45 45) u78 78) u109 109),Z938,Z938⟩,⟨(R Z1976 u104 104),(R Z5429 u91 91),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2762 53),Z6422,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3791,(R Z7358 u46 46),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4182 u86 86),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u68 Z174 68)⟩,⟨(R u96 Z1217 96),(R Z4972 u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2220,Z5704,Z2220,Z2220⟩,⟨(R u121 (R u90 Z2982 90) 121),Z6777,(R u121 (R u90 Z2982 90) 121),(R u121 (R u90 Z2982 90) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4615,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1520,(R Z5072 u86 86),Z1520,Z1520⟩,⟨Z2472,(R (R (R Z5836 u45 45) u109 109) u124 124),Z2472,Z2472⟩,⟨Z3359,Z6964,Z3359,Z3359⟩⟩,⟨⟨Z664,(R Z4773 u78 78),Z664,Z664⟩,⟨Z1813,(R Z5221 u91 91),Z1813,Z1813⟩,⟨Z2680,Z6194,Z2680,Z2680⟩,⟨Z3642,(R (R Z7187 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4879 u45 45) u78 78) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2027 u104 104),(R (R (R Z5481 u45 45) u91 91) u109 109),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u53 Z2819 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3831,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R Z7414 u95 95),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),(R Z4884 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2034,(R (R (R Z5486 u45 45) u91 91) u109 109),Z2034,Z2034⟩,⟨(R u117 Z2834 117),Z6562,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4222 u45 45) u109 109),(R (R Z7681 u64 64) u128 128),(R u1 Z193 1)⟩,⟨(R u57 Z1248 57),(R Z4977 u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,(R (R Z5727 u45 45) u109 109),Z2225,Z2225⟩,⟨(R u57 Z3003 57),Z6788,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z436,(R (R (R Z4638 u45 45) u109 109) u124 124),Z436,Z436⟩,⟨Z1564,(R (R Z5095 u86 86) u91 91),Z1564,Z1564⟩,⟨(R (R Z2480 u46 46) u64 64),Z5848,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3382,(R (R Z6981 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z707,(R (R Z4802 u78 78) u91 91),Z707,Z707⟩,⟨Z1818,Z5233,Z1818,Z1818⟩,⟨Z2690,(R Z6222 u47 47),Z2690,Z2690⟩,⟨Z3670,(R Z7198 u46 46),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R Z7462 u104 104),(R u65 Z25 65)⟩,⟨Z1077,(R (R Z4901 u78 78) u124 124),Z1077,Z1077⟩,⟨(R u57 Z2099 57),Z5531,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z6654 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z258,(R Z4354 u91 91),(R (R Z7753 u64 64) u128 128),Z258⟩,⟨(R u90 Z1328 90),(R Z5010 u79 79),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2253,(R (R (R Z5765 u45 45) u109 109) u124 124),Z2253,Z2253⟩,⟨(R Z3075 u64 64),Z6846,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z518,(R Z4682 u124 124),Z518,Z518⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z5135 u86 86) u124 124),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5958,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨Z767,(R Z4819 u78 78),Z767,Z767⟩,⟨(R u68 Z1864 68),(R (R Z5288 u45 45) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),Z6294,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3713,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4018 u45 45) u78 78) u109 109),(R (R Z7488 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1153,(R Z4923 u79 79),Z1153,Z1153⟩,⟨Z2167,(R (R (R Z5563 u45 45) u109 109) u124 124),Z2167,Z2167⟩,⟨(R u121 Z2931 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z332 u79 79),Z4478,(R (R (R Z7807 u64 64) u104 104) u128 128),(R Z332 u79 79)⟩,⟨Z1365,(R (R (R Z5031 u45 45) u79 79) u109 109),Z1365,Z1365⟩,⟨Z2281,(R (R Z5794 u45 45) u109 109),Z2281,Z2281⟩,⟨(R Z3205 u128 128),Z6901,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4739 u78 78) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1726,(R (R (R Z5168 u45 45) u86 86) u109 109),Z1726,Z1726⟩,⟨Z2634,Z6042,Z2634,Z2634⟩,⟨Z3533,(R (R Z7106 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨Z877,(R Z4849 u78 78),Z877,Z877⟩,⟨(R Z1945 u46 46),(R Z5310 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2751 117),Z6362,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3762,(R Z7303 u46 46),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4113 u79 79),(R (R Z7596 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1183,(R (R Z4959 u79 79) u91 91),Z1183,Z1183⟩,⟨Z2189,(R (R Z5682 u45 45) u109 109),Z2189,Z2189⟩,⟨(R u57 Z2947 57),(R Z6744 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4581,(R (R Z7848 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1479,(R Z5049 u79 79),Z1479,Z1479⟩,⟨Z2432,(R (R (R Z5825 u45 45) u109 109) u124 124),Z2432,Z2432⟩,⟨(R Z3263 u95 95),Z6933,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4758 u78 78) u86 86),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1765,(R Z5192 u86 86),Z1765,Z1765⟩,⟨Z2667,Z6142,Z2667,Z2667⟩,⟨Z3595,(R (R Z7166 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4865 u78 78) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2001 u47 47),(R (R (R Z5456 u45 45) u91 91) u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2784 117),(R Z6470 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3801,(R (R Z7366 u46 46) u95 95),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R (R Z7433 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R Z4888 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2041,(R Z5492 u91 91),Z2041,Z2041⟩,⟨(R u117 Z2844 117),(R (R Z6592 u47 47) u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4238,(R (R Z7696 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4995 u79 79),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2232,(R (R Z5731 u45 45) u109 109),Z2232,Z2232⟩,⟨(R u57 Z3013 57),(R (R Z6792 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z462,(R (R Z4646 u45 45) u109 109),Z462,Z462⟩,⟨Z1568,(R Z5103 u86 86),Z1568,Z1568⟩,⟨Z2493,Z5858,Z2493,Z2493⟩,⟨Z3388,(R (R Z7000 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z713,(R (R Z4806 u78 78) u91 91),Z713,Z713⟩,⟨(R u4 Z1828 4),(R (R Z5260 u45 45) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2704,Z6234,Z2704,Z2704⟩,⟨Z3677,(R Z7218 u95 95),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R Z7468 u104 104),(R u65 Z31 65)⟩,⟨Z1088,(R (R (R Z4906 u79 79) u86 86) u91 91),Z1088,Z1088⟩,⟨(R u121 Z2123 121),(R (R Z5543 u45 45) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R (R Z6669 u64 64) u104 104) u128 128),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4363 u91 91),(R (R Z7762 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨(R u90 Z1335 90),(R Z5016 u79 79),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2259,Z5775,Z2259,Z2259⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6853 u47 47) u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4692,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5146 u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2581,Z5974,Z2581,Z2581⟩,⟨Z3470,(R (R Z7052 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R Z783 u32 32),(R Z4824 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u53 Z1887 53),Z5294,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2738 117),Z6310,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3721,(R (R (R Z7282 u64 64) u104 104) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4027 u78 78),(R (R Z7530 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,(R (R (R Z4929 u45 45) u79 79) u109 109),Z1158,Z1158⟩,⟨Z2175,Z5571,Z2175,Z2175⟩,⟨(R u121 Z2935 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4490,(R (R Z7826 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1404,(R (R (R Z5035 u45 45) u79 79) u109 109),Z1404,Z1404⟩,⟨(R Z2293 u124 124),(R Z5808 u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3209,(R Z6908 u95 95),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R (R Z4743 u45 45) u78 78) u79 79) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1736,(R Z5173 u86 86),Z1736,Z1736⟩,⟨Z2645,(R Z6078 u104 104),Z2645,Z2645⟩,⟨Z3542,(R Z7124 u46 46),Z3542,Z3542⟩⟩,⟨⟨(R u90 Z899 90),(R Z4853 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1967,(R Z5421 u91 91),Z1967,Z1967⟩,⟨(R u53 Z2755 53),(R Z6390 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3778,(R Z7323 u95 95),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4134 u86 86),(R (R Z7627 u46 46) u47 47),(R u68 Z167 68)⟩,⟨Z1195,(R (R Z4964 u79 79) u91 91),Z1195,Z1195⟩,⟨(R Z2210 u47 47),(R (R Z5686 u45 45) u109 109),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2952 57),Z6751,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4596,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1497 u95 95),(R (R Z5054 u79 79) u124 124),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2448 u109 109),(R (R (R Z5829 u45 45) u109 109) u124 124),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3339,Z6941,Z3339,Z3339⟩⟩,⟨⟨Z653,(R (R Z4762 u78 78) u86 86),Z653,Z653⟩,⟨Z1788,(R Z5213 u91 91),Z1788,Z1788⟩,⟨Z2672,Z6162,Z2672,Z2672⟩,⟨Z3620,(R (R Z7172 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z976 4),(R Z4870 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2018,(R Z5471 u91 91),Z2018,Z2018⟩,⟨Z2806,(R (R Z6492 u64 64) u128 128),Z2806,Z2806⟩,⟨Z3809,(R (R Z7376 u64 64) u128 128),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R (R Z7443 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R Z4892 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2050,(R Z5498 u91 91),Z2050,Z2050⟩,⟨(R u117 Z2848 117),(R Z6606 u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4314 u91 91),(R Z7728 u46 46),(R u65 Z218 65)⟩,⟨(R u90 Z1315 90),(R Z5001 u79 79),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2236,Z5748,Z2236,Z2236⟩,⟨(R u121 Z3037 121),(R Z6823 u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u90 Z482 90),Z4656,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1572,(R (R (R Z5107 u45 45) u86 86) u109 109),Z1572,Z1572⟩,⟨(R (R Z2505 u104 104) u128 128),Z5862,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3415,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z722,(R (R (R Z4810 u78 78) u91 91) u124 124),Z722,Z722⟩,⟨(R u4 Z1836 4),Z5275,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2716 u124 124),(R Z6269 u104 104),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3684,(R Z7229 u95 95),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z35,(R Z3963 u124 124),(R Z7474 u104 104),Z35⟩,⟨Z1101,(R (R Z4912 u79 79) u86 86),Z1101,Z1101⟩,⟨Z2138,Z5553,Z2138,Z2138⟩,⟨(R u57 Z2917 57),(R Z6678 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z302,(R (R Z4390 u45 45) u109 109),(R (R (R Z7781 u64 64) u95 95) u128 128),Z302⟩,⟨(R u90 Z1339 90),(R (R (R Z5021 u45 45) u79 79) u109 109),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2267,Z5781,Z2267,Z2267⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6877 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4699 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u1 Z1672 1),(R (R (R Z5157 u45 45) u86 86) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2599,(R Z6006 u104 104),Z2599,Z2599⟩,⟨Z3495,(R (R Z7067 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4841 u45 45) u78 78) u109 109),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u117 Z1907 117),(R Z5300 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),(R Z6334 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3727,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4061 u79 79) u91 91),(R (R Z7566 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1174,(R (R Z4934 u79 79) u124 124),Z1174,Z1174⟩,⟨Z2179,Z5579,Z2179,Z2179⟩,⟨(R u121 Z2939 121),(R Z6725 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4547,(R (R Z7832 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z5041 u79 79),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2388,Z5816,Z2388,Z2388⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z6916 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4747 u78 78) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1750,(R Z5178 u86 86),Z1750,Z1750⟩,⟨Z2649,(R (R Z6100 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3577,Z7135,Z3577,Z3577⟩⟩,⟨⟨Z922,(R Z4857 u78 78),Z922,Z922⟩,⟨(R Z1972 u104 104),(R Z5425 u91 91),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2759 53),Z6406,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3786,(R Z7349 u46 46),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4162 u86 86),(R (R Z7642 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R Z1208 u32 32),(R Z4969 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2215 u47 47),(R Z5699 u124 124),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u90 Z2979 90) 121),Z6769,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4608,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1508,(R Z5064 u86 86),Z1508,Z1508⟩,⟨(R Z2452 u79 79),(R (R Z5833 u45 45) u109 109),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3353,(R (R Z6945 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z658,(R (R Z4766 u78 78) u86 86),Z658,Z658⟩,⟨Z1799,(R Z5217 u91 91),Z1799,Z1799⟩,⟨Z2677,Z6174,Z2677,Z2677⟩,⟨Z3637,(R Z7184 u46 46),Z3637,Z3637⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4876 u45 45) u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2024 u104 104),(R (R Z5478 u91 91) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u53 Z2810 53),Z6514,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3828,(R (R Z7391 u64 64) u128 128),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R (R Z7457 u46 46) u95 95),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),(R Z4896 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2056,(R Z5508 u91 91),Z2056,Z2056⟩,⟨(R Z2880 u64 64),Z6634,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z236,(R (R (R Z4338 u45 45) u91 91) u109 109),(R (R Z7738 u47 47) u95 95),Z236⟩,⟨(R u90 Z1320 90),(R Z5006 u79 79),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2242,(R (R Z5761 u45 45) u109 109),Z2242,Z2242⟩,⟨Z3068,(R (R Z6838 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨Z512,Z4678,Z512,Z512⟩,⟨(R u96 Z1644 96),(R Z5113 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5867 u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3424,(R (R (R Z7026 u64 64) u104 104) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z759,(R Z4815 u78 78),Z759,Z759⟩,⟨(R u68 Z1853 68),Z5284,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),(R Z6284 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3692,(R Z7254 u47 47),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3994 u78 78),(R (R Z7483 u46 46) u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,(R (R (R Z4918 u79 79) u86 86) u124 124),Z1135,Z1135⟩,⟨(R Z2161 u46 46),(R (R Z5559 u45 45) u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2922 57),(R (R Z6688 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z323,(R Z4410 u124 124),(R (R (R Z7791 u46 46) u47 47) u95 95),Z323⟩,⟨Z1346,(R Z5027 u79 79),Z1346,Z1346⟩,⟨Z2272,(R (R Z5790 u45 45) u109 109),Z2272,Z2272⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6883 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4733 u78 78) u79 79) u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1700 65),(R (R Z5162 u86 86) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,(R (R Z6026 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3505,(R Z7078 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),(R Z4845 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z5305,Z1925,Z1925⟩,⟨(R u117 Z2747 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3758,Z7295,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4087 u79 79),(R Z7584 u46 46),(R u68 Z159 68)⟩,⟨(R Z1179 u95 95),(R (R Z4955 u79 79) u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2185,Z5586,Z2185,Z2185⟩,⟨(R u121 Z2943 121),Z6732,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4566,(R (R (R Z7842 u64 64) u104 104) u128 128),(R u4 Z353 4)⟩,⟨Z1470,(R Z5045 u79 79),Z1470,Z1470⟩,⟨(R (R Z2397 u78 78) u109 109),(R (R Z5821 u45 45) u109 109),(R (R Z2397 u78 78) u109 109),(R (R Z2397 u78 78) u109 109)⟩,⟨(R Z3258 u128 128),(R Z6928 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z599,(R (R (R Z4753 u78 78) u86 86) u91 91),Z599,Z599⟩,⟨Z1761,(R Z5186 u86 86),Z1761,Z1761⟩,⟨Z2662,Z6114,Z2662,Z2662⟩,⟨Z3589,(R (R (R Z7144 u64 64) u95 95) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z956,(R Z4861 u78 78),Z956,Z956⟩,⟨Z1977,(R Z5430 u91 91),Z1977,Z1977⟩,⟨(R u53 Z2763 53),(R Z6426 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3792,(R Z7359 u47 47),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z175,(R Z4194 u91 91),(R (R Z7666 u64 64) u128 128),Z175⟩,⟨(R u96 Z1226 96),(R Z4973 u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2221,(R Z5706 u124 124),Z2221,Z2221⟩,⟨Z2999,(R (R Z6778 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z427 65),Z4619,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R Z5088 u86 86) u91 91),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5837 u45 45) u109 109),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3373,(R Z6967 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z666,(R (R (R Z4776 u45 45) u78 78) u109 109),Z666,Z666⟩,⟨Z1814,Z5223,Z1814,Z1814⟩,⟨Z2681,Z6206,Z2681,Z2681⟩,⟨Z3644,Z7189,Z3644,Z3644⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R (R Z4880 u45 45) u78 78) u109 109) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2028 u104 104),(R (R (R Z5482 u45 45) u91 91) u109 109),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u53 Z2820 53),Z6538,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3833,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,Z7421,(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),(R Z4885 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2038,(R (R (R Z5487 u45 45) u91 91) u109 109),Z2038,Z2038⟩,⟨(R u117 Z2835 117),(R (R Z6565 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4230,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u57 Z1250 57),(R Z4978 u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2226,(R (R Z5728 u45 45) u109 109),Z2226,Z2226⟩,⟨(R u57 Z3010 57),(R Z6789 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z440,(R (R Z4641 u45 45) u109 109),Z440,Z440⟩,⟨Z1565,(R (R Z5096 u86 86) u91 91),Z1565,Z1565⟩,⟨Z2481,(R Z5854 u124 124),Z2481,Z2481⟩,⟨Z3384,(R (R Z6991 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z708,(R (R Z4803 u78 78) u91 91),Z708,Z708⟩,⟨(R u4 Z1822 4),Z5234,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2693,Z6226,Z2693,Z2693⟩,⟨Z3671,(R Z7199 u47 47),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,Z7463,(R u65 Z28 65)⟩,⟨Z1082,(R (R Z4902 u78 78) u124 124),Z1082,Z1082⟩,⟨(R u121 Z2112 121),(R (R Z5534 u45 45) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2907 u128 128),(R (R Z6658 u46 46) u104 104),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4358 u91 91) u124 124),(R (R (R Z7758 u64 64) u104 104) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨(R u90 Z1329 90),(R Z5011 u79 79),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2254,(R (R Z5766 u45 45) u109 109),Z2254,Z2254⟩,⟨Z3076,(R (R Z6847 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4683 u124 124),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5136 u86 86),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5962,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3456,(R (R Z7036 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z773,(R Z4820 u78 78),Z773,Z773⟩,⟨(R Z1865 u104 104),(R (R (R Z5289 u45 45) u109 109) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2735 53),Z6298,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3716,Z7276,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4019 u45 45) u78 78) u109 109),Z7499,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1154,(R Z4926 u79 79),Z1154,Z1154⟩,⟨Z2169,(R (R Z5564 u45 45) u109 109),Z2169,Z2169⟩,⟨(R u121 Z2932 121),(R Z6702 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4482 u45 45) u109 109),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z333 u79 79)⟩,⟨Z1367,(R (R (R Z5032 u45 45) u79 79) u109 109),Z1367,Z1367⟩,⟨(R Z2289 u124 124),(R (R Z5795 u45 45) u109 109),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3206 u128 128),Z6902,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4740 u78 78) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1729,(R (R (R (R Z5169 u45 45) u86 86) u109 109) u124 124),Z1729,Z1729⟩,⟨Z2635,Z6054,Z2635,Z2635⟩,⟨Z3536,(R Z7114 u46 46),Z3536,Z3536⟩⟩,⟨⟨(R Z885 u26 26),(R Z4850 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1948 u46 46),Z5312,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2752 117),Z6370,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3763,(R Z7304 u47 47),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4115 u79 79),(R (R Z7601 u46 46) u95 95),(R u68 Z164 68)⟩,⟨Z1186,(R (R Z4960 u79 79) u91 91),Z1186,Z1186⟩,⟨Z2191,(R (R Z5683 u45 45) u109 109),Z2191,Z2191⟩,⟨(R u57 Z2948 57),(R Z6745 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4582,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1481,(R Z5050 u79 79),Z1481,Z1481⟩,⟨Z2433,(R (R Z5826 u45 45) u109 109),Z2433,Z2433⟩,⟨Z3317,Z6934,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4759 u78 78) u86 86),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1771,(R Z5208 u91 91),Z1771,Z1771⟩,⟨Z2668,(R Z6146 u104 104),Z2668,Z2668⟩,⟨Z3596,(R (R Z7167 u46 46) u47 47),Z3596,Z3596⟩⟩,⟨⟨(R Z969 u91 91),(R Z4866 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2002 u47 47),(R Z5462 u91 91),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2785 117),Z6474,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3803,(R (R Z7367 u47 47) u95 95),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,Z7439,(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R Z4889 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2042,(R Z5493 u91 91),Z2042,Z2042⟩,⟨(R u117 Z2845 117),(R (R (R Z6597 u64 64) u95 95) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4239,(R (R (R Z7704 u64 64) u95 95) u128 128),(R u65 Z212 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4998 u79 79),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2233,Z5734,Z2233,Z2233⟩,⟨(R u57 Z3014 57),(R (R Z6805 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4647 u45 45) u109 109),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1569,(R Z5104 u86 86),Z1569,Z1569⟩,⟨(R (R Z2501 u104 104) u128 128),Z5859,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3390,(R Z7004 u95 95),Z3390,Z3390⟩⟩,⟨⟨Z716,(R (R Z4807 u78 78) u91 91),Z716,Z716⟩,⟨(R u4 Z1831 4),Z5266,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2705,Z6250,Z2705,Z2705⟩,⟨Z3680,Z7220,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,Z7469,(R u65 Z32 65)⟩,⟨Z1090,(R (R Z4907 u79 79) u86 86),Z1090,Z1090⟩,⟨(R u121 Z2125 121),(R Z5548 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2911 u104 104) u128 128),(R (R (R Z6670 u64 64) u104 104) u128 128),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z281,(R Z4366 u91 91),(R (R (R Z7765 u46 46) u64 64) u128 128),Z281⟩,⟨(R u90 Z1336 90),(R Z5017 u79 79),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2261,(R Z5776 u124 124),Z2261,Z2261⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4694,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1659,(R Z5147 u86 86),Z1659,Z1659⟩,⟨Z2582,Z5986,Z2582,Z2582⟩,⟨Z3471,Z7053,Z3471,Z3471⟩⟩,⟨⟨(R Z784 u32 32),(R Z4825 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1893 u45 45),Z5296,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u117 Z2739 117),Z6322,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3722,(R Z7283 u46 46),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4038 u78 78) u124 124),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1161,(R Z4930 u79 79),Z1161,Z1161⟩,⟨Z2176,Z5573,Z2176,Z2176⟩,⟨(R u121 Z2936 121),Z6714,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4498,(R (R Z7827 u46 46) u47 47),(R u4 Z340 4)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5036 u79 79),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R Z2294 u124 124),Z5809,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3211,Z6912,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4744 u78 78) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1743,(R Z5174 u86 86),Z1743,Z1743⟩,⟨Z2646,Z6082,Z2646,Z2646⟩,⟨Z3543,(R (R Z7127 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u90 Z905 90),(R Z4854 u78 78),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1968,(R Z5422 u91 91),Z1968,Z1968⟩,⟨(R u53 Z2756 53),Z6394,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3780,Z7330,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4142 u86 86),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1198,(R (R Z4965 u79 79) u91 91),Z1198,Z1198⟩,⟨(R Z2212 u47 47),Z5693,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2954 57),(R Z6755 u95 95),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4599,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1498,(R (R Z5055 u79 79) u124 124),Z1498,Z1498⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z5830 u45 45) u109 109),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3341,(R Z6942 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z654,(R (R Z4763 u78 78) u86 86),Z654,Z654⟩,⟨Z1789,(R (R (R Z5214 u45 45) u91 91) u109 109),Z1789,Z1789⟩,⟨Z2673,(R (R Z6166 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3632,Z7175,Z3632,Z3632⟩⟩,⟨⟨(R u4 Z978 4),(R Z4871 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2020,(R (R (R Z5473 u45 45) u91 91) u109 109),Z2020,Z2020⟩,⟨(R u53 Z2807 53),Z6502,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3823,(R (R Z7384 u46 46) u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R Z7449 u46 46),(R u1 Z17 1)⟩,⟨(R u53 Z1038 53),(R Z4893 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2052,(R Z5502 u91 91),Z2052,Z2052⟩,⟨Z2859,Z6622,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z219 65),(R Z4327 u91 91),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u90 Z1316 90),(R Z5003 u79 79),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2238,Z5749,Z2238,Z2238⟩,⟨(R u121 Z3039 121),(R Z6825 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4666,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1573,(R Z5108 u86 86),Z1573,Z1573⟩,⟨(R (R Z2506 u104 104) u128 128),Z5864,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3417,(R (R Z7015 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4811 u78 78) u91 91),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u4 Z1837 4),(R (R Z5277 u45 45) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2717 u124 124),(R Z6270 u104 104),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3686,(R (R Z7237 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3976 u78 78) u79 79),(R (R Z7475 u46 46) u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1129,(R (R (R (R Z4913 u45 45) u79 79) u86 86) u109 109),Z1129,Z1129⟩,⟨Z2151,Z5555,Z2151,Z2151⟩,⟨(R u57 Z2918 57),Z6682,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z303,Z4394,(R (R (R (R Z7786 u64 64) u95 95) u104 104) u128 128),Z303⟩,⟨(R u90 Z1340 90),(R Z5024 u79 79),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2268,(R Z5783 u124 124),Z2268,Z2268⟩,⟨Z3158,(R Z6879 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z554 4),Z4707,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1689 65),(R Z5159 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6010,Z2602,Z2602⟩,⟨Z3496,Z7071,Z3496,Z3496⟩⟩,⟨⟨(R u1 Z814 1),(R Z4842 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1909 117),Z5302,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),(R Z6340 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3729,(R Z7290 u47 47),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4063 u79 79) u91 91),(R Z7574 u46 46),(R u4 Z145 4)⟩,⟨(R Z1176 u95 95),(R Z4935 u79 79),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2180,Z5582,Z2180,Z2180⟩,⟨(R u121 Z2940 121),Z6726,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4551,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u4 Z347 4)⟩,⟨Z1447,(R Z5042 u79 79),Z1447,Z1447⟩,⟨Z2391,(R (R Z5817 u45 45) u109 109),Z2391,Z2391⟩,⟨(R (R Z3235 u47 47) u64 64),Z6919,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4748 u78 78) u79 79) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1752,(R Z5179 u86 86),Z1752,Z1752⟩,⟨Z2659,Z6102,Z2659,Z2659⟩,⟨Z3579,(R (R Z7136 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨Z928,(R Z4858 u78 78),Z928,Z928⟩,⟨(R Z1973 u104 104),(R Z5427 u91 91),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2760 53),Z6410,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3787,(R (R Z7352 u64 64) u128 128),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4166 u86 86),(R (R Z7651 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u96 Z1213 96),(R Z4970 u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2216,Z5700,Z2216,Z2216⟩,⟨(R u121 Z2980 121),(R Z6770 u95 95),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4609 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1509,(R (R (R Z5065 u45 45) u86 86) u109 109),Z1509,Z1509⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z5834 u45 45) u109 109),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3355,(R (R Z6958 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z660,(R (R Z4767 u78 78) u86 86),Z660,Z660⟩,⟨Z1805,(R (R Z5219 u91 91) u124 124),Z1805,Z1805⟩,⟨Z2678,Z6182,Z2678,Z2678⟩,⟨Z3639,(R Z7185 u47 47),Z3639,Z3639⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4877 u45 45) u78 78) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2025 u104 104),(R Z5479 u91 91),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u53 Z2817 53),Z6526,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3829,(R (R Z7392 u46 46) u47 47),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R (R Z7458 u47 47) u95 95),(R u65 Z22 65)⟩,⟨(R u117 Z1065 117),(R (R Z4898 u78 78) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2083,(R (R Z5524 u45 45) u109 109),Z2083,Z2083⟩,⟨(R Z2881 u64 64),(R Z6642 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z248,(R Z4342 u91 91),(R (R (R Z7740 u64 64) u95 95) u128 128),Z248⟩,⟨(R u90 Z1322 90),(R Z5007 u79 79),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2243,(R (R Z5762 u45 45) u109 109),Z2243,Z2243⟩,⟨Z3072,(R Z6842 u104 104),Z3072,Z3072⟩⟩,⟨⟨Z514,Z4679,Z514,Z514⟩,⟨(R u96 Z1646 96),(R Z5114 u86 86),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5868,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3425,(R (R Z7030 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z760,(R Z4816 u78 78),Z760,Z760⟩,⟨(R u68 Z1854 68),(R (R Z5285 u45 45) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z6286,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3696,(R (R Z7256 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4002 u78 78),(R Z7484 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1137,(R (R Z4919 u79 79) u86 86),Z1137,Z1137⟩,⟨(R Z2162 u46 46),(R (R Z5560 u45 45) u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2928 57),(R Z6694 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4414,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R Z328 u79 79)⟩,⟨Z1347,(R Z5028 u79 79),Z1347,Z1347⟩,⟨Z2273,(R (R Z5791 u45 45) u109 109),Z2273,Z2273⟩,⟨(R (R Z3182 u46 46) u64 64),Z6896,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4734 u78 78) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1706,(R Z5163 u86 86),Z1706,Z1706⟩,⟨Z2610,Z6030,Z2610,Z2610⟩,⟨Z3527,(R Z7079 u47 47),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4846 u78 78) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z5306,Z1928,Z1928⟩,⟨(R u117 Z2748 117),(R (R Z6348 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3759,Z7297,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4089 u45 45) u79 79) u109 109),(R (R Z7587 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R Z1180 u95 95),(R (R Z4956 u79 79) u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2186,(R (R Z5664 u45 45) u109 109),Z2186,Z2186⟩,⟨(R u121 Z2944 121),Z6733,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4567,(R (R Z7843 u46 46) u47 47),(R u68 Z361 68)⟩,⟨Z1471,(R Z5046 u79 79),Z1471,Z1471⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z5822 u45 45) u109 109),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z6929 u47 47),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z602,(R (R Z4754 u78 78) u86 86),Z602,Z602⟩,⟨Z1762,(R Z5188 u86 86),Z1762,Z1762⟩,⟨Z2663,Z6122,Z2663,Z2663⟩,⟨Z3591,(R (R Z7157 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R Z964 u91 91),(R Z4862 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1978,(R (R (R Z5446 u45 45) u91 91) u109 109),Z1978,Z1978⟩,⟨(R u117 Z2780 117),Z6442,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3793,Z7360,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4198,(R (R Z7672 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u96 Z1228 96),(R Z4974 u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2222,Z5707,Z2222,Z2222⟩,⟨(R u57 Z3000 57),Z6781,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4622 u45 45) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1530 96),(R (R Z5090 u86 86) u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5838,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3375,(R (R Z6970 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z669,(R Z4777 u78 78),Z669,Z669⟩,⟨Z1815,(R (R Z5227 u45 45) u109 109),Z1815,Z1815⟩,⟨Z2683,(R Z6210 u104 104),Z2683,Z2683⟩,⟨Z3645,Z7190,Z3645,Z3645⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4881 u45 45) u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2029,(R (R (R Z5483 u45 45) u91 91) u109 109),Z2029,Z2029⟩,⟨(R u53 Z2821 53),Z6542,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3835,(R (R Z7397 u64 64) u128 128),Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29844 ok29844)
