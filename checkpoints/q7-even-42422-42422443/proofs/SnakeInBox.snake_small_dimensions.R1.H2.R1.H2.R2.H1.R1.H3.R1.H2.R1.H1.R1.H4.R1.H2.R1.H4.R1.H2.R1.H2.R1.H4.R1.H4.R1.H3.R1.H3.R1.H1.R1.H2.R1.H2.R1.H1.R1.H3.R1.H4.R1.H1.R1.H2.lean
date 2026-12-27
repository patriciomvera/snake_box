import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s30007 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102265185689658) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 7896044232040197341236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 103363488743436) (lf 14564270279) (lf 14564270279)) (lf 8523735143)) (node (node (lf 1384601) (lf 1080976069681348684) (lf 1384601) (lf 1384601)) (node (lf 34637904994343) (lf 131956831289446) (lf 34637904994343) (lf 34637904994343)) (node (lf 16175079629) (lf 990883187419037716) (lf 16175079629) (lf 16175079629)) (lf 2039929)) (node (node (lf 12013707411) (lf 1080976068271767580) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 9371981942711529554020) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117012018962432152) (lf 6936768493214165762080) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3293463)) (node (node (lf 15944730714125) (lf 1144031963700510806) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819341497) (lf 15235268670) (lf 12819341497) (lf 12819341497)) (node (lf 62129454243913) (lf 118759604551736) (lf 62129454243913) (lf 62129454243913)) (lf 3375457))) (node (node (node (lf 1335431) (lf 1144009971790233646) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 8855401024664405458996) (lf 7046766629) (lf 7046766629)) (node (lf 1679563) (lf 6124994650483552600078) (lf 1679563) (lf 1679563)) (lf 9372026984762097385646)) (node (node (lf 13624369291) (lf 1026943869403299936) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 9150512904345811009594) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 107762072190996) (lf 14430134467) (lf 14430134467)) (lf 1121531562716496056)) (node (node (lf 1237015) (lf 1035953265466703900) (lf 1237015) (lf 1237015)) (node (lf 1405189058262794264) (lf 124803965763596) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1576312652513853518) (lf 107762877497376) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3227943)) (node (node (lf 87421577519247) (lf 9371756733043346669614) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 5903597691702104670220) (lf 1597507) (lf 1597507)) (node (lf 136904835899593) (lf 14765490236) (lf 136904835899593) (lf 136904835899593)) (lf 3375473))) (node (node (node (lf 1105927) (lf 13825515598) (lf 1105927) (lf 1105927)) (node (lf 3959775267) (lf 131953878499386) (lf 3959775267) (lf 3959775267)) (node (lf 112713566560397) (lf 96766553096206) (lf 112713566560397) (lf 112713566560397)) (lf 811059)) (node (node (lf 113811198713999) (lf 102265185058844) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686377) (lf 8486430127586663841868) (lf 16174686377) (lf 16174686377)) (node (lf 103367511405016791359471638) (lf 7969822184643240591382) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17114775742)) (node (node (lf 5972893719) (lf 837768497341087796) (lf 5972893719) (lf 5972893719)) (node (lf 11584834534455803985946) (lf 1022405086409916438) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1859779) (lf 6789194543922755797030) (lf 1859779) (lf 1859779)) (lf 3227961)) (node (node (lf 10625756950164750401552) (lf 7600977388355065577518) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1026930679425286276) (lf 81373255860236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811051) (lf 14765719640) (lf 811051) (lf 811051)) (lf 3219847))) (node (node (node (lf 204817) (lf 16643981319) (lf 204817) (lf 204817)) (node (lf 12685025445) (lf 139651802185806) (lf 12685025445) (lf 12685025445)) (node (lf 13893197967) (lf 82473304375316) (lf 13893197967) (lf 13893197967)) (lf 16443547829)) (node (node (lf 9731956877) (lf 13825064988) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579221) (lf 8486529207877977800782) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769431) (lf 87971265249306) (lf 66526963769431) (lf 66526963769431)) (lf 3195149)) (node (node (lf 14564139161) (lf 963872585442574394) (lf 14564139161) (lf 14564139161)) (node (lf 4094074909) (lf 1044959918857977888) (lf 4094074909) (lf 4094074909)) (node (lf 57731273252903) (lf 7305793455477668479024) (lf 57731273252903) (lf 57731273252903)) (lf 3457357)) (node (node (lf 1351717) (lf 8486529190285791756334) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 87970325725196) (lf 127008023044291) (lf 127008023044291)) (lf 925805) (lf 95666571690012)))) (node (node (node (node (lf 548871) (lf 131951999639664) (lf 548871) (lf 548871)) (node (lf 783718705347707014) (lf 9150422829054728552500) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012101) (lf 108861046964236) (lf 15638012101) (lf 15638012101)) (lf 8523735087)) (node (node (lf 1006739467) (lf 1117005965339246597) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 139654083887216) (lf 34637770711055) (lf 34637770711055)) (node (lf 16175079569) (lf 990888684977258516) (lf 16175079569) (lf 16175079569)) (lf 1693419988264353848)) (node (node (lf 14161207443) (lf 1026933971449659420) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 9372063008604333998182) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832722075) (lf 6936804522011184791584) (lf 14832722075) (lf 14832722075)) (lf 3244315)) (node (node (lf 33537319477269) (lf 1080989265498603620) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819308705) (lf 124807858077766) (lf 12819308705) (lf 12819308705)) (node (lf 66528037642313) (lf 7305766440476973973564) (lf 66528037642313) (lf 66528037642313)) (lf 3375461))) (node (node (node (lf 1335443) (lf 1026919680013271092) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 8855464075059188760628) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 6936696425724523053070) (lf 13893197963) (lf 13893197963)) (lf 1657386792662171696)) (node (node (lf 42333143965709) (lf 1117018059967332359) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 8855401027962940342330) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973368901) (lf 14765162516) (lf 5973368901) (lf 5973368901)) (lf 3113020)) (node (node (lf 118207768879251) (lf 1080990361923141660) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622837) (lf 1022413881966198798) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457315872) (lf 118757993938976) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162411)) (node (node (lf 720663361889681550) (lf 117659421818926) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14161584323) (lf 78074720927756) (lf 14161584323) (lf 14161584323)) (node (lf 9150666052579048063176) (lf 118760007204926) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3482023))) (node (node (node (lf 581639) (lf 14362001415) (lf 581639) (lf 581639)) (node (lf 1400995) (lf 117661435084876) (lf 1400995) (lf 1400995)) (node (lf 15906611405) (lf 103363622961166) (lf 15906611405) (lf 15906611405)) (lf 2007267)) (node (node (lf 6420178585566483398790) (lf 126454441230364) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686353) (lf 9150548943038434689100) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415255) (lf 7969840199041750106134) (lf 135804250415255) (lf 135804250415255)) (lf 3195139)) (node (node (lf 3825475609) (lf 1144013272002838580) (lf 3825475609) (lf 3825475609)) (node (lf 103916399648923) (lf 124804636852246) (lf 103916399648923) (lf 103916399648923)) (node (lf 13134568226422340206660) (lf 8560118003799113007142) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3391803)) (node (node (lf 15100813465) (lf 8855355985369596788782) (lf 15100813465) (lf 15100813465)) (node (lf 56630687899719) (lf 6936669403027247153164) (lf 56630687899719) (lf 56630687899719)) (lf 1941731) (lf 3441021))) (node (node (node (lf 79791760605869320014184452) (lf 17046757502) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15906349233) (lf 131955757547606) (lf 15906349233) (lf 15906349233)) (node (lf 1071970524325265550) (lf 990876590349172756) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121147495)) (node (node (lf 10805715085) (lf 15435874332) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 8486529212276024311894) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901657) (lf 103364428267546) (lf 8120901657) (lf 8120901657)) (lf 3211535)) (node (node (lf 1270030489893355530) (lf 1035940075085283404) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 1548469) (lf 1022418281489170468) (lf 1548469) (lf 1548469)) (node (lf 131407277777095) (lf 108863462883376) (lf 131407277777095) (lf 131407277777095)) (lf 3375445)) (node (node (lf 10773348927599102173188) (lf 9372026949020989390894) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8486466154191170060422) (lf 91268860657676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 893005) (lf 102263507337244)))) (node (node (node (node (lf 286739) (lf 139648581034110) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 9150503893848021368884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 9396011020) (lf 1663051) (lf 1663051)) (lf 16175194319)) (node (node (lf 9597722763) (lf 1026938371845161046) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 8412634134196832010298) (lf 105015240155303) (lf 105015240155303)) (node (lf 1080987069697327248) (lf 101165002326036) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 136905641238745)) (node (node (lf 1946361877) (lf 1144027563506122780) (lf 1946361877) (lf 1946361877)) (node (lf 9002839869819446395028) (lf 1022401787203895308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120960373571738) (lf 7969840204539308245024) (lf 120960373571738) (lf 120960373571738)) (lf 3178785)) (node (node (lf 10478020867438799962124) (lf 1144040759793533030) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12685025441) (lf 1044959922616074328) (lf 12685025441) (lf 12685025441)) (node (lf 136904835916005) (lf 107764756545596) (lf 136904835916005) (lf 136904835916005)) (lf 3359079))) (node (node (node (lf 106501) (lf 1144013270325116980) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 9372026952319524274228) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 8560027918612425900046) (lf 42336231399437) (lf 42336231399437)) (lf 16175177961)) (node (node (lf 9887797112474236461060) (lf 1117019160351539302) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1369155862660448272) (lf 9371954898024021098554) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 186922480205844) (lf 84672461881366) (lf 186922480205844) (lf 186922480205844)) (lf 69826438225983)) (node (node (lf 7895918115861830975622) (lf 1144046255204073500) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 1022407285298987028) (lf 16711622809) (lf 16711622809)) (node (lf 123709890961569) (lf 127554087092256) (lf 123709890961569) (lf 123709890961569)) (lf 3244337)) (node (node (lf 855771350710796430) (lf 131953073193006) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 6493920523659648335884) (lf 1613893) (lf 1613893)) (node (lf 9150666052579047833768) (lf 14765555780) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539315))) (node (node (node (lf 1630343) (lf 15033171975) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 136353133035596) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 108861181181966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023635)) (node (node (lf 7600842271574514024582) (lf 11677319196) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3959840787) (lf 9150666036628746534988) (lf 3959840787) (lf 3959840787)) (node (lf 972895731106496662) (lf 107762206408726) (lf 972895731106496662) (lf 972895731106496662)) (lf 3514795)) (node (node (lf 10805780631) (lf 14362591318) (lf 10805780631) (lf 10805780631)) (node (lf 855787295844221082) (lf 15234973722) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 128108474179749) (lf 108862791794726) (lf 128108474179749) (lf 128108474179749)) (lf 3547567)) (node (node (lf 2617548835) (lf 8486430111093989425198) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 6125039685380314759180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1958091) (lf 3359103))) (node (node (node (lf 1646727) (lf 1026922978548154426) (lf 1646727) (lf 1646727)) (node (lf 846773498378748044) (lf 126458870415456) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 13893214353) (lf 6789122476433113088020) (lf 13893214353) (lf 13893214353)) (lf 7986798679)) (node (node (lf 1319057) (lf 927843783054671900) (lf 1319057) (lf 1319057)) (node (lf 103916265447603) (lf 9372062999808240975958) (lf 103916265447603) (lf 103916265447603)) (node (lf 123709622509721) (lf 118757591285786) (lf 123709622509721) (lf 123709622509721)) (lf 3195157)) (node (node (lf 10671579275) (lf 1008919576832639054) (lf 10671579275) (lf 10671579275)) (node (lf 12819325087) (lf 1022418282294476848) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 127555160834096) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178841)) (node (node (lf 125906229436579) (lf 117659824472116) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 96766418878476) (lf 4899528773) (lf 4899528773)) (lf 15906676941) (lf 139646903238684)))) (node (node (node (node (lf 1204357) (lf 963865986829303854) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 9150512901047276126260) (lf 3825541159) (lf 3825541159)) (node (lf 5302214723) (lf 990873291411587086) (lf 5302214723) (lf 5302214723)) (lf 16040911023)) (node (node (lf 10403045515) (lf 1117010364392734806) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221903) (lf 7896134307331279798330) (lf 131403519221903) (lf 131403519221903)) (node (lf 712787) (lf 846758100114833428) (lf 712787) (lf 712787)) (lf 1121531563521933528)) (node (node (lf 83572884127876) (lf 1144031961552699420) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524279119897) (lf 1022420478901846028) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332690001999) (lf 103364830920736) (lf 53332690001999) (lf 53332690001999)) (lf 3178789)) (node (node (lf 105014166282395) (lf 7600869301964008489006) (lf 105014166282395) (lf 105014166282395)) (node (lf 104466222612640) (lf 1859804) (lf 104466222612640) (lf 104466222612640)) (node (lf 136904835915977) (lf 990910677894496316) (lf 136904835915977) (lf 136904835915977)) (lf 3228009))) (node (node (node (lf 1155205) (lf 13690830853) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 117660227125306) (lf 15637815465) (lf 15637815465)) (node (lf 1495254455082844172) (lf 91268994875406) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 974947)) (node (node (lf 1171471) (lf 1144050653720461432) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 9371972912422530613306) (lf 11879702697) (lf 11879702697)) (node (lf 52232775720983) (lf 87970996813846) (lf 52232775720983) (lf 52232775720983)) (lf 1720444884026638398)) (node (node (lf 1253401) (lf 963865988372807726) (lf 1253401) (lf 1253401)) (node (lf 34638710399003) (lf 124809334915092) (lf 34638710399003) (lf 34638710399003)) (node (lf 827491) (lf 108862657576996) (lf 827491) (lf 827491)) (lf 3506485)) (node (node (lf 10625756950164750401552) (lf 7896044228741662457902) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125907840311491) (lf 7969660049559096819724) (lf 125907840311491) (lf 125907840311491)) (node (lf 892971) (lf 120959567380550) (lf 892971) (lf 892971)) (lf 3424633))) (node (node (node (lf 598023) (lf 15435874309) (lf 598023) (lf 598023)) (node (lf 12685025451) (lf 125358150811726) (lf 12685025451) (lf 12685025451)) (node (lf 12322920488879339946054) (lf 127552879132686) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1728691)) (node (node (lf 3288473615) (lf 1080962874132037660) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 8855401038958056620110) (lf 12550824099) (lf 12550824099)) (node (lf 1108003719927611542) (lf 10067099670) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227913)) (node (node (lf 12416393365) (lf 16107421808) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 1022425977802244128) (lf 1548349) (lf 1548349)) (node (lf 8707908163813707907236) (lf 8560118009296671146032) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227975)) (node (node (lf 11476983971) (lf 8855401021365870575662) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 7969714092754625363980) (lf 127007486189767) (lf 127007486189767)) (lf 1663147) (lf 3473791))) (node (node (node (lf 1646725) (lf 1144016568994218042) (lf 1646725) (lf 1646725)) (node (lf 1062952877562298508) (lf 126459138850916) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 15101190289) (lf 720657310548230164) (lf 15101190289) (lf 15101190289)) (lf 17114783975)) (node (node (lf 1812111379) (lf 927853678659469340) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 9150621011627589025888) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930329) (lf 90170691190816) (lf 136904298930329) (lf 136904298930329)) (lf 3162391)) (node (node (lf 837756402512576650) (lf 1008923974879150166) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114325151) (lf 15235153968) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 7969885253729721565240) (lf 1908841) (lf 1908841)) (lf 3342681)) (node (node (lf 15369412773) (lf 131953475846196) (lf 15369412773) (lf 15369412773)) (node (lf 7047028805) (lf 7969840193544191967244) (lf 7047028805) (lf 7047028805)) (lf 7584211047) (lf 1294341))))) (node (node (node (node (node (lf 155653) (lf 113260301967438) (lf 155653) (lf 155653)) (node (lf 10847144904496058220550) (lf 8264979113515059462196) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012103) (lf 104463000387596) (lf 15638012103) (lf 15638012103)) (lf 7449927759)) (node (node (lf 1646745) (lf 1117004865827602437) (lf 1646745) (lf 1646745)) (node (lf 26941189316623) (lf 136354877866086) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101173905) (lf 91269397528596) (lf 15101173905) (lf 15101173905)) (lf 66527500640313)) (node (node (lf 14161191059) (lf 1117004865827602460) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 9372026978707803340900) (lf 134702591025317) (lf 134702591025317)) (node (lf 9150593986187843141784) (lf 7969786161343779700768) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3326231)) (node (node (lf 33537051025429) (lf 1080987066475348064) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819341489) (lf 15235317828) (lf 12819341489) (lf 12819341489)) (node (lf 62129454243881) (lf 120958627856440) (lf 62129454243881) (lf 62129454243881)) (lf 3408225))) (node (node (node (lf 1204363) (lf 1144009971924451374) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 9150548929844295155764) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 82472901722126) (lf 13758980235) (lf 13758980235)) (lf 1974385)) (node (node (lf 7453250302387237781643) (lf 1035953267547095140) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 9371873833230728282170) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 108861583835156) (lf 14430134419) (lf 14430134419)) (lf 1121530463204868280)) (node (node (lf 1252013892092182534) (lf 1080989262411497500) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11511308765289616048152) (lf 1044959917515800588) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1843297) (lf 891800693458386976) (lf 1843297) (lf 1843297)) (lf 3260711)) (node (node (lf 105014032031895) (lf 102266258800686) (lf 105014032031895) (lf 105014032031895)) (node (lf 4765294659) (lf 6493893502061884063756) (lf 4765294659) (lf 4765294659)) (node (lf 136904835899561) (lf 12617236540) (lf 136904835899561) (lf 136904835899561)) (lf 3408241))) (node (node (node (lf 122887) (lf 13825531982) (lf 122887) (lf 122887)) (node (lf 3959775243) (lf 136351925076026) (lf 3959775243) (lf 3959775243)) (node (lf 121509793849485) (lf 8560117990604973473806) (lf 121509793849485) (lf 121509793849485)) (lf 679987)) (node (node (lf 96217938911371) (lf 113260301500444) (lf 96217938911371) (lf 96217938911371)) (node (lf 1450129) (lf 8855365009061525962828) (lf 1450129) (lf 1450129)) (node (lf 119311441748119) (lf 101165136543766) (lf 119311441748119) (lf 119311441748119)) (lf 17114710206)) (node (node (lf 2214797333) (lf 1008905283181477940) (lf 2214797333) (lf 2214797333)) (node (lf 11584825526706189451290) (lf 1022425977131155478) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1859747) (lf 6936768496512700645414) (lf 1859747) (lf 1859747)) (lf 3277113)) (node (node (lf 10805829785) (lf 7896125293534955274286) (lf 10805829785) (lf 10805829785)) (node (lf 1026932878448541828) (lf 5903633720499123699724) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 614443) (lf 14496284760) (lf 614443) (lf 614443)) (lf 3375485))) (node (node (node (lf 335889) (lf 17046683653) (lf 335889) (lf 335889)) (node (lf 11879620749) (lf 123159664394326) (lf 11879620749) (lf 11879620749)) (node (lf 16040714439) (lf 5903651739295679725588) (lf 16040714439) (lf 16040714439)) (lf 136355885383860)) (node (node (lf 10805715087) (lf 14362001436) (lf 10805715087) (lf 10805715087)) (node (lf 29140480991253) (lf 9371981930616901648462) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288969) (lf 90170288537626) (lf 6510288969) (lf 6510288969)) (lf 3244301)) (node (node (lf 7969822190145161576596) (lf 1116994972773449786) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107381) (lf 15235022880) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798918) (lf 8560172052492199690288) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490125)) (node (node (lf 55528894275619) (lf 9371972905825460846638) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023109831) (lf 7231862344203410636812) (lf 127008023109831) (lf 127008023109831)) (lf 7584194637) (lf 98965106622492)))) (node (node (node (node (lf 155659) (lf 136350046027781) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 9371783757939645825076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1777865) (lf 118756651761676) (lf 1777865) (lf 1777865)) (lf 7449731119)) (node (node (lf 1812045835) (lf 1144027563976278094) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 139654620758136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080987069697327304) (lf 96766955749396) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 1693419987324829752)) (node (node (lf 12013756563) (lf 1035941170838618140) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 1022395190134030348) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14765670602) (lf 7969822190140798730272) (lf 14765670602) (lf 14765670602)) (lf 3277083)) (node (node (lf 33537319477261) (lf 1117018062517633124) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819243169) (lf 15235334214) (lf 12819243169) (lf 12819243169)) (node (lf 66528037642281) (lf 855787289602146364) (lf 66528037642281) (lf 66528037642281)) (lf 3424613))) (node (node (node (lf 1597587) (lf 1026919677798285319) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 9371972909123995729972) (lf 11879653543) (lf 11879653543)) (node (lf 1663171) (lf 7969714093854136991758) (lf 1663171) (lf 1663171)) (lf 1657386792527921200)) (node (node (lf 9887580933094851559428) (lf 1144039658604183652) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1450033) (lf 9150548933142830039098) (lf 1450033) (lf 1450033)) (node (lf 5973254165) (lf 9932881940) (lf 5973254165) (lf 5973254165)) (lf 25502253116)) (node (node (lf 118208171548823) (lf 1117019159478976540) (lf 118208171548823) (lf 118208171548823)) (node (lf 136901614280873) (lf 15234875406) (lf 136901614280873) (lf 136901614280873)) (node (lf 193520556818464) (lf 120957017243680) (lf 193520556818464) (lf 193520556818464)) (lf 3359023)) (node (node (lf 855771900802187414) (lf 123156980039726) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13624729795) (lf 5682263784414951669772) (lf 13624729795) (lf 13624729795)) (node (lf 9150666052579048063144) (lf 12751454270) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359091))) (node (node (node (lf 1171591) (lf 14362402902) (lf 1171591) (lf 1171591)) (node (lf 1532075) (lf 125358016593996) (lf 1532075) (lf 1532075)) (node (lf 14832738445) (lf 8560145012202737745934) (lf 14832738445) (lf 14832738445)) (lf 2007251)) (node (node (lf 7600770206283894702214) (lf 131951999451164) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 8412724216084984234060) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 846759199626461206) (lf 118211661586583) (lf 118211661586583)) (lf 3227907)) (node (node (lf 5972959257) (lf 12483543098) (lf 5972959257) (lf 5972959257)) (node (lf 103916399583387) (lf 15234940950) (lf 103916399583387) (lf 103916399583387)) (node (lf 13134568226422340206628) (lf 101166210285606) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3440955)) (node (node (lf 15100813457) (lf 9150503890549486485550) (lf 15100813457) (lf 15100813457)) (node (lf 56630687948871) (lf 7969687071156861091852) (lf 56630687948871) (lf 56630687948871)) (lf 1941707) (lf 3473789))) (node (node (node (lf 1187975) (lf 918836587491065914) (lf 1187975) (lf 1187975)) (node (lf 15906250893) (lf 136353804124246) (lf 15906250893) (lf 15906250893)) (node (lf 13893214409) (lf 84672327663636) (lf 13893214409) (lf 13893214409)) (lf 8121147479)) (node (node (lf 11879456909) (lf 16107044892) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 9371972927815693402198) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048137830297584074776) (lf 104463939911706) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3244303)) (node (node (lf 102815008776339) (lf 1080976071359070284) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 1022420480512458788) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 118759067680816) (lf 131407277777063) (lf 131407277777063)) (lf 3424597)) (node (node (lf 11342749859) (lf 102266661453876) (lf 11342749859) (lf 11342749859)) (node (lf 8486466157489772093574) (lf 6936768482219049484300) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16175177957) (lf 117656804573212)))) (node (node (node (node (lf 548899) (lf 810743599364210734) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 9371864822732938641460) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 127552744914956) (lf 5302231115) (lf 5302231115)) (lf 16175194287)) (node (node (lf 10403029131) (lf 1035945571099918422) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 8855355991966666555450) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080987069697294480) (lf 7010609506107596963860) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 136905641238713)) (node (node (lf 3557007381) (lf 1008923970718318620) (lf 3557007381) (lf 3557007381)) (node (lf 9002857884217955877012) (lf 1022405085738827788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14094516378) (lf 990895282852429856) (lf 14094516378) (lf 14094516378)) (lf 3211553)) (node (node (lf 10478020865789331144716) (lf 1144046257351671920) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12416589985) (lf 14496325720) (lf 12416589985) (lf 12416589985)) (node (lf 136905372803303) (lf 7969885255928744820796) (lf 136905372803303) (lf 136905372803303)) (lf 3408231))) (node (node (node (lf 172037) (lf 1144013270459334708) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 9372062981116543303732) (lf 12416524453) (lf 12416524453)) (node (lf 1495254455082893380) (lf 90169483231246) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 16175177905)) (node (node (lf 13758472331) (lf 1144046255673950320) (lf 13758472331) (lf 13758472331)) (node (lf 1450159) (lf 8486529196882861523002) (lf 1450159) (lf 1450159)) (node (lf 186922882859028) (lf 6789122477532624715798) (lf 186922882859028) (lf 186922882859028)) (lf 1720444884563640414)) (node (node (lf 963853893275631750) (lf 1144050653250650140) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1116994424494424216) (lf 1022413882368851988) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101304993) (lf 91270471270436) (lf 15101304993) (lf 15101304993)) (lf 3260721)) (node (node (lf 1318945) (lf 136351119769646) (lf 1318945) (lf 1318945)) (node (lf 5167980613) (lf 6789068428839538032652) (lf 5167980613) (lf 5167980613)) (node (lf 9150666052578913616040) (lf 13154107460) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3252619))) (node (node (node (lf 139271) (lf 15033491552) (lf 139271) (lf 139271)) (node (lf 12550758563) (lf 139651667968076) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 118756785979406) (lf 1695823) (lf 1695823)) (lf 2023603)) (node (node (lf 1187857) (lf 1008901980485435420) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 9372026965513663807564) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068054) (lf 108861718052886) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3383707)) (node (node (lf 12416393367) (lf 15033679968) (lf 12416393367) (lf 12416393367)) (node (lf 855787295844155546) (lf 1022408385615937568) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 134705543946405) (lf 118758396592166) (lf 134705543946405) (lf 134705543946405)) (lf 3195205)) (node (node (lf 2885984291) (lf 9150512897748741242926) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 6493974566855176880140) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1958059) (lf 3383707))) (node (node (node (lf 1187973) (lf 1080966174076698682) (lf 1187973) (lf 1187973)) (node (lf 1062952877965000868) (lf 131956428636256) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 15101190345) (lf 6936696429023057936404) (lf 15101190345) (lf 15101190345)) (lf 17114800375)) (node (node (lf 1450129) (lf 1008908577555300380) (lf 1450129) (lf 1450129)) (node (lf 101716973740197) (lf 8486529217773582450784) (lf 101716973740197) (lf 101716973740197)) (node (lf 136903762043081) (lf 120956614590490) (lf 136903762043081) (lf 136903762043081)) (lf 3227925)) (node (node (lf 12550660251) (lf 1035941174596911182) (lf 12550660251) (lf 12550660251)) (node (lf 17114325179) (lf 1022424879364341808) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 103366441533496) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211609)) (node (node (lf 12148088997) (lf 123157382692916) (lf 12148088997) (lf 12148088997)) (node (lf 5973286983) (lf 6936804511016068513804) (lf 5973286983) (lf 5973286983)) (lf 1941733) (lf 95668115906606)))) (node (node (node (node (lf 1335429) (lf 1035923580733145134) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 9371873829932193398836) (lf 7046766631) (lf 7046766631)) (node (lf 5302214667) (lf 8559955861018387841038) (lf 5302214667) (lf 5302214667)) (lf 17114718415)) (node (node (lf 11476787339) (lf 1144031962022789206) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 8265069188806141919290) (lf 96218744414351) (lf 96218744414351)) (node (lf 680003) (lf 8560136008302017871892) (lf 680003) (lf 680003)) (lf 1121531563521933496)) (node (node (lf 810731505810817156) (lf 1026943867054456860) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1405154423310975000) (lf 1022421578413490188) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 69825498701911) (lf 104464342564896) (lf 69825498701911) (lf 69825498701911)) (lf 3195173)) (node (node (lf 88521357582479) (lf 7896017207143898185774) (lf 88521357582479) (lf 88521357582479)) (node (lf 104466222547104) (lf 127558583386206) (lf 104466222547104) (lf 104466222547104)) (node (lf 136905372803301) (lf 972880879913992252) (lf 136905372803301) (lf 136905372803301)) (lf 3359083))) (node (node (node (lf 1220741) (lf 13691297868) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 123157785346106) (lf 15637881001) (lf 15637881001)) (node (lf 13758980293) (lf 6936768483318561112078) (lf 13758980293) (lf 13758980293)) (lf 974931)) (node (node (lf 9961448974183116652550) (lf 95668115193884) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 9372026955618059157562) (lf 11879702673) (lf 11879702673)) (node (lf 48934106488855) (lf 90170020102166) (lf 48934106488855) (lf 48934106488855)) (lf 14093884494345342271550)) (node (node (lf 1677910037) (lf 1035923582410866734) (lf 1677910037) (lf 1677910037)) (node (lf 34638576115755) (lf 124804502634516) (lf 34638576115755) (lf 34638576115755)) (node (lf 843875) (lf 14765293604) (lf 843875) (lf 843875)) (lf 3522869)) (node (node (lf 1297089471455658008) (lf 8264979110216524578862) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 125907840344261) (lf 990873291277369356) (lf 125907840344261) (lf 125907840344261)) (node (lf 909411) (lf 14765572166) (lf 909411) (lf 909411)) (lf 3449251))) (node (node (node (lf 139269) (lf 15436128358) (lf 139269) (lf 139269)) (node (lf 11879669901) (lf 126457662455886) (lf 11879669901) (lf 11879669901)) (node (lf 12322920480632667160590) (lf 5903633724897170210836) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1108019663920054450)) (node (node (lf 2214731789) (lf 1116991671687872540) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 9150548944137946316878) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 127553416003606) (lf 1777753) (lf 1777753)) (lf 3260681)) (node (node (lf 14563877013) (lf 16644292728) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504349) (lf 1022435873407041568) (lf 33539064504349) (lf 33539064504349)) (node (lf 9003056068993060733092) (lf 101166881374256) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260743)) (node (node (lf 12013854883) (lf 9150548926545760272430) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 990879888347234316) (lf 127008023060679) (lf 127008023060679)) (lf 1071986468854513834) (lf 3506559))) (node (node (node (lf 1253521) (lf 1008918475777507404) (lf 1253521) (lf 1253521)) (node (lf 1062952877964951692) (lf 131956697071716) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 16174932113) (lf 8560009907512451268628) (lf 16174932113) (lf 16174932113)) (lf 17114783959)) (node (node (lf 1812127763) (lf 963882476215304220) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 9150666047623862812768) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117015867454570696) (lf 7969741125347505913888) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3211543)) (node (node (lf 18143888236565) (lf 1026938373388664918) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866527) (lf 1022420481854636088) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454243941) (lf 891813887597920312) (lf 62129454243941) (lf 62129454243941)) (lf 3162463)) (node (node (lf 8412526037914533249156) (lf 139650057355316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047159881) (lf 990895281510252556) (lf 7047159881) (lf 7047159881)) (lf 8523751535) (lf 1294469))))) (node (node (node (node (node (lf 90119) (lf 117658348478550) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 8412553066105004310580) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646789) (lf 107761535320076) (lf 1646789) (lf 1646789)) (lf 7449927727)) (node (node (lf 1646761) (lf 1144026464464650316) (lf 1646761) (lf 1646761)) (node (lf 34637904994319) (lf 139653412798566) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174915729) (lf 6936768486617095995412) (lf 16174915729) (lf 16174915729)) (lf 1693419988264484952)) (node (node (lf 10403111059) (lf 1144026463994478620) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025301) (lf 9372063007504822370404) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117015867454455960) (lf 990888685782564896) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3162395)) (node (node (lf 33537051025421) (lf 1144037461258649696) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819341473) (lf 1022435875957178438) (lf 12819341473) (lf 12819341473)) (node (lf 66528037642341) (lf 14765457464) (lf 66528037642341) (lf 66528037642341)) (lf 3490145))) (node (node (node (lf 1335435) (lf 12080685108) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 9371909858729212428340) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 84671925010446) (lf 13893198019) (lf 13893198019)) (lf 1657386792662171752)) (node (node (lf 1155085) (lf 1080989263820882020) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 8265105217603160948794) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728707) (lf 118757188632596) (lf 1728707) (lf 1728707)) (lf 3113068)) (node (node (lf 10256777027746147745798) (lf 1117018059967332380) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622761) (lf 15234859020) (lf 12416622761) (lf 12416622761)) (node (lf 53332690018337) (lf 8560181050895361425440) (lf 53332690018337) (lf 53332690018337)) (lf 3309863)) (node (node (lf 105014032031887) (lf 112161863598126) (lf 105014032031887) (lf 105014032031887)) (node (lf 13356277955) (lf 7969633027961332547596) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803273) (lf 127555966140476) (lf 136905372803273) (lf 136905372803273)) (lf 3441009))) (node (node (node (lf 188423) (lf 14362001413) (lf 188423) (lf 188423)) (node (lf 10994520702000933650442) (lf 139650460008506) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14832738501) (lf 101164599672846) (lf 14832738501) (lf 14832738501)) (lf 1666396739890462770)) (node (node (lf 113810124955787) (lf 117658348077084) (lf 113810124955787) (lf 113810124955787)) (node (lf 1974449) (lf 9150512914241415659596) (lf 1974449) (lf 1974449)) (node (lf 135804250415303) (lf 7010609507207108591638) (lf 135804250415303) (lf 135804250415303)) (lf 140204243271870)) (node (node (lf 3825410069) (lf 1080962877219536948) (lf 3825410069) (lf 3825410069)) (node (lf 11584834533905444192282) (lf 1022435872735952918) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876069) (lf 8560081975002093977638) (lf 1876069) (lf 1876069)) (lf 3309881)) (node (node (lf 10805829777) (lf 8265060175009817395246) (lf 10805829777) (lf 10805829777)) (node (lf 1026932878649892996) (lf 82472767504396) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13355938164704931299370) (lf 1802334) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3391869))) (node (node (node (lf 598033) (lf 17046741118) (lf 598033) (lf 598033)) (node (lf 15906250917) (lf 125358687682646) (lf 15906250917) (lf 15906250917)) (node (lf 13893165199) (lf 6936669407425293664276) (lf 13893165199) (lf 13893165199)) (lf 2023543)) (node (node (lf 11879456911) (lf 15033171996) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286629) (lf 9372026966613175435342) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120967257) (lf 96767358402586) (lf 8120967257) (lf 8120967257)) (lf 3260685)) (node (node (lf 1269787) (lf 1144016570537721914) (lf 1269787) (lf 1269787)) (node (lf 1548475) (lf 1022408385884373028) (lf 1548475) (lf 1548475)) (node (lf 108203214782563847118798886) (lf 107763951239216) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359055)) (node (node (lf 10773132748219717271556) (lf 8855473078959908634670) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7896134315035445444742) (lf 90169349013516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 893029) (lf 1089564)))) (node (node (node (node (lf 286731) (lf 139648581017726) (lf 286731) (lf 286731)) (node (lf 1035920284480454790) (lf 8265060178308352278580) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1908937) (lf 120955675066380) (lf 1908937) (lf 1908937)) (lf 16175194343)) (node (node (lf 2885787659) (lf 1008923973335646294) (lf 2885787659) (lf 2885787659)) (node (lf 97318524510375) (lf 7600977394952135344186) (lf 97318524510375) (lf 97318524510375)) (node (lf 1008919579920498832) (lf 6936804515414115024916) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 136905775456441)) (node (node (lf 14161240211) (lf 1080977167783411740) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1022398488668962828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14765670554) (lf 990893083829141536) (lf 14765670554) (lf 14765670554)) (lf 3490077)) (node (node (lf 33537050976269) (lf 1144039660281905252) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685090993) (lf 124809335472216) (lf 12685090993) (lf 12685090993)) (node (lf 108807751456828358694338600) (lf 104466221613116) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457381))) (node (node (node (lf 1597603) (lf 1080962875541815348) (lf 1597603) (lf 1597603)) (node (lf 12416524455) (lf 8855473082258443518004) (lf 12416524455) (lf 12416524455)) (node (lf 1663115) (lf 990879888481452046) (lf 1663115) (lf 1663115)) (lf 16175194345)) (node (node (lf 81000833945388945089052676) (lf 1144039658738401380) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695688745) (lf 8412724206189379584058) (lf 62125695688745) (lf 62125695688745)) (node (lf 186922882973764) (lf 127553281785876) (lf 186922882973764) (lf 186922882973764)) (lf 25502253116)) (node (node (lf 118208171532435) (lf 1144040757645852700) (lf 118208171532435) (lf 118208171532435)) (node (lf 136901614280857) (lf 1022401787740766228) (lf 136901614280857) (lf 136901614280857)) (node (lf 193520556769312) (lf 14765260832) (lf 193520556769312) (lf 193520556769312)) (lf 3178801)) (node (node (lf 855771900802187406) (lf 125356003328046) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14161600707) (lf 5903624713299868942348) (lf 14161600707) (lf 14161600707)) (node (lf 8855486620552901755048) (lf 127556100358206) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424627))) (node (node (node (lf 1237127) (lf 15033171973) (lf 1237127) (lf 1237127)) (node (lf 1400971) (lf 126457528238156) (lf 1400971) (lf 1400971)) (node (lf 15906480269) (lf 104463134605326) (lf 15906480269) (lf 15906480269)) (lf 2007219)) (node (node (lf 7600842263877932630150) (lf 136350046027804) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959857203) (lf 8855464088253328293964) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 103364159832086) (lf 135804116066455) (lf 135804116066455)) (lf 3293443)) (node (node (lf 5973155865) (lf 13691502668) (lf 5973155865) (lf 5973155865)) (node (lf 105015911211163) (lf 1022405086678351898) (lf 105015911211163) (lf 105015911211163)) (node (lf 13134568224772871192612) (lf 103365233573926) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3522875)) (node (node (lf 1008894837821472912) (lf 8265069182209072152622) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98530627489893313900199942) (lf 990876589812301836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941675) (lf 3506557))) (node (node (node (lf 1253511) (lf 963872583899070522) (lf 1253511) (lf 1253511)) (node (lf 12684927117) (lf 139652339056726) (lf 12684927117) (lf 12684927117)) (node (lf 15101190349) (lf 6125039689778361270292) (lf 15101190349) (lf 15101190349)) (lf 8523800679)) (node (node (lf 1187981) (lf 16643981340) (lf 1187981) (lf 1187981)) (node (lf 11363464596172608782356) (lf 9371981935014948159574) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 123709622509769) (lf 891797394923503642) (lf 123709622509769) (lf 123709622509769)) (lf 3260687)) (node (node (lf 10671579283) (lf 1117004868378099788) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705583) (lf 15235055652) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108608413863) (lf 14765391920) (lf 128108608413863) (lf 128108608413863)) (lf 3490133)) (node (node (lf 12148056227) (lf 112162266251316) (lf 12148056227) (lf 12148056227)) (node (lf 8486466157489704943750) (lf 7969786150348663422988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175177933) (lf 126452897726492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11678031918) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 8486430114392524308532) (lf 2751782949) (lf 2751782949)) (node (lf 5167996995) (lf 5903624714399380570126) (lf 5167996995) (lf 5167996995)) (lf 17114718439)) (node (node (lf 11476770955) (lf 1080981567239487574) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221927) (lf 9150503897146556252218) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080987069563076752) (lf 7969840197942238478356) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 136905641107641)) (node (node (lf 83417800140907063963435012) (lf 1026938369496236060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424645268) (lf 1022407284762116108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101305037) (lf 846764697184600096) (lf 15101305037) (lf 15101305037)) (lf 3244321)) (node (node (lf 88521357615255) (lf 98967723868206) (lf 88521357615255) (lf 88521357615255)) (node (lf 855787295642878112) (lf 15235481688) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 132506789404873) (lf 891816086621175868) (lf 132506789404873) (lf 132506789404873)) (lf 3424615))) (node (node (node (lf 303109) (lf 12483338298) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 112162668904506) (lf 15637749925) (lf 15637749925)) (node (lf 1495254455082893324) (lf 6936723447322287325198) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 16175145137)) (node (node (lf 13758505101) (lf 1144046255808168048) (lf 13758505101) (lf 13758505101)) (node (lf 11879702673) (lf 8855464078357723643962) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 7969714098252183502870) (lf 1761367) (lf 1761367)) (lf 1720444884563640382)) (node (node (lf 963857191877664902) (lf 11678236718) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1531963) (lf 1022418280415428628) (lf 1531963) (lf 1531963)) (node (lf 15101272225) (lf 96768029491236) (lf 15101272225) (lf 15101272225)) (lf 3309873)) (node (node (lf 53328528777233) (lf 139649654702126) (lf 53328528777233) (lf 53328528777233)) (node (lf 6778626117) (lf 6936642381429482881036) (lf 6778626117) (lf 6778626117)) (node (lf 909421) (lf 127556503011396) (lf 909421) (lf 909421)) (lf 3375481))) (node (node (node (lf 204807) (lf 15301640197) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 117661569302606) (lf 12550758539) (lf 12550758539)) (node (lf 52232104534087) (lf 14765113358) (lf 52232104534087) (lf 52232104534087)) (lf 1859795)) (node (node (lf 1140973581) (lf 12080021532) (lf 1140973581) (lf 1140973581)) (node (lf 12148170915) (lf 9372062994310682837068) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 118757322850326) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178761)) (node (node (lf 14563877015) (lf 15302115428) (lf 14563877015) (lf 14563877015)) (node (lf 846779546229620890) (lf 1022413883174158368) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9003074085041039229124) (lf 14765309990) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227973)) (node (node (lf 11208532131) (lf 9371873826633658515502) (lf 11208532131) (lf 11208532131)) (node (lf 113812943986883) (lf 6789122472035066576908) (lf 113812943986883) (lf 113812943986883)) (lf 1859787) (lf 3408255))) (node (node (node (lf 1253509) (lf 1080966174210916410) (lf 1253509) (lf 1253509)) (node (lf 1062946280492531852) (lf 136354475212896) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 16174932169) (lf 7969714097152671875092) (lf 16174932169) (lf 16174932169)) (lf 16712130791)) (node (node (lf 1204243) (lf 1026922976333217820) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 8855464099248444571744) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762043033) (lf 14765211674) (lf 136903762043033) (lf 136903762043033)) (lf 3277077)) (node (node (lf 12550627475) (lf 1080977170870698062) (lf 12550627475) (lf 12550627475)) (node (lf 12819226783) (lf 1022435874480783408) (lf 12819226783) (lf 12819226783)) (node (lf 9076843046387410583718) (lf 104465953177656) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227993)) (node (node (lf 15369314469) (lf 125356405981236) (lf 15369314469) (lf 15369314469)) (node (lf 7047028807) (lf 7969822179145682452492) (lf 7047028807) (lf 7047028807)) (lf 1941709) (lf 95668115193863)))) (node (node (node (node (lf 1138823) (lf 1080959577141149742) (lf 1138823) (lf 1138823)) (node (lf 3288670245) (lf 8265105214304626065460) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 81373390077966) (lf 13893214411) (lf 13893214411)) (lf 17114718383)) (node (node (lf 13624270987) (lf 1144031962157006934) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904783) (lf 8412643141396086767674) (lf 105015105904783) (lf 105015105904783)) (node (lf 679955) (lf 103364025614356) (lf 679955) (lf 679955)) (lf 1121531563521802424)) (node (node (lf 98966046916740) (lf 1080987063388209180) (lf 98966046916740) (lf 98966046916740)) (node (lf 1405189058262892568) (lf 1022425976460066828) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 69825498701903) (lf 7305793446681575456800) (lf 69825498701903) (lf 69825498701903)) (lf 3162407)) (node (node (lf 105014166282391) (lf 8855247898978539700270) (lf 105014166282391) (lf 105014166282391)) (node (lf 104465954111648) (lf 1859678) (lf 104465954111648) (lf 104465954111648)) (node (lf 132506789388489) (lf 118759872987196) (lf 132506789388489) (lf 132506789388489)) (lf 3457387))) (node (node (node (lf 1351813) (lf 13691314252) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 125356808634426) (lf 1400875) (lf 1400875)) (node (lf 14832738507) (lf 7969786151448175050766) (lf 14832738507) (lf 14832738507)) (lf 974899)) (node (node (lf 9961593089371192508422) (lf 98966650126364) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686383) (lf 9372062984415078187066) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 6789149499130388987926) (lf 52232641372183) (lf 52232641372183)) (lf 17114775790)) (node (node (lf 2214797335) (lf 1116988375703683118) (lf 2214797335) (lf 2214797335)) (node (lf 11584834534455804051498) (lf 9932922900) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1876195) (lf 11006623780) (lf 1876195) (lf 1876195)) (lf 3178809)) (node (node (lf 1297089471455658000) (lf 8855274920576303972398) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 918844288368394372) (lf 666609716973174796) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909387) (lf 13288325190) (lf 909387) (lf 909387)) (lf 3473785))) (node (node (node (lf 204805) (lf 16107217008) (lf 204805) (lf 204805)) (node (lf 12684976293) (lf 131955220676686) (lf 12684976293) (lf 12684976293)) (node (lf 12322920488879339945998) (lf 6789077440436839301140) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16712114405)) (node (node (lf 3288473613) (lf 12482723868) (lf 3288473613) (lf 3288473613)) (node (lf 837768498751226002) (lf 8412724217184495861838) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510288983) (lf 6936696432321592819738) (lf 6510288983) (lf 6510288983)) (lf 3293449)) (node (node (lf 12416458905) (lf 17046945918) (lf 12416458905) (lf 12416458905)) (node (lf 4094124085) (lf 124809335013408) (lf 4094124085) (lf 4094124085)) (node (lf 9003074083391570215076) (lf 103365904662576) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293511)) (node (node (lf 12013887651) (lf 8412724199592309817390) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 720652912501719052) (lf 118211393151171) (lf 118211393151171)) (lf 1941613) (lf 8925708295))) (node (node (node (lf 1384593) (lf 1026932874152804428) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 136354743648356) (lf 1433647) (lf 1433647)) (node (lf 15101173961) (lf 87970862596116) (lf 15101173961) (lf 15101173961)) (lf 16577781975)) (node (node (lf 10134659219) (lf 1008918473160097820) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 9372063005305799114848) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008925627905540248) (lf 990883188224344096) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227927)) (node (node (lf 18143888236557) (lf 1080981568917209174) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551768223) (lf 15235219512) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500755045) (lf 108863999754296) (lf 66527500755045) (lf 66527500755045)) (lf 3277151)) (node (node (lf 1368103) (lf 7527109350565335220276) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 846753702068322316) (lf 13490512069) (lf 13490512069)) (lf 7584211023) (lf 1294343))))) (node (node (node (node (node (lf 155655) (lf 126454441230343) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 8855274923874838855732) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 891789698342109196) (lf 14564270277) (lf 14564270277)) (lf 8523735119)) (node (node (lf 7379454317793767374980) (lf 963883579015348302) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637770743823) (lf 136355548954736) (lf 34637770743823) (lf 34637770743823)) (node (lf 16175079625) (lf 7969786154746709934100) (lf 16175079625) (lf 16175079625)) (lf 1693419988264484920)) (node (node (lf 12013723795) (lf 1008919572671741980) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 9372026979807314968678) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832787611) (lf 96767761055776) (lf 14832787611) (lf 14832787611)) (lf 3195163)) (node (node (lf 18143888187405) (lf 1035953269224816740) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819308721) (lf 124809335324742) (lf 12819308721) (lf 12819308721)) (node (lf 62129454227497) (lf 12348801080) (lf 62129454227497) (lf 62129454227497)) (lf 3514795))) (node (node (node (lf 1597579) (lf 837768495663366196) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 8486529193584326639668) (lf 7046897705) (lf 7046897705)) (node (lf 1695947) (lf 6493974567954688507918) (lf 1695947) (lf 1695947)) (lf 13577312605488510992432)) (node (node (lf 42333143932939) (lf 1117018060839911524) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781505959783715618958) (lf 8412679170193105797178) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728659) (lf 120956211937300) (lf 1728659) (lf 1728659)) (lf 25502253116)) (node (node (lf 1252047977019793414) (lf 1144039658134208540) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12416622745) (lf 1022405085873045518) (lf 12416622745) (lf 12416622745)) (node (lf 193520556818520) (lf 108862389141536) (lf 193520556818520) (lf 193520556818520)) (lf 3326247)) (node (node (lf 105014031999119) (lf 113261375242286) (lf 105014031999119) (lf 105014031999119)) (node (lf 13624713411) (lf 990869992742436876) (lf 13624713411) (lf 13624713411)) (node (lf 136905372803241) (lf 891817186132803646) (lf 136905372803241) (lf 136905372803241)) (lf 3457393))) (node (node (node (lf 319495) (lf 14362386518) (lf 319495) (lf 319495)) (node (lf 1433771) (lf 113263388508236) (lf 1433771) (lf 1433771)) (node (lf 13758931085) (lf 8560136005003482988558) (lf 13758931085) (lf 13758931085)) (lf 2023669)) (node (node (lf 113811198828687) (lf 123155906297884) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686377) (lf 8486466156383682871372) (lf 16174686377) (lf 16174686377)) (node (lf 119311441649815) (lf 7305757412386998288406) (lf 119311441649815) (lf 119311441649815)) (lf 3162371)) (node (node (lf 5972893717) (lf 1116991674238566452) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 124809334931478) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731139018789) (lf 96768163708966) (lf 57731139018789) (lf 57731139018789)) (lf 3359035)) (node (node (lf 15100813471) (lf 8412634127599762243630) (lf 15100813471) (lf 15100813471)) (node (lf 1630279) (lf 5903651734897633214476) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 15570108510) (lf 1958125) (lf 1958125)) (lf 3416479))) (node (node (node (lf 598057) (lf 17046683655) (lf 598057) (lf 598057)) (node (lf 12685025421) (lf 126458199326806) (lf 12685025421) (lf 12685025421)) (node (lf 16040714383) (lf 7969687075554907602964) (lf 16040714383) (lf 16040714383)) (lf 8523817079)) (node (node (lf 1187983) (lf 15301640220) (lf 1187983) (lf 1187983)) (node (lf 33538930286613) (lf 9372062995410194464846) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120901705) (lf 101165404979226) (lf 8120901705) (lf 8120901705)) (lf 3162383)) (node (node (lf 10404224881745549475850) (lf 963882481047224396) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685107381) (lf 1022413883442593828) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563297027211302) (lf 8560181059691454447664) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457359)) (node (node (lf 10773348921001831055364) (lf 9371981913024715604014) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 990883186882166796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315693645) (lf 1105948)))) (node (node (node (node (lf 548875) (lf 139648580960263) (lf 548875) (lf 548875)) (node (lf 1035923583082487942) (lf 8855355988668131672116) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638143177) (lf 14765096972) (lf 15638143177) (lf 15638143177)) (lf 17114734831)) (node (node (lf 1812062219) (lf 1026938369496236039) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510351) (lf 8265060181606887161914) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080977173958426768) (lf 7969822183543728963604) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 136905775325369)) (node (node (lf 1220629) (lf 1117005965339246620) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 1022399588180606988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14765605018) (lf 101165807632416) (lf 14765605018) (lf 14765605018)) (lf 3522845)) (node (node (lf 10478020867438799962132) (lf 1117019162029260902) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12685090977) (lf 124809066037336) (lf 12685090977) (lf 12685090977)) (node (lf 132506789404901) (lf 990899682778054716) (lf 132506789404901) (lf 132506789404901)) (lf 3506533))) (node (node (node (lf 7158066364012550996100) (lf 1116991671687872519) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 9371981916323250487348) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 87970459942926) (lf 1679437) (lf 1679437)) (lf 16175194289)) (node (node (lf 9887797105876965343236) (lf 1080990363332509798) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369121227842846736) (lf 8855446063959214129210) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 186922882973716) (lf 5903651740395191353366) (lf 186922882973716) (lf 186922882973716)) (lf 2089087)) (node (node (lf 711652314142883974) (lf 1117024657037197340) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16711622825) (lf 1022405086275698708) (lf 16711622825) (lf 16711622825)) (node (lf 15101305049) (lf 10738188320) (lf 15101305049) (lf 15101305049)) (lf 3211569)) (node (node (lf 855771900802154638) (lf 126455514972206) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8338874188302428700867) (lf 6124985642184786214924) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9150634525732254580904) (lf 108864805060676) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3506547))) (node (node (node (lf 1368199) (lf 15033475168) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 131955086458956) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 107761669537806) (lf 121509793800333) (lf 121509793800333)) (lf 2023651)) (node (node (lf 7600842271574581174406) (lf 139648580960284) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3959840803) (lf 9371981929517390020684) (lf 3959840803) (lf 3959840803)) (node (lf 1108004270019068102) (lf 104463671476246) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3416479)) (node (node (lf 10268893333) (lf 13825720398) (lf 10268893333) (lf 10268893333)) (node (lf 855787295844221098) (lf 1022420479841370138) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 134705812644037) (lf 104464745218086) (lf 134705812644037) (lf 134705812644037)) (lf 3350935)) (node (node (lf 1335331) (lf 8412643134799017001006) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 84671790792716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1958115) (lf 3539325))) (node (node (node (lf 1384583) (lf 1008908580172857402) (lf 1384583) (lf 1384583)) (node (lf 15906349221) (lf 125359358771296) (lf 15906349221) (lf 15906349221)) (node (lf 16174932173) (lf 6493974571253223391252) (lf 16174932173) (lf 16174932173)) (lf 8523800663)) (node (node (lf 11879587985) (lf 17046683676) (lf 11879587985) (lf 11879587985)) (node (lf 11363464594523139899412) (lf 9372026971011221946454) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 136904298930391) (lf 108861986488346) (lf 136904298930391) (lf 136904298930391)) (lf 3326223)) (node (node (lf 102815008776331) (lf 963883580558852174) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325103) (lf 15235072038) (lf 12819325103) (lf 12819325103)) (node (lf 135805189808295) (lf 11811930160) (lf 135805189808295) (lf 135805189808295)) (lf 3424599)) (node (node (lf 15369281699) (lf 113261777895476) (lf 15369281699) (lf 15369281699)) (node (lf 1646665) (lf 990888684440387596) (lf 1646665) (lf 1646665)) (lf 1974509) (lf 131950321729564)))) (node (node (node (node (lf 1138821) (lf 11678048302) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 8855364995867386429492) (lf 3288670247) (lf 3288670247)) (node (lf 5167996939) (lf 7969660050658608447502) (lf 5167996939) (lf 5167996939)) (lf 16040911055)) (node (node (lf 13624254603) (lf 1117010363385823237) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 9371864826031473524794) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 990895282047123476) (lf 1728595) (lf 1728595)) (lf 136904835801273)) (node (node (lf 810731505810817156) (lf 1117010363385823260) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 1022408384273760268) (lf 1515577) (lf 1515577)) (node (lf 15034196172) (lf 8560136014899087638560) (lf 15034196172) (lf 15034196172)) (lf 3277089)) (node (node (lf 88521357615247) (lf 6862999539014284247086) (lf 88521357615247) (lf 88521357615247)) (node (lf 104466222612656) (lf 1802339) (lf 104466222612656) (lf 104466222612656)) (node (lf 132506789404841) (lf 108864268189756) (lf 132506789404841) (lf 132506789404841)) (lf 3457383))) (node (node (node (lf 565253) (lf 12483354682) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 113262180548666) (lf 12416589993) (lf 12416589993)) (node (lf 12249124496039062568972) (lf 8560036925811680657422) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1085498367919587504)) (node (node (lf 918813498284261508) (lf 1144050653250650117) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686383) (lf 9150611983537613340730) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721031) (lf 990879889018322966) (lf 52232775721031) (lf 52232775721031)) (lf 1720444884563509310)) (node (node (lf 963857191810515078) (lf 927837191353778222) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638710399027) (lf 1022420479438716948) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709823844512) (lf 103365099356196) (lf 123709823844512) (lf 123709823844512)) (lf 3424565)) (node (node (lf 1297054836503805968) (lf 7600896323561772761134) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 97926681079912863791333380) (lf 7231790286609372577804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893027) (lf 118760544075846) (lf 893027) (lf 893027)) (lf 3408249))) (node (node (node (lf 335879) (lf 15301910628) (lf 335879) (lf 335879)) (node (lf 11879669925) (lf 123159127523406) (lf 11879669925) (lf 11879669925)) (node (lf 52232104501263) (lf 9530228750) (lf 52232104501263) (lf 52232104501263)) (lf 1859763)) (node (node (lf 2214731791) (lf 1008905279020367900) (lf 2214731791) (lf 2214731791)) (node (lf 12148170899) (lf 8486466157483194499150) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270018969750) (lf 14765178902) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3211529)) (node (node (lf 10805780629) (lf 15436333158) (lf 10805780629) (lf 10805780629)) (node (lf 855786745484361882) (lf 1022420480244023328) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9003074085041039229092) (lf 127554489745446) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162439)) (node (node (lf 12013838499) (lf 8265105211006091182126) (lf 12013838499) (lf 12013838499)) (node (lf 118211393167559) (lf 6936696424625011425292) (lf 118211393167559) (lf 118211393167559)) (lf 1859755) (lf 3441023))) (node (node (node (lf 1384581) (lf 1144016568860000314) (lf 1384581) (lf 1384581)) (node (lf 1062952877965000844) (lf 139653010145376) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 16175079631) (lf 990879888884105236) (lf 16175079631) (lf 16175079631)) (lf 16712130775)) (node (node (lf 1543675923) (lf 1080966172666970140) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995749) (lf 8855473106447699329120) (lf 103915996995749) (lf 103915996995749)) (node (lf 136904298930377) (lf 10335535130) (lf 136904298930377) (lf 136904298930377)) (lf 3293461)) (node (node (lf 12550627467) (lf 1117005967889727566) (lf 12550627467) (lf 12550627467)) (node (lf 17114325167) (lf 124809335144496) (lf 17114325167) (lf 17114325167)) (node (lf 9076870067985174806694) (lf 107764488110136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277145)) (node (node (lf 125906229469349) (lf 126455917625396) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286981) (lf 101164465455116) (lf 5973286981) (lf 5973286981)) (lf 1957999) (lf 95668115922990)))) (node (node (node (node (lf 1204359) (lf 1116988374025961518) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 8486466143189543338036) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 5903633721598635327502) (lf 13758980291) (lf 13758980291)) (lf 16040714415)) (node (node (lf 11476885643) (lf 1026943869269082208) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 8855364999165921312826) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761491) (lf 104463537258516) (lf 1761491) (lf 1761491)) (lf 9187586568371679461560)) (node (node (lf 98966248267908) (lf 1144037459110920220) (lf 98966248267908) (lf 98966248267908)) (node (lf 11511308765289616048152) (lf 124809334849548) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364418639) (lf 8560172043696106668064) (lf 69825364418639) (lf 69825364418639)) (lf 3211559)) (node (node (lf 105014166282383) (lf 9150395804158429397038) (lf 105014166282383) (lf 105014166282383)) (node (lf 103366442483872) (lf 15571116136) (lf 103366442483872) (lf 103366442483872)) (node (lf 132506789388457) (lf 120958896291900) (lf 132506789388457) (lf 132506789388457)) (lf 3285391))) (node (node (node (lf 1613957) (lf 13825064965) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 126456320278586) (lf 3959808043) (lf 3959808043)) (node (lf 13758980237) (lf 8560081961807954444302) (lf 13758980237) (lf 13758980237)) (lf 811091)) (node (node (lf 96217938927759) (lf 1294364) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450153) (lf 8412643151291691417676) (lf 1450153) (lf 1450153)) (node (lf 103367511432038939215151174) (lf 96767089967126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204243271870)) (node (node (lf 3825410071) (lf 12080889908) (lf 3825410071) (lf 3825410071)) (node (lf 11584834534455804051482) (lf 15234924564) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1892579) (lf 127554355527716) (lf 1892579) (lf 1892579)) (lf 3211577)) (node (node (lf 1297089471455625232) (lf 9150422825756193669166) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8412634141899923931268) (lf 8559955859918876213260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909355) (lf 127556637229126) (lf 909355) (lf 909355)) (lf 3187075))) (node (node (node (lf 598021) (lf 16644087928) (lf 598021) (lf 598021)) (node (lf 11476967565) (lf 136353267253326) (lf 11476967565) (lf 11476967565)) (node (lf 13893198023) (lf 7969669061156398088212) (lf 13893198023) (lf 13893198023)) (lf 16712114357)) (node (node (lf 3288604689) (lf 13690830876) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 9150593980134220103758) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 7969714100451206758426) (lf 8120901719) (lf 8120901719)) (lf 3326217)) (node (node (lf 14563942553) (lf 927843788423544890) (lf 14563942553) (lf 14563942553)) (node (lf 4094124061) (lf 124805307940896) (lf 4094124061) (lf 4094124061)) (node (lf 1892455) (lf 104465416306736) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 8338730055520019054755) (lf 9371954891426951331886) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 8560009903114404757516) (lf 127007486173379) (lf 127007486173379)) (lf 7584194661) (lf 136348368306183))) (node (node (node (lf 1646737) (lf 1026932874287022156) (lf 1646737) (lf 1646737)) (node (lf 26941189349415) (lf 139653278580836) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174915785) (lf 90169885884436) (lf 16174915785) (lf 16174915785)) (lf 1144050661371723990)) (node (node (lf 10403094675) (lf 1026932871938015260) (lf 10403094675) (lf 10403094675)) (node (lf 134702859493557) (lf 8855473108646722584676) (lf 134702859493557) (lf 134702859493557)) (node (lf 1117015867454570648) (lf 91270202834976) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3277079)) (node (node (lf 33537319477275) (lf 1117010365936238678) (lf 33537319477275) (lf 33537319477275)) (node (lf 1144019321196232862) (lf 15235252284) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66528037642343) (lf 972878680890736696) (lf 66528037642343) (lf 66528037642343)) (lf 3318163)) (node (node (lf 10846892702916925472774) (lf 7600896326860307644468) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1646791) (lf 8560136003903971360780) (lf 1646791) (lf 1646791)) (lf 7584210991) (lf 1294471))))))
set_option maxRecDepth 524288 in
private def p30007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13dc776483182f6061c5e64829994e061c606482780de00840fd48139e1e00ec01e8f0d1e4e00fc77d8f311e523c2466e88131052209c41885e51e2708fc7894cdd9e523cc466e4f1386da3cb266ec03f1df6215c66e88148f8f14b43e2c7c70f8933767848f2719ba20d41b6886499bb17947848f27007200f47898609058a09d411e8cdd1e4e20d279ac1c707393ca67988f289e6719cc7524f31807200f41ac8f2f858a09ea796c60919b93ca67938f289e57192c261869c9e5320941b5803f1df620d442b88151bba17943694f13807e3bec78988aa9e4f00f401c8f229e4b17943534f1d8a7e3c72791c2c5049609d2784c6731e113c8669b8c9d05d235ca78fc1811699377611f8ddc9e3b164c33a8f009e3709642ed4f1998fa3c5e5f0818119c13c562c98e578c1a18da66ec6a70fa3395c3e847678f521d9a5ebcbc917ae060466e4bc982f6061c5e44f138bca21dc410823f059a1d1e19e86d38da61d1a788c2dd0cb53c3e01c803d056e091c13a4f0d86523c2e1b4830a9e13183c35f4f07807200f431b85d304e93c1616286369e07183c1bc86be9e0318342b94eff8cee13bc34c4efd8c260af431b4efb8a7a19742cd85548f1b1ea43c640bd808602f277cc6010ac51b663d986d900d13bde2f2853906220c3c0f083590a963bd63538ef38f161eec3e44ef182a6021a76dc1bf1db613aa777c7710df31efc37c4eed89f2021a769c15d1da53b6676c86fc8de31f043784eeb8e2a0702774c0f702493b9e0aa812e9c9306dc370ce490dc13b961f484689dc713e4770c489010d1eb63dd87ad0c891dd63d987749dbf1c44373c7bf0dcd3b760dc8edb8eea3b663d987149daf1f043704ed582be3b4e07780869da3102c34c4ecf81e2021a766c36b0739228637087c10df51da63b484ae913f227c45080869d9701a40f3871b0dad3b261c68636915b22ac45680869d8f039c0434ec582c2021a164c2c9058e021a761c2b70c260a92760c49f075a0f9275fc6510a153af633c86150d7d1dbe3dd876e9d77058411b8eb981e6021a3a6c7510e993ade15982a08f2f1ea43cb47d18fa21d1c35a8eb58c7a0cf2759ce070f853ac628986510d893abe73b85da8f8f1f1c3c147658fa61d9272fc53b1cbd3ab633686010d653a061e585629b9b10240434dcb9b960d546e682d91d011c1638887bf0e093aae38b86db8db601a26e5c5d904a609546e54ea98e2a1d063d987408e8b1dfc3a24ea78ada16ba3cec5fb0d6517163ce85c49d4b183c35e4ea38bde109c7494ea18cf61af273dc65905b20b6c73d85128d9f1b3c3e246d38da61f0c3534e9f869e3a7632986c49c0305dc2168e011d3709540bb83549d3301fc04181cc9c9f181c35c4e418c1e1b0a3c2c6111c811b46368878489ff01a47278322826f041409b44fb89f6020c27f472b9cae1caa74bc67b06e61b0274ac1731bad135e155862889a3135c32884d09d2718442ed4e91885210940174e8f8d4a3984746c66d0c021ad22b3c53b0acd3a2e11782290aad3a2629f854304151e6e369879b0b893a1e3558e858b8a1f0c3e9879a9d070af41cd4e8185b639fe2168e7a9cfb02840ba8e7b885600ba73cc423083e00ba3cac7950fad39de2a08543005d39d61b883569ce719bc28f86b29ce31f2c3b0c7a90ec139be1b8817306a539b63138e6b8f8a1f1c3d14e699b9e1e82733c5f51c8139962fd86b49cc7346c64f81871805398672b87d08f2b1eec3ca4e5f8796159a72ec499097d396e24f850a9cb3127c26c4e578fa61f0a72ac2090c320832729c04f041218647124e51864201a4727c7430db71e7c36d4e4d874a0f9a2b5c04f0ad60a541054315807a08a40ea81fa86170c2c32683148523013c11582910411392e3788e498f821c4a723c49f0a19391606d81b68203040c080865a9c870b4c1a74e318076197c08f4d258ca619642674d1f8ada100c7184d1d9a3a34941f88d1e9a3b0fd41fc8d1c9c83092c2ed4e3f8c2e10742ed4e31809e38c271ec04f045a021a08bc0ff022d38ee111831a9c7303fc0ac81169c6f091c2fa8e358842176a719c07f00fa01ac718c20d005a0fa2717c0510806021a716c0ff0602045a715c0b70bea09ca714c34702f1389e1c483931abd1c6e3e0871a9c4b08a402781d50419388e027822b041d00060078005000201a41e686d50eaf1efc3ab4e218ce6387a23ec47d010d387e30e83770d7d38761978331010d386e20680869c3319bc24c8e179c2e1aac3e186d30e8e1eac19e85c10c89385e2db85b90c8a0cf43d687bb0e9538560b983711bf5384e07e811c9c2301ec27e4e0f8c3e11a2706c16d02e200ba705c49f1bb2144c704c42b07cd381e3e9874689231f443698e068917122c03f84909c0f1f0c7014e05882610d2701c35f0d51380632c85129bff0d5c6fec5d904a609546e4cdc90a2537ee125836506a537e616983129bef13742934df58a7a15526f9c6fd0f661baa6f8c329061d37be20386989bdb373c3c04deb8b720cf26f4c3b9005d379e24f8de5884e142a6f1c4270a25378635c85b50d4d377e3ea87498f8e1d226eec2cd0679376e1a085b90d4d37662138dd7893e144a6eac5e90d4d374e1bc86c29ba30e941fe865d0781373e3e987d09b9b144432c83549b9714446e4c4a5094e00ba2d5c3ab07d916a62d480850b55) (ReplayFast.packedGroup 6 0xd4a128c2511f713fc61b086a89fdf16dc3524fed8dba1f0a755ceab036d3fae04280810a0937c632f8df09fd3176413b4fe782aa04d27f2c36106be281a7f1c22d041d3f8603e808103993f7e323864d0d7e3f762e9834e9d5f05dc0ba834d1d5d3f6e2dd86b29fb301ec24a4fd785a60c3a137c26f0bb53f560a8812e9f430d847d04fd383f23f462f9855c9f9f0b341a14fcd893212b27e5cded0a513f26125834e9f8f0b4c32d42e18ed61dec3d684af05c21a227e2c7d50d9e1a927e1c5e50d493f061258fb89f7f07b41394fbd82ba021a7a5c4211e953a2e33a8e8a9f771e042944fb986c6390a7dbc5910d313ed61d483bc9f6719e430a86bc9eef0dbc7bb4fb186521a6a3c0c7830f021b3c6e78faf8d4a16d43594fad8af20f1c2b84e8b8b223a2a7d0c113031d3a2e2b885750b8e18647458fa104113eae2bc84db0d093ea673086a69f4f18642b84fa582260d8425886ab1f471db43e64fa183aa155a7cfc3a507c93e767ae8f4d9e9a1f327cdc6a71d660cfa7ccc4f70b321a627cbc22f04113e561b086aa9f271eec7c8c6851f1f1e1c3da4f8d9a52349c25d8cb88aab16842aa43bb8be20eec6fa4f8b862e0c327c4c09901913e1e36787b69f0b104c7434f83820a3e060a9812e9eff08ec2d64f7d854a0a9c127820c9ef71cd436b4f7982b2046a7bbc251069d3dd616e802502f13dce6988d290d06343a7b8c57d1df3179c77c4f6f83f20c327b6ce811b8d3dae0928f698df21b32791c677010213d43508f230d393d9e08281789ecb19cc35e42bb8ce21f647b287d685730aec15c80869ecb1e5c3b787a9097e15e426d86a09ec70ddc7b0c61d0d853d7e2a484ad0eda1e3a7aec5e90d493d6e33d8e1e9eaf08fc7ab4f5989be370a7abc35f0d563d5675983409ea7039c0674f518c363a827a7c0f103993d3636885269e9714542854e87847e0d7c7434f4983660e727a3c2390b593d1616182bf010d3cf6015812e9e7304140974f2f89ca1a12795c6d70e6a0ac2793c5e91d1d128e26884cf094604ba791c65d0b593be61da85489dd313843424ee5847e0d12771c2390b613b4e3398e2c9d03361c3418dc29ca30e941f44e2d8c361af2715c1491ca138a636386cc9c17137c3424caf809632ba15ac2b51e71337629e8f26979301b466e47d3803a3b923e0c4871dc51efe01c8e2a8aab14f42aa47bb8ce23a023dcc0511c151ece29d8f3c8f63194479547af83122f223d5c0451dd11ea629d8ef88f4f17bc797479f8bde3c8a3ccc2371da51e460ac8e2c8f17024c71445498a72152208ac0330229158e29d856283cf00d40f341e5806a07921dbc037076d02be01880ae815700c405540ad806202b2058c031016104960228124824f01140934123808a048a05dc0430175080602382008407011c10141ff808e07fa0f4c03503d10f3e02483ce87a301241e843cd80920f321e9c04907a5159629d85648dbb1f4c36e47878fa61e42391c79f0e451b963cf86e48e671e7c39946ed8f3e1bb23adc79f0eb51b2e3d986ca8eb31ecc3cc47558f661d52390c7b30e411bf63d986fc8de71ecc37947518f661d6239dc7510e751c3e3a8870e8edb1e1c3b647638f0e1d8a386c7870e1917163d485c48eff1ea43d3477b8f761ee239bc7bb0e6d1dae3dd876a8ef31eec3c5474f8e9e1de23afc74f0ebd1cd63bf87348e4b1dfc39246c98f821b223a9c7c10ea51c1e3e08706848b1efc12246c78f7e1b1a394c7bf0ef51c763df871c8c8b1ec432246df8f5e191236ec7ab0c890916394824480d31b7c03446d78dba01a236ac6d700d11b3636a8068802b1b3400a46cb8d960052364c6c90029152e29c854a8a9b14e42a6445f80a2117a79bc04b1e6d329e2a08ca69dcf01347734f018a7e3c02760c0511d813b0e1238ec28ad708ac2b54e538452394a72ac04f1ca93a2e29e8e8a9c9b01447264137809a04da739c6071ce538e601d8e389a3f08bc68f41178076045a104c04f0411082e027820a841b013c1064211809e08421f4c05107d10fb602883ec87cf01441f343e580a20f921f5c05107d516ae02885aa841f013c10740b7807202da0efc54303bd0ebe2a083ae823b00ec08e411980760462066c04b0199034602580d08aef14fc2bb4e138076384a098c04d026104ce0268132826b013409a40cf8096033a064c04b0191032e02580ca823700ec08d412f809a04ba08fc03b023d155e29e85568ab714f42ad45758a7e15d22b9c53f0ae515c629f857083f700f40fd43bf807e0efa1dec03f07790f0e01f83c2878300fc1e043c5807e0f122acc53d0ab1157629e855c9e77012c79d4827807a209a77dc5eb1df53c3e2f78f0e9d13013c7444dd1807e37427a1c4270bb51b1e3638014995f032404d809d0bb50eb61f48541075a196a5e1cbc318b606046574f418bae0954129865b1e7f1284251802e9e7b18042b24f3b81ce118479b4f39848e039c07682a31c13389413a445f88be382279bc09d01953cc6025804f05453cb632e859b0d311a8e3518f2980a21342793c5430bae07ec13a4f0d882611726f7cc4d0506353a2aac65d1bde1552784cce502fa2fc2776c67709a6192c34e4cdd825613d466e4ee5804e10a477246a38cee134435184d299bb19dc26884d307fe1a8e1d683e68d431a8432386a2994f100420383ae979b)) (q (ReplayFast.packedGroup 6 0x197460e8c4f188a0c5461982e90a8e20aa003c047187201246288b2b000e05542638401026600ac862856f07d1001e0238c39000e08b411786a1188a314c62c868310c1001e595804918a2011c61c8007185e054402a8c4500a604cc01490c50ade0832029c047187205440248c511656133402990c503b604bc106819522760f6c61290bb038a0e3c17a8e3d189230740c187dc80ab001c6178151008e30e40248c511656015402b84cd218a07140974057826638cc2b790c480ab001c6178151008e30e40248c5116560154106802903b6014c099405598a6011c61c804918a20134595856d0ade44ec62c90c50d0604cc3ef83db010d014e26584cd0cb5001e0d98047187201246288b2b00ae132c266865b218a076c003820d04220204115822d025e0dd41ce40078092314459584cd0996196c25a8c532272011c61c800700a601542b6913b18b201643418c4521760b7c17882f5189230740df81890e261bc408a405980a6015402c8eda8eb31dd42c6405798a6011c61c804918a2223c2af856d0ade44ec02b8c588b1b1c540df40579656431489c804718720124628805300aa016402b9141188a1a0c0998083029e30740df84ab0e2a313c3ac83a50b1a15141e0514182a642ec09982d70212196a447cc53008e30e40248c511ca2313c8a08e251a3e30cc2ad8c590a8e223c26f88a8a283347c8a081530d4145060998d1f00521a8489fc22d041944f607e814f026544ee2b6856f0d3144e62928c569a870a246a15137845608e42ba513583f60c5411a8572a2670b64129834e9f2f15dc7cb8570a263157411a8df4a25f17c41dc855ca25b17d413c425582ee0952895c15b022d44a607880f3073537b627286671bda14a2893c0e31f114496026804b036137fe0b98e7b1bfd448e6fe8354a243108428a850e9bff05cc6ff4e7b8cb239ea88fce1d010e169c35050d5a1aa1ed288ec4210a15446e01481faa2330b1478a4f8b8bca15f47c5470b8dda1c2a87dc60f21f5445e7d486b28f7714ec3dd51158d4a444e7c38684a22319ec3604f938bfa14ec2bf8f92a21f1e1c3e1510d8f96442e3bf86249cf7144c2168e7aa213127c267510783da37e2882c3e30cfa133a775c6d91dd5440e2f98276a203104c22c4e959d2a05cc2ec8356a1ff161434250fd82e60d4271fc53f1c7d43ee1b986bea1f310846eb4f8f8d0a3e3c2b150f78d6a16fc19e47a58d0e1dec3d250f58cfa15c2879c60f1d41416682c86b4a1e310241e250ef8b221a7a876c5790556189a875c27304f20b0c05b50e988560efa873c2350b593e2e3ec87d70f1a1dec2a5868703c23e2a872c653061937e61698df8a1c705d46fccdf9061a056408c50e183f217cc13950df8b0a152286ec27b04ee07b4126802ea1b70d7c35650d98ca21a7a86bc5e10d4943566e786b2a1a70d743534ded9bda1aca868c49f0cb53fd62f98ff4a19f169c4098086a19b122c24a80e708d1432e249859307d541860788535039904a6014802302524182864c1012179431e09990c58212041c32d50758122038405b90750192430e20e861f203543061e686ef8ebe1bba85fc17904a20322801c5ad200616ca37bc11506361d1437b50bd82ae046285dc1530e4f08b419942018ac208041e9875f0e4d42e637c8122a16f061c05850b58c6218b42ed50b38602046a858c75f0e0542be6b48457188142b60798494a157112c24a50a981da124a853c123002207fa1bec61d06fa1b0a80dc5f52035429625e8cd4a147057c2814ecb806a16042bd8ecaa143021403e8492a13f15ec1db509d8d2e16c2773c1051dcd426e82981190a0a197c0804e6d8bc239b284cc43f089a176a84bc21f006a011409f86daa12b08ec20786970b65424e0a380f7212312ec092508f88ca0332846c5510781422e085865aa113075c0fd50878a5e13f2842c2290411420e2638132a10312d427e507f81fe046283ec093016d41ee1d28e510b220f0283cc089017a02b483bced70dd140fe08a903f02491c2607d8169024a1bf438450758122038406550738c721904838c6b51bbe0cf2837c09501da02da836c23103f539b673686a4a07b3a4481e4dcd807e3732835c49f09a541a62da86b4a0cf1b743da506581f6048a831c08f0179418679f84d2a0bf19b474687950f514176329865909a539461fe8e50a0b709242ed50598ef61f5a82bc1d103c941566fa83bb1ca1414e0ad811ea0a3092c1a9504f82be13f403f81cca09b0b6c1aa504b9cc21aa2824c4dd0226411e24c84aea08b054409a50439b1a0e246b95041822a40fe37886faa07b185c2ed503b8c121aea81cc11305d940de11086daa06b179c80c5033820a04c2818c5e5201d40be2e98356a05b199c807502b8c2e19f41f18570a053044c49850278a721eb2812c35d1bb9408e1598369073540861b28fc8a03f091c13b501d848e0a9280dc2470bb540661da854c9e830b4c7a08e42a02f1b3c35550158692196a809ce910bb54046398874106453dbe3308f6ea01f1a9473086b6a01b09e4227855ca0170acc1bf500989de3ffa7eec6c10d86194c7ee50078cfa196a745c65d1d15401633986c0a00719d42bb50018cea3fe2128c36f04a13ffe33b8ff89ffb19cc7fc4ffb89be12b27fcc65f06521a727fbc14f025d3fd60fc85569fe70b4c1a8425584aa) (ReplayFast.packedGroup 6 0x110413a52578e9a49563e786a89d3f0dcc74f45b98b6a16e48385253881e1412928c4211cb53b1611b8ec4a49f103431a82390b6549362648132972305645c851f3877a47cc1e0524b881614025c8cb910605492634183208aeb19f42ba5247808a050436c52458cba155a921c4ef09a149062a881faa47f174c2ec8468a47b1b84722522d905e0f8c91650cb80f613d4865523b81da112c83e52398b8e174c1395237856248d63998716a46719dc26c523181ce033270dc2391c350286050809f0bb548be0788494a45b18d477151e981da47a2915c2d5005d42160ea9084a4530e9402b522781ce1232912c5ed0bb5488e6e4922182ea00ba767c1511d9d487e14780e5195d48762098432a43739ac31452198c96194434e47b189a219dc3d884cea42f150429f86550c9e133c90ac3ff07cd484e119838f04e10a9e37386f9017a002c091429f854e174c14f52118c36187430a89d0a41f0b4c1b18df0a41b164c350520b894e142a904c1ef03bd481e3e5878d0a9948160ab811920fe040c28852038ce2137c7c952018bc2434a051c0b3049a028a8ffc6510c961a628fec4210a1d47ee36d877709d547e618f91f7a38e048a8d0c3e523420fa2845c10d211547d604480d5015947ce2f8855683cf004c0f351f187f21b6a8f7c1d103fd47b684c80b6a2b7456c05651eb8802021a8f4c447016d45c60769170a3cf14c413dc15f0a0909c613885cd04f54796044818700ca3b5c1d980aca3c70b7c18d51e1824a477e85883d0a3bb15b410651db88120f028ecc05503f5475e22780b6a17342e40db51d581d202da725c1151c9606da8e9c3a507fa0ef28e8c4470919473e04580aca39b08ec04351cb827e089c8e4c1230642471e3a28700a067065481951c58112035405e51c38b3647062f58636a37f06dc7548320a37b041409951bb8122038405b51b981fa069c0984811846a38ba406c811101a021a8dbc61b0d8546d620585350a0546ce04987bea36303fc85b51af8032007c04351ad83ae0b728d5c017003a021a718ce3102310c0e080811885e70c0c179865aa35301ec03f8504a34f102c078848ca34b002c0564e319c6204028d1c2f303f50bd608d82f5060a196a8d0c6170ae5467e17e8e38812b025404b85daa33b15441df508d881242328cdc2890175466638a81b6a32f0a0c05d5195834a3e228c9c1552065464601c80e9010d118623084670bb5463e30d86c485330ea41e1428f851e0a642ed518d81f20ba408a518b8102020c2b685b0a313086418d46d78dae1d1418d51878e4a080a8c2c035028201141fd9036a307009c06650b782b60462708c07f1c213dee06f8f7a9c3703cc70d4bab806e0fdc36d4057880a015a5cdc08f01752e4618290aa8f5f1ebc5d5817f176922ee46788c106da22ea5a7cb4f031605fc5884b7b81b642da5b4cb910a4a2e6a59ac0991ced2cc65988b6916f60bac59a518185ce051408a517f827603dc091517d80220792719c0e1012203225a7cb4f02fa2c625b5c5d70cae14f42a1864904ee09cc7198b6aa2f71b6c3418743064545e606d9177811602aa836c53d0a8641b28bac15b0a092dae18781fa966f053c07e811896632dac59b82e516612dae17382e916d545ce073809122e3112c05b516fa2de06240bf8b2ca2df2cdc0bd8b4ea2cf459c58c8187166d459e0c49166a2db007403580b6a2d70c0457b5169812203328b3c18b1619459637f8124925f2e7c29e853f125d458e0ab811ea29b03fc08e492f925e45348b0c57f0b0a24828afc0d50db5457637380baa2b71b840dc50b9a1721c4257bc53d0a862e2257acaf515e6161457b4af58afa15fc57a5159827a04928abc049008a2d0a8aac0b70046046a8a9c64f0caa134a8a8cb9f172a1a0c5be514f881e16ba8a6c53d0a7e24a6494857d1245452e29f85430419452629e8543046a07ea7afc5e7076a3d7a8a3cb8309562e528a2c53d0a820f028a1c07300fa03b40798cdca2830b0411d86369c6700ec719492f8a7a14fc495c925125e15ec4955139880a0f02855c159023d420e20280ed088e125259cc53d0a7e01c403785ac963f2c7c0c38b389feb03b48554f7b8db2163276dcf7b055d3b46076848c9d4f193c324840d1da125c628f8970971f05c40b68e76971308cc0fd4b4997122e3c25d8b489c6703fc0498e76984b14f429f88a9810602042d6488f964a061c59f482f881a18d4415c0f309251f7e2fd86670d691f763308ff4800f01140038c228adf1b5c3a28e3a8a9f171c2e682a486130ba402cc11b183901562f98df480a705548414007800e01246288053098e314c02a8309183a15bc6278dd1074a154c330854f00b231622b7c309183a01246288053098e12ac629430980aa01246288053098e314c00380471872384c18483050cbe19846198c450aa6313c2b78c59045e3a9a2b7c6830a8e22a22a9c3a50781015602483ff18a1014e0248c5100a6314c02a808307fa04cc62780fd0956307202ac05318a6012462880471872347c62c80550266053c60e84ab189e31541d28057888a0ef202ac007005603f460e805700b219841e0805480b3001c0238c3921763114341882f09560ba46278c330aa60f0202bc04918a2374402ac4ab189d014e0248c51008e30e468f8c59000e055420081330a0203f432f8dd10d2a))) (q (q (ReplayFast.packedGroup 6 0x4d5e0b6802ea6ab02840bc47698932137c36e8768a6a7161429c86670fb21f5c3c6877b21be1eb280cc5e720323be40f08579247218da9a8c46f0a2d1e6e2c786368c17182c209879aa69f0b141cd534d818e06ba38fced9024d106e2e98276883317bc13a42cf8c0214ec1b6879706760b4416785c50836106422a86c90ace1ea438f821b03fd4d2e3e4876b095d41a683486a4a69345a40d6534789be36a2274c3b9075d0c6627483190d1149de93a92770a1543de3e18dcf1c0e43da7d5d02b1f5644129a2c2270ded4d0e2f78276a58714ec96145678c02159a9a0c36d26494a661b092989eab3d54354533f859a4bca99ec2cd267708fc1a14af38b0a2bca7d6c66b09be12643b7877b097e3eb4705531986ba4c6299cc2cd1fda434a99bce5b0ba23a8299ac5d11bad4cce33d865a9d0b14ec3018e8485ef0bdc32d53318a2e379a997c49f09a6068c97dd2fb1bad4cb601e803b062549ee0b28dd88e33053c93d46c785a20b3c363871903c90f1620283c4a65732a46e084ab1b614ca612385ef056e4a02993c681096a137c27d8d80a64b182435a53239b9e1f7a4b8c97112f14c862fd86458bc2497a2e0c6131c6d16ee2dd86450f5a1d343eb90f68b7717042dd531f822632a298ec5fb24bd4c6e0d781ab0132033298cd2571bb94c5e82586b4a62b36746c884ab19394c4e04480d5015d49a63099268a623101c282530f88061342986c4d309a212841f3530b82ee05d473b53098c3a38da983cd2d1952061c6074eb186f605cc75853058696176a820c0f7027641025e3c18d178d3e5e9448f96a0cf19ac8338e0aa607101c1e25301807e00f42ae52b389324aca97fc1d504e94b9e3e4877b251512b626f8e0b25ce12b239dc73b0f9d4bf6131830aa5f739fc97cc5d50cb547ee1fd91faa5ef145495d4e7f85aa39fa97ad22b0cb54bce24c92b6a5e31704320833ca5df13bc33b906aa5db020c24750ed840e43b21dbc547076d436632590d8a5d71f7455c52e9876a4872973c579076237d2972c1e104e94b8e33a8570a5c31934329869ea5bf104c2e24f858bd2182c7c250df8d0a12a486f52dd809e01442bb52db8bb209d296cc1ff0e461bfa94ec5f925394b5e7e98a3c8acb17e42bf86690ac94b563c692bca5a719ec88452d18be61562967c037006210e28adc08b01b605f48ad52cd8be237d2820d04102454ade29d92b6a597040408e40158e4a0052964c4270a1d3c46015802d1e211ef63de87970f754b1e3b686dea58b14ec30185c4a587180c3cd52c18cfa117a7fdc4991ff54afe2fe86249e87187c7a152bd876a437a705c66b1c154aee89092751c194a0e12392832502394c13952b9a29a2cdc0d552b78ce21eb295ac5790fb9110616a8440a567137c25752b1880e0ef2937c14723f51106124926e874f091c1d385f5048e14f47e981f908810e9e29e85f31fa60e9c95552af807a00e413852ad804e00ac0bc52ab9fa61f7420483bca553081c9544e358bda38d2954c67d1e01344e209843697f7325c5fd81871a254a9e0c68d12a54b07cc18552a382b241fa950c24b05a60d9c1aa529f8bfa18a294ec57f0c4d37f66fe8e7b06a907c633081f09d630d5c2e985d91d614a6e3288512a533044c64b4bbf8312062c5df5297812a02da5d9c18903162eca875d0eb012609e21d3c3a70bb54a5620383c08aaf19d42b941f18be237d40f88556a5270e9c1de529183c24a3e32e85911d164a362ab855b07fa0e942f883bca51719ac26f8688a51301441f0802ea50f1744289526d8f0e1e826bfc207005d35e6936850a998335fc66084bd1af14a162bf8b00a50709dc8dd829ea50309dc8dd901ca4ff013402581aea05340a45185131a26216c46fa527d9bfa39ec1ab4de9818e06b20f8c1f11bd1439632390e49f7f09247df413182a604c2876c619054243b42b9512382e6448a93dc0fd0261152e2f2854a9cff196416b8e7f0a2549e6286850f094e49de216802ea4eb1294215850aa4e717d422852718842399a937c1ed03bd49b632a85da88fb120c23e526b8bde092c1395269848e17bc2ed526788060f923c2c5ef084e1e12932c49f1e95498e2e386470d7d1e961cd839905560c5c3d28626a4c3009412490eaa4bf3ea435a4ee1890e3b8292ed0d31d664092926c1c706ea0e6a765c5831d95433e2d290cea07b14fc81e500d8be24032865c40b219547e609f91f885eb056417a4b6b8b922daa37bc1450ded08061fa82009f2719c47c943ad80a20eb2924c14d249148b61ff922ca32f199c88b5073811e465a094c07502513fde07e8ff6a0ab17c482a45bb8b7641ca791c0831e4533762e48cdc9d9f01347675213846e484a8c6c145231942460a09090a28317bc8a0507981aa41e2830c15720c1427611d909ca0f7102483d4f998cea3e62920c155249946d611a92408847057c8da40a38846028a8d1c233234546e60a791b8a33b10248ce51dd845e47728d3c535234d415e10a9056a28717248a150df8bbe437a8bcc17d22f142ce0ac90b28f77180c3dd47b38cda1eca3d5c13b0f551ea633687a88f2300ec3c8525b82ae41fa003c043000d154e1fe8552a2d303848b45259880e45127e9c6611fa53e7e1fe8f9e88bf0ffc22f4e5383aa394a726c3fd1c990aa630f80c7055148ae16b922a991b061c6464441a036) (ReplayFast.packedGroup 6 0x2647b3542b88020fa2a14c6770d3d509e16293429d7717ac2cd91c31e5a155475d869aa39b10348e65425884e4faaa11c61b1ba5508628d879d8cde1e72a0fc5e11f8a1e72a0ec3792009506e33386b2849f093c7a154199cc23d72a0bc15f0816021a853c0c7084e38341ee8e0e8e431bf439090a6a82b022405d50c58a0e196a09ac135025e19dc86254138d2a130c32d54119ad6322c2558d64a6cf348469484ab18f9045e0ab81168e734d9c39c540f89c23e729d4c54b1de63f0a9cec613048e0adc9ce827690a30b0442853638a7a4d8a1dbc3f9076d4a9e0c392a6a493089c924507381b241ca094c06d02514a0e1b49282a34719bc9d445678cda159a84ec40f2139075e0eb91a2a7fb0c949fe53c385664f0aa06c5ed0c6d502e2be8b02a8134c6c07281ae8bcf179c9744829905234aa75fcebf0d790e9e30982b7074d4f161cf83252789501e0998023020a03340d6540586f23902a01c5d10a1550063238ea49d070dd474153ff881612329fec23506154fa604193e8a7f7076410853f98cf238b29fbc6470d794fd60c39078a7e708c41cf4a298afe15f451453e5a7ca3f0a9f8c585257d15c62a985708b1f163c2ac53bb8c2e4eea9f2c57d27c94fbe24f8de70a5e44129f6c5fd10994fae0638e0ea7d301ec24753e7811e1c229f2cf871e5d4f8e1bc8ebca7c319ec32d84d91a4a0554862812ea7bf19ec9eec3790d8140fe07b903e867b08fc19e53db8bc64a7a9d7c67d275d4eee9dd84bea7b3092410453d7874a0efa9eac51725914f4e2fd8624a0d3147429547818f02149a3dac7b70f6a1b3c6e79068a027184480952df8bd24b7a9e8c5d108a14f3e304823f0b894f3628e8e4ea797037c7554ded8c0e14746f653c9862a213c71253c7809a04ac7705281848e4a029e2c3271dc141be2f782c520de09c29e1c24704e541be8378272a783031c1ba82b3277f187c80e53bd89c2149a9ddc3e3270537a60e38de8a7730af49dbc3751e694ed61238613056e0a829d9c3c70f514ec62bf87baa75f0f8c26c53ad8bde3bf29d5c51d0a4d4ea6303851f0d754e9e1ba81aaa74b327463e817f031631ac83e8bc0a747091c15153a19cb64e7e2e585d10c6d4e768dd82a2a73719f430c8572a73301f403d8332a72f492c29b539584ae09942ed5393885a02da993c18517c149ee162839ea49b0af4926515d835206ac1ba9168a2071cc41574de986ea37a287ac64b1e95438612591029c1319f4269484d88264a7c3128435044a15e405480a721ea0abc1e3872d22ba116a2ddc49f0cfa35fc70484ce8b1b01ec426436f8cc212b20dec1bd21c206f41b7838107060e141ac836b0d0229dc3338365147649ec27d8a630932137c99385bb1a5235ac166814901be088c18d87410b190dbe0de836f21c30de44a9436f94ee199c0de836b27260dbc4d586090d6a1f5436788e51fe21a947e189f30bc229bc12590e114e54e4e3408a3b24f613ec53184df1b3a0d7c472527b947606f41b5927aa66b4cd475053918a2e142a86fc77b0a72437a9c7c10f0615438616290e0a1bf437c3d64d7f8a7e35fa9c6c1f91fa6113c13850f58c3243d29c5d2a103f2198487142ed82260d6c17653898faa4e1e3678fc2a6e7497c2df87468f3718343cd858f0cfa0a447805371803e4dc294dc427253638b2429c5ef0c6d213e306879a837b214c42781bd26e627cc472836102261aa43e4876b2566298c9b68952a6e70d8c169835102e6254a9b8c06d0235438e16990e2a6b714e47f68fc2a68f0f741d752d382ba0732941c2b326e5401e208935a9c130b5473f83e11c1935fe24f900698a70acc9414851846648e48a0484d8256070c98d46b1805205e22b7c15524a512fe24f93711bb106f69a384bf147506ee0dd8061037912fe6bf84bf14c619ac7208a7325a6382225fc6811afe13ec428884d14c629dc24c84df0cd60db44d589531c121f2c3e487c30efe1dbc3bd8dcf2516382c739822714ae109c0638e0f078e12fc26086b11d8604fc5398b9318a617842c4862905c203642b74e099c0623926bfd1110d0235fc427885314ee29cc1b685e10bf626ac4a986a50f961dfc7048a71270b15fc3124e098cfa1864876938307c238349bf4d7f8d02213c4298a7706da26ac4a982bd0c2635fc9bf8b8f270a145c72d85cb0bb20a9415091bb1c114e161b685c1135535fe15e8d7e9c6f14fc30c8e36a6af3d747308e72a1db093c8764d7f8c26127c29f938307c24d5c28b850b1c8e1764216816d1afe0a829abc613084238d46eb809f049e4d5a9c1c67d093e1364267857126eb04ac92953478d024dd48889346a6eb4dd493d8a3aa70305949bfcdd71c8e108428b50f786be43dc701537d82ca391a93dc8e514ee0d7c70186670f86373c70386b50b7e181c1a0927b14ad4dee77e9379853e08bc7be479b8bd61e6a9bbc40d09194dd6340934789f64d1a9b9c24721c14d1e9a38a62a5a71f2c3e487970ef64b4c75e8a70a5a715fc2fc8e0b0ac61a1453183c709b64b4a86fc58521bd4dc633e83e3220a4dbe77384d8a6db05cc73d8e94a6d715fc2b153698cce1e729b3c76d095d419e24c9066a6cb377c3ef53638a7e16a45cf44ad893212b29b0c09323a94d7e16682eea6bb0c5c1ce535b82ca144a3b4c66b0ed14d66166866720e30db4304823f20e1)) (q (ReplayFast.packedGroup 6 0x17942f782c506d22be423b878f0ef22b9c3b187c91266104c21b86ab06be029475a8abc8d730db435c445588aa3eae7d5848108293eae32f8a7488ab197c53a827f08aa1f2c7e14eb5849609da57dc6610cbe192c32486470bde0b14957839f05e60c9419392391dc2121c31b92dd0b5d115622a878d082a09fc57cc5ef058a0da480c49cb81d641f222ac27f0bca105429c865f1206115454a896d1566272c1b68af89567071c5594af98c963d5c80393ce88ab197c326836308aa25b235bc6b90d6e16fc75a4adfa8021052568c2c506d24f124c7c64b0c8e1362430c4770d8f11bc77a458783c202941b482b304e1105632f8ad114be192c20a8f4b0cbe29d456693bb0bf609fc57c864b082a3f0c3e5877f1e96179432f851b0b0e25fc9ba898f0af618922c3caf9159a146c32584150842144c32f864902e6161c55589170fa2430c4ed45878c96105456693bb04fe3f0c3e58f4b0bca197c9ba8a830af650da20ac4150a463eac24544178af6263a20acad10cbe192c20a8ef515bd1056568865f14be09fc7e187cb0f1a10549f793bb0cbe2a0c2bd8ef9287d105632f8a870cbe50fc535865f12b62b3413f8f5d0f961e342fd8ef90b0e2b4432f864b082a378c52f44158cbe09fc7ae87cb0f1a2184566866f09324d6c3e18dcf0d6a40d42f2853905be05cca1c833b0b8a105c20a80350d8d2b465668af90a3a09fc2f2865f0c963f0c3e58761287a2bec7a592e915a150f6325827f0cbe50eca1f8f4b14e950de2fd910a95f309fc7e18acd277617ec32f87c31b9e1acc3378a6b159a4eec2fd87c31b9e1ae41b58ead0f9a1b443e5877f0cbe50dc13f943d287e510ca1d8adf26ea2be2a21c27f0bbe18a429582ab03660e74a20c2ff073550fe32f8a50a87b0dac7568e9524e150e632f8a429d2b197c3268e95150623b452187d11c6e26caa1bcacd277609fc32f9437287250ec528865f24ca29aaa1dc5df1ce30ed47388f5ca87350dca1a8e72a86f17eca1b94358faa1b3ca1a54378cbe1acc3378a5f0cbe50dc9f78a6aa86f3ab432f8a82a86b3f0c13f53bb8cbe2a1a9bac65f27754d4632f8a5ea68b17ec35c4acd959a49c632f895aa21f1a943e28df6a1fb191c71650eb81e6123a738ce7124393eae3258ef58a2e3792741cef51df1392e07c8ddb8286392a566c65f15162ad632393dc95670dd4a1c8e8295231d243678dda84ff197c330827f14f9271e3098e34909b191c70f427f8cc2197c13f8ab3109a06f427289c70bc21a943e187cd1b9e1b44a1093ab14ca4eec52c49c7956621340de93511313199c272878091ff1394293487f82e64a82426c661109a239a43ec64b1f552136559887d0f86373c333887f0cc221344d6487f8cc218243e886b506d63f0451e487d90fa0d9c47f487d9eba09fc33088ff1f824a844c4887f10fa1a942ee85e1156a183456649898cc223fc950817304fe1924938860d0d4a17844c448ff8cc22acc4268f5d21ea2a4447f87d1138d2136330884d06ea2552426c66104fe192c8758ab321fa0c5c9458a650cce1a2426d910514b20bfc13e8f4b149617a47ae87cb0ec21d9c3bf8955249a29ec2fd884d11cd43f63308955038e0acc1ce50eb8cc21edc3678f5d1496120486b8a7a8b67100c11a85b29d5f10842894ab395663ecc13f4abfa05644149ba93ae956b0d3475790eb03da39f2168c4e50f921f0c3b5877b1c0e0d14321863d05a212bc79793450d112ace3308a7e8fa3182411f836d06be1f4470149098092011c2b347a5806600dc259445586e243f213fc45504fe0dc4330895488ab3f0413fc27f0f4a198422a8b011566199c304836d0d6a1f543678e03124111563308a3d0cc2115413f8a7e88ab1e9433484550cc2192c1b68e8d0fae1f543bd86cf1eba380ca1d81bd09ca1aa488a868906b20c5c887839712120b14566445584fe198453f8455037a13941b587a50cc2199c30486b50f6a1f5479786890d9e15e418b8f5d0d4a1aa42ee85e106b22ad4701910f12122b3455f86111e092426484846f1245443e30486670d6a1f6c36884e527552ad65488ab5058a11bc1cf8a9d036637b222ac36b04fe19843258455157228fc74687d50d9e3d747a58a9088ab198453c827f0cc229fc1b586610c963a343ea86cf1eba380ca1d427f8c8e1af4330865f0c1e16a42fb86471c5a1e9453d8a790bc21a943e587970a7619a42bf8dc7221e39b413f8a590b8a11542b14fdf86c60d4257fcf871eb91e963d2943695c30dcc1b18fde8f4b2b843d2866114fe191c30e86be95c319843d2837714fd1e96a1a81bd286e1e941b5866115c209443248ab31d1e17842f48ab50b822a42570c66115c21f543678e031eba192457f88ff24ca170486189151246480c4844aff8cc22482570c6670fbe3a3435a8aff0c0e11dc57047a58cc21e9453c543b9e9623fa3d2d437286a06f433089550cc2071c3d28a7b249a50e617f94388f4b180433385e10afe39b43d282ab05fe0e72a1cc2bd1e6950de33089aca86b50d4a1b84e5222a19a43308a7f0f024d4629186610a3a146c53d8a5914ca4d446f354378cc229e2a1ac6610c8e50d288ac6690bc215fc88a54359c3e26b2887c5e10aca443c352543386e20d8c87e54318e860c6a4eac5fd0bfe2752a17cf4b11bd50b66e791a29f7713943338fba9ecf) (ReplayFast.packedGroup 6 0x2982330c66110c30bfc536466184fe10542c38e0b270e1eda2c3c41504fe161417f88610cc22b4c2be8b070af226e4577902b0b0e2b92430c66104fe179420a857d05fe2184567887d060a1a944c487cb15da1d84974933115c521f613f84150afa0bfc430887d08ee2b8a43ec27f082a15f417f866110c2161c56748618c1a15e43c4c5ef1e09198613f84150afa0bfc542841504fe161417f8a890c9615e43238f01223a112c32486608d8f34a40c58c0a8cc317041b490850f4d161e13f85718bca39c22b7cf870d4d12a617f8a53087318549fb44378c2e0f8c9d781a108d110ce1288a3f07c328e42b78a3685ff15c425482ff082a199c13f864b07c210cc21b86070a3a147c0de8f4b1f861f2c3e18dcf0d6a0db421c8a69126e292221cc78d04fe2acc57c89c2886f192c20a82ff086e146c0de8f4b09be12a41f0843304fe262447c87d1127627045598ac2886f12a41f08a5488671934a1982ff082a10dc0de851d0a362a621f0c3e1086610de3258f4b0c9a50cc20a827f0bca3f0c3e5878d0ec228d41da8937206a29040f0843888670f8432684a928660bfc20a81bd0a3a28da1f0c433009a12a417f84150cce09fc32f8437037a147442085e50d4a24ec9f287c914ba296c3bd860d27063cbc1f08860886f1054254866704fe14e43258f4b0f1221f43e5893b0cc21d843c6827f0bca192c7a589b7149e26c41da8413206a161c21b46618f1a192c7a5827f15662be44d244338c9a12a4a1982ff082a199c13f864b0c8e134c26c84db078e19842198a3f14b623a428e8e030fa206f43e489af0ef62acc87f8a80886709fc25482ff0c8e192c26984db09b2014420a85e50802199c32f83e10d8e10cc0de85050a3a1a9403a893b0f9229743bd868510c315e49bf88e11c1a1f4495489a68867105436386470c9613641f084d309b6014413f84010cce14e47a581c709e21e24219887d0f921dec87f8861274e26c243ecf5d1c06237a430d0ff0d0a21744d885791c1a081c9cd44338c9609fc29c84150cce1e242f28ab3102a269c46882c90c0e0d7c219836b24bd1e26304836d0fa208fc35a88e1285e4b7c3ec46c78c9a0bfc323864b09a6136c13f84152866199c7e187c90f861dec6e78689062e1e2413e86090d6a28dc1b586c68f13105433382ff0c8e192c26984db04fe1934a1984d900a23f0c3e4877b21fe1a142bc87c31b9e0f8420084b50f1226f445d887306ea4e6c28e8207037a38340e381aa8f13105433384db0d120c5c34285790c9a50cc17f865f0c8e18342b98789040e0dd4559850500ea057c70681aa8f13199c3c786b506d621f4363c51d037a071ca048f348953192c32f88ff0ade1b1c43084150cce09fc2f28fc312761f2c3e488eb15021e343bd87d10afa4f942a48685136206f4254878891ff218417f841504fe192c47f851b037a3d2c26f893b1312293a47fc93b14d1218632588608d8f105413f893b11fe2a4c32585230d8d2a4e20a8477037923fe326943305fe105413f864b11fe2aa426f851b131206f47a58a9292773f0c3e5877f127523fe13f864b1f861f2c2f2864d2866105432f856f147e15f4a1b8a408adf40ac88293ef0ade4eba2b8c2ff15aa105413f864b11fe253c25f89510a3626e42b848ff882a0bfc13f864b0a3a06f47a5894d1eba24dc3e588ff12b12b7e4a8851f129d2b5620a866704fe192c4ab8fc30afa1f2c3e4878d0ef63dc479785718ae22532566c5791d0526e626f89888f1311b45598a4f0f122a024dbca5d1566269a4c4c3b51eba3e8c7e646618cce19824afc57d1f1d1e2613f84150afa192c3238f711ebe1e2426d87872766133a43ec9b710fa26e245dc4150cce22ec43e8a9e927717942fd85850c4924de95e88cb9de63d72330c57d1f221ea22dec1b5031d0bfe20a866705fe16f22b8cf4b037911562108e0d1bad0bfe87a82fe8867071ca208f3485ff1054333827f05fe18249c486b285ff09fc46582ff08aa10cc55986610c8e26944d783b50c1a36cc8788570886710cc20a45bd837a0c143c042ff882a0bfc219c98903790c1627281bc85ff0bfc2978dc485ff09fc20a8455038e179449b8d2f0c96199c330865f0c92191c7e1900f0f961f243e1836b0ec21dec6e786b30b7a24ec74082ff060a0bcc6d18cab1a7a06242a38433120124ee3438dc7062e493c1ce4937a6d217ec2c2910b0fb123fe3c68af888ab09fc22a88cba7123ab245dc9d904a22aa222ac27f08aa1f247e1445584fe4e243bd84150cce115432386b30bee181c30488bb1f5a1054465887d12c2094449c48cb92be094449b48bb947e094449d478f8c0e18244db45b58c96191c26744558b6a105422a81bd04fe191c2f28f25232e1f242fb86010c0e253c4ab8fad27de25422dac359082a0cd422a81bd0d5e09fc1af878f06d60cdc2da88cb117617bc162861309024a023c7c4150cce40c413f45b5a6a64da222ad435082a199c35985b50d4a10543e686d111fd105693884550a461054325878f0d8e2b3413f8fc30f86373c73993508f1f2b5456f827f0bca11545668fc30f86373c32f8a5f0a3a393c3c78ead06d63a5256fc4550a46105432586c695ab197c535478f8f961d849748a508ef319bc48b443986d21e9c05284388ec7137482344558cbe2b7c22a827f1f562b541da8afd082a)))) (q (q (q (ReplayFast.packedGroup 6 0x14fc2a1823b041a2dba818d0070bae172419483870702452413950199046450c88f500784763a7a78fcf1f165b061c0be8b2ca0072bdc1394b7b9dae2dea764c5cf0b923b227efc5d70b920b141394e838bca3a0a7e6d147167d3eb617d82768adf15bc3434f1f9e3e2cba7d5c21f04462d9a7c8c5cf0b9218da7c7c64f0c921a727b8c22301be0ac27b4c53f0a82131c1f442c1856e0b047444b738a7a14fc5b94f5f85d21bda7a0c2351022103c8014b73945615ec5174b338bf217f457144ab966612ac5b94f0596da2df41748b3e9e0708bc7444f018a7a14fc77cc07f00fa16b2584c53f1df216142bd8b089df314f429f928516093ba62be93629d8f1a742078f46966b041459a4eb5881e16b2758d1a91d53102c2494e9f881a213274ac933022628ca740c5cd0ba618da738c27f265a3d0272fc0db0286061c0db4e29993e322c1428c1c9c3f102c77085049c2f102c7634dff837a29d26fccb25167e061c5b14c97992e303a6e3c3f91ed136662f4857f221a3d726c7c5a50b4e021a64bcd2d030e05f4654907f19e92bf6323864b12e92bee33b850495f301b403884fc95e319ec24f89749393109c4e44aed8c3610742344ae78c0e506a570c57b147d2b5693a8e0d24f11cee1b0865e85df0d847f8873b05dd117676180b908b9204601e881095a7100402984c700560f924c1c5f303de49824bac04d00a213622b9c97d0a36260a0f1c1e312b112ce4be851f12e9078e520817303c6449442e8dfe83c70dc45204193876a3e92053c1130ae61f343868193014e02a40c787c90ed61f2c3c685e9076a3a0c81a8fa5096608841fd81e3093612740a58e28959f0acc13a4ac39cee09fc32d84a5220e00ba430c1731d62194c32c8860958312dc25d8cd8957f02dc2f78094956b01448f54ab385a63f7a549c113195512fe0d18ee6886f127c2138437097d27966c78c97095636624e4c61b08d126de1ff83e892e70aac14f46038ce2180a4b4c27f0baa10b497a495fa5f2144a47fc27f093e19ec97d46bb8cda1aea47cc6510d7910a621480c508d11b4e36983428c7f18fc31c86411c2d232e136855c909b14fc29e85ae83833aa40e046619eba3bcc81a465f8bc21a9a31dc5e124b9181613f8df88c07180c72f45df88560eba2dcc11305dd16ce08e914d2099161e3078e9e8ae717a47ca44a986ce4e2a21cc093005d10562f28e8e87c316e49b942ff860a2bf426e8af085a315dc2d9857284ff12a417f8fb305fe192c1688f4b082a06f41f0827f0c8e38b447c42d188722134168454b8a46145a21cc43905fd0b4620a82d109be09fc4c482ff0c8e3a9420a82d109be2b0488a8ac2895309fc20a82d109be12a40de89890c0a0f843258f4b119512a628c84df1e9a3f0a1f0cab505fd0b462a5827f082a23fc0de8fc30f961dfc31d85e50cc20bfc32f864b05a2161c51f90f307c24fc44ac42d18a9609fc20a88ff037a18ec17f82d106d63af44ab42d18a9609fc20a88ff037a18ec7e185e50cc2177c17f82df05a2059487990f912b224dc254454b84fe105447f82ff0c8e3c0c0de863b27c62a042c2854a91ff105413f866105fe43cc32393dd12b224dc3258f4b12991986330940105fd1986534841504fe1614330854b86d2152a330c41504fe24dc87a8a488bbf177c33089a921e60bfa2efc5df14d20bfc20a827f0c8e23fc0de8e1f0c7618544f248ff85fe105413f864b1eb63ecc4f2857d11763d2c4e444a9895229322efc27f082a16142ef88ff0d163f0a47fc27f082a24dc17f895f0c96191c7168e1f11fd257e20a827f05fe191c0de863b242238b47508a5491ff3d2c4e042d1847e3d5c16846158c2a3a8247cc63b12e5232e254896890c34a1c362484da1fa0bfa345ce6b257d198642682fe8c0b19ac1e5860312bd161e57082fe886719ac774434b8c0a158a17fc27f1f860d2c47c84150d1618f4465866104fe161c3e4877b1c161f0c70388ff0b7e17f42ff8a930a9626dc1ac88610cbe0bfc3258dd926ea05944f3834308652a4e23689b78bfa0bfc53048ff8b0e1f2c3bf827f0bca1892345c27f0bca161c3e5877f0d1623fc312468b882a1f243bd85870d0a0c143308e0b06960bfc34548ff8696161c20a87c90ef61a14182866105fe23e42fe846d14c123e617f8a889197198413f8587082a1f243bd8e0b06960bfc31d81bd119617e434548cb84fe10543e4877b0b0e1f2c2f2863b037a1984705877f06960bfc312868ba4ca2bba330c27f0bca161c3e5877f11760d2c17f8ad309522b3c2fc86248697161c13f88bb069518ee33493e486970bfc5298415090206f413f863b0cc2161c17f864b0bca152c35287c90f861dec7038f2f0c7a0d642ec823d0a2605941a5834312c918ee4658587082a09fc87a854b860a06f42f286a50f961f243c6876b0ef6152c797868b03c218ec18b938f095d232e240827f0b0e0d6479287c90ef6192433082ff082a06f479786691c6a18344c8466184fe161c2f284150cc21a943e5878d0a96078418287c90ef61a2c18b876b0d0a18ec257810f1e15198687a86609177232c77c487d8f923d72330c27f0bca161c17f866106b23a0c5294661838e2bec17f8a890cc209fc20a893705fe192c7a58a528cc3198413f85e50b0e0bfc20a865f0c960c1435287cb222a1dfc95f8a85157e) (ReplayFast.packedGroup 6 0x40c42998eb685272e0c1d88fcc829f0d7c46a40c3964a053c06180dd01aa2ca432786550cae19241498b0712bd0a4e06e8b83076212aa061c357164a0354061851105260e4c593451186ae2e140a79153136e030c030806500c62e0c288839316b62d4c5b08b59074612ec1e891e10eba00448c3451186ae030c1c98b4086af053c3278b850c921a7c8a989b722a22d0c535414f86ae2c9406e80d51652451414b815f0816053c327865509b213f21abc297029e2c9406a8357228a2caa1abc393170a102c32786550c921a6c26c90a2852f030c5b1414f8186053c29a852f16b9053e327865509a62c9406189b7052e0d5c0a78b410a662d1a1abcb5b0a662e3214bcb83076217542e484510a662d8a0a7c0dd01aa030c5c1853d0a7e053c5938b5516b22e1414984bb16c22b1c1da8ae8829f14cc5cc40c982ae0732061c0651706036c06b8fad0a222c2c5c2829316462c5c8a28b1d074615840618b0f01922c4407d814f07a242c48ac414fa28a2c7425e8b2081932e0c8a28b1d07462c1c5868b21097a477c3d540c381b614447d68b851646035c5858293162e451458e85610192012c59a80c281932e0c29e853f007a0a5c45140c38a22036c7d680d716160a4c58b8b851646451458e856100962e0c32786550bae195c29e853f1622032401d814f01862c641aa8a3f06722c6c0d391b9099e385c1188987052f151c58a40c3819200ec5c0851101b63eb406b8b0b05262c5c5c28b23228a2c742b08b8304c22c542a383830c9e173c2eb86570a7a14fc58d8357147e261c06186c5168a2782064c0db0a223eb406b8b0b05262c5c5c28b23228a2c742b080d3170614f429f80c904c22c542a38a7881932c44586817b05262c5c5c28b230bae195c3248b1906aa032401182971636069c7c08549061a2cc445e42978a7e0ce451f88c10ac2031414b8b1c81930a4c58b8b851646012c29f80c916360ce43f48a3f118239dc2b0812d136e2c72885c06100ca442a288c0d70a222caa8a2c465052d1446288923b2061144604885d50caa45c428842978a7e150490a40c9834e0a5c0644b85881a2e12885d10b0249450e1d183cca23b4b64091510b8dfe1d6c1e64fad81be2de257bc225044e088457b8b7096cf0fd436d4af78bae17245b38fad15ed37ce6f9917e93cf03944f351078daa3b5c87ec17d239d1b8637080b0970301345c05077a46a0aba57acaf514e92e0e83b8b82a07f04ec81f47e396621f8a87acb8b11252e1629e853f1709433e29a904c970b18d47a344b1893212c25a4c64f0caa195c324895e968b0db40fd4b4396922d1425b84b916852d165c284bd168940ce0a89032887301340828438a0ef10148a2504d82be0732823c0e9039940c62ea86550a15405e0ca81cc9f2341dc055470b8e1605a27b4c4011ed13c0e32786551dd3013402884d49d8f102c8ba4eb78896145a744c15b0816140a57ac53d0a7e2bd25c0c0fd1ced2dfe19c88dc8e4704fc0ff83210e461d0a583c04b160d26de29f8541136d2dce18284ea854b173c2eb853f0a86452c7f08199032e0a9410844398a86150401c8438852708ac1498e88822b1c4c38d86f1028a087c174917d02292b361b4914893d3022405549e7852e46523c9c23b0d2e3a7a2a4c6570c920984187906c83ff08640ff42c18b9e172416085491e0618da2a4c5490b923bf41178e9e8a93193c324904d13d21a6a0fdcb7f0a920dac29f854303f608444f389b483f707ec2a4836b0c9e173c2eb85c90c920a844f4869b0c6e2dca2a4cb7f0a922e041ac81fb0c9e192434e869b0a7e2a1429e8a7f0b92179475b8acd14a63b1c80b8792959b193c32481fb0d3614f453f85e515993b1e2bc886908de121453090cf0f7613d45364eb796fe15245c083590c9e19240fd869b151214fc54285f90a7a29fc2f28579221a3c925c0c64f0c9207ec34d869d081e21a429e85d70b9214fc1cf815f1702219c2d64b818b9203c4867454996fe173c2eb85c90a922dcc31b8e9f10cf08d413945498a7e2a1429e8a7f151615f49b18b81070a2a2c5bf86231f223a7c1098eb706b214f453f853f150a15f4431886703f62de45be8b63172a037c0a485e51e4a1f2c3c6854907ee3caa75bc3590a7e2a14334853d14fe15f426d86850f6e1b3c7924b7f83f62dfc1628b0896ff0b145b9c53f150a14f453f8ee915152c26327853d0a7e1924763869a960f00ec2a18541013203fc0174ae18d5617842f28b0293d314fc2a1822f0419278e38881b683f73adc5cf89e31d6e173c2eb85c903f627a41628a8883f714f42a18637160e0cbc19481fb04e527a6584832916e6150c29e832f03f6278c2eb86570a7e40c41c3834f13d20d745708ab893d32dfc4f1ceb7173e413487a8381071a3adc76489e313cf2dbc8238b8093c714f429f89e713d215ec4f150f58b9e175c1c6838105412d865b08b58960f2c2429e853f150e502c5834b6196a615845b04b8b97162e7a878c5e5240e3f0a826c53f0a8644fa5c5cb6f0ac22e2a81ad1af02312dd617e90aa82df05ac0b78e76895712ac5ba50318bae1724139501993f6401e1ae8a449d6f40c42e790070bae14fc2a1823b041a3ada803d0070d2e14fc29e903106520cc42068f7f206a40648268b80a033208480c504d8a7a14fc2068f7f0c6a411e1408b78a06b)) (q (ReplayFast.packedGroup 6 0x802442c5e32439220600b840f04723b5243bc2231ef521ce09d80f7097a20848b2487186be3d52435c6cf0e920b346f590d290cb0144026849f0cee1352430c051009a217e24f923290bb3d2c1ff8ec090b7435c730942084a7005c129922090af38942c993ac908f056c8ba88470cee13f2423c15b21350c4613f831090833b745b9483b860a29d426e897e906b165c72b40cf802e3872065cf3b019e032c249848d0136184c912482d802e4732412c031220d04560a28187022a3912410c6ed0eb602f400783cc903f0514174831a903708cc180911b2165205601880d50d991fee05b826b01291e2e08281a30f151fce03f807d0b6115de00b86510d32486411d8fbc8853005c30f867d07c615dc9f58429040e3a4479f812d09b11fc606d90fc8f4f00cc0188bac8607056c181479f802e4c2c868473b8cd6138487f472d882617f422c46bf81321f4a33cc2190c570c848e381268b5f0acc80e829f1ca648e22c7cc9d030e30022b7c27f06ce0c322aec0e7211d15162fa824d016609d2122c1892301064e00b86530cb225d49a3802e811b068c7c14079806a40da03bd26520f901d60a0812480e7005c0798e1b1d8a1a6a01fc5eb0b36491201ec017009a3bc201cc4c700a600ac1f4401b8302463200cd13908a1005e2c7801710ca006c1b4801704fe4cb43298039007a00641c386bf0077171c2e982788037005c01e81928033005c1b492ae802f01d4412808d007600f42ae85af1d7a01e400d8073002e206c2f08019103e19a4656856f1a7d006e01e803f0ab6498c2ac401780f2006c03b808d00ea16bc75e820b0c56005a03cc0750b5e3af4122807700f215142d6462b9b5a0a246ab407380ea16bc75e855d048a205400c88b10af6229a00cc5af200a01d200bc5af002e01cc0468019019a312c00d8077011a01d42d78ebd0416005c0398019019a209401d803d186e30c460d828105d60ba461f8c47071a310a2d7c07506f21fea2aec24510b9151601e803f00ee01e459385f30b62156203ac019048a01cc03c84930b1e09144598019111615143e5877f0cf218ac45c80750b5e163ca1d8b27115501d6122801900e601e4247858f048a22cc2a287cb0efe19e431588b900ea01cc01e803f00ee01e42ae88ad1b62151c69d46798b1e178404688210bfe1892315c58f007a00fc2bc858525a222aa2d7c515110915162c782451166209439d87f08033163c00c886486f70dec4304019803215141558039007a1e7a00cd4230032005c0bc929a8a8b091442e8545104a02342d783790fe516be2f0836b24ba0dcc41a4545807a00fc8c786470ce601e412280770cf216c42ad8b410d4a1f2c3bf885d011a18a431585ff102a207a171c57925a10916122872d06ca1514412858f007a00fc42b885f10ca20d42f582e30ab243cc166885b0af2211c29d90668a8b15143d388250e5a163c43b823f059a163c2f288b906b200e401e85ef058a09d42ec86ab0f921f0c703834302ca375c44d866b0932409a2a2c54500ee01e42f782c51e0e3ecc2d74815914616142be88ae90270b3483847e586ba3c4a2c7c58f1c2a1fea2c7c08d102a20d42c785e11e260d7c3f247ef82264aca3d3c08d10291e7e1b282708b8b19bc2e2472d807200f43d345c58a361aca2c7c85d048a163a171c5eb05c5163e0468039007a205442f86090cce163c35a836d0f3e20d22c7c85f0faa1f6c36786d11eba20ec2378841090237fc18293aa88630db481242e3807a00fc2c742458bde204a0e9ce6121ad02365748369011a1f940898824832700ec785408d811a00e401e82471e1e2ba41b48acf0bba17d40e98245112a22943f78881105a12640c9424595d20da41ac8871164e197c3e4882510ae211c1668499256e0b8c42d41d3807a023419a8039048e2b3c2fa85cb056621c400c8017093e142c289851702f24bbc1ba81a10a9d02365ad8039007a091c7878ae906ca2b3c43985f510d62c8c2fd827d007600e401f85e921ae1f2c3bf8bc119422cf421885c50c5202340e98245043a037439682ae914b21c45aa865d1149157632e855c96b700ec01e8c7e8cc309fc7d8455d807a00fc2f8855c85c70b8c71b883a85c73f0c3e4876b0a722c8c1da8661117650ec2bc88412056211c337849909620b8c3d64b598bf6189a593c03d007e2c9a5aac03d007e3f444524b2982fa05ec5e04871965221c41ac8ae890e3217c01c803d16aa091c78782b310e609d432f85f50be61f2c43592d510e12d56591885f0cce00e401e82471e1e2ba4159885d06d209d432f88250be61f2c3e482cd10ae1e3486f4b53808a3daa21bc4371bb12d1e28e8ae6968b14743039116914715fc451456f85d60ba42b748a59e1e22925a0c5dd0bca178498088a4966331d45ec818119bd2ca61b28ae89633178458c4b278cba3f42591cf6310c92c765da8c7302fa3192154c0c7247e0aa258dc67b20d52c6628c910e962f022406a8f9128292c561f384d895ff2bfc7054b0f860a4452585c42f0a2d2ba615992ae958f17847474803900a147c40149e1874601a43af90810799079e2a381e7076d230683b81be87fb0ff49eb47e981ce0ffc232918307cd1d76018804322bd1b1672a901d04110c0e829827f0605144609e90b889573b640db43578f921f5c7d742979d5e145a061c2970186) (ReplayFast.packedGroup 6 0x42e633788e29e1f23bc1b688d10fce22fc329864d1e1e23b4194869d09ee3df2787c8ef06da23443f388bf05aa395c46f89372506239a2efc5df005d3a3e32e8e8e8f833c3c24384890f82033c163839ca1670574078882c85ef09fc17b4ebf8bb2174c75f40178096005a1e7c3a30ea21d5484f83cea14f1014856509b8b32021a847c44701da10140ab91e922da021c01381f5078515ae076840523a115460798635081a123a204c1d50ad6013c2048551272a30dc8744131820a04c2840c0f722b141de0af84fca0d741247d18ff08e730b3408987390b71419e155839c9efb13e430fc2b9276d083630f8f7c83b7076c106505b828a052462d503d859a27ea81dc085092940de336866f14cd409e1668a3aa02f14ec54250138386058a7ecc0e5010d3b8663e8c6b17823b846304fd7a24a06c40d580e3010d08be027822f010d3f36655817b1a5d3df60638f7c90ef052443b43e387c63bb27e3c3d727d527462ff85fd0bf2274263cc18d031631e27d7c1a5032e0e6a68ac47908e6021a1f1c67709a23ebc34c83e31efd0706113814903820c8a64cc32921ca0c2c1818ff897fb2ff464c81871a293ef68ff85129f63031c2a74faf8cee4c3c34c4be3806e00d40188be29f5b29dc51d836d13553ea64a5836d12b925c671181de92df25c428e851b12dd3e5e29793fe9f1706a49d380cc9ed7021404084fc87fb468c1fe8a66853b0a7479d85da9ebf19dc51c481386b6204a7aac1c3038a363a7a2c36d26313cfe29a81cb0392121c69f4f0f8912121c06786a10c6a0e720eec1dd0bb53c2e24f933298db08fc1b6834092d310ac4b447c58a561f14356435183122f820b5c2db02d60d425d7cc6d03162eba5eac18d17a93c1e0418fd89def08d411d83109de70b3481343c1849248221d4c40907520f020b3c08b030a059a778c24727b13bbe06d8ee182fa144276ec237046609c276cc0f91ebd082618682d504113b5607b91809d9f111c1de425f81da097c04ac09523d93b1601880dd0db5344e0a084eb1dde01d2435c35d10d5110e2e585d1088602548ea4ae98a7a197432d48b786c62ba2390c5f32489003610b87210dd602ec005800d2239225e07d84b9024922261b6903a91070e5c118830c90fb19d42c888638cba1a6a35dc3ff08ca489a1fec6010d750a661fe82992606133a42cc40d092900560238015042921560e281c3010d20e629d86711072412241fc5e11f52508241cc499258d202e339869c8ff3166c3ee47a581da123a3cac09302f115362f2854d1e491ca63dd87951ce512c623c872880bf0aac9db405d80ba017c3fc941d10c5017e02e8ec500be215441f846d0962211443e88388e5311cc06744b18cba13bc33b86990d3a16842d18331096211e45ec44b1a48611e401e405f9d8a017c42a410189de3b5202fc05d00be39cc3eb876b1d9d017e42284ef10ca13bc33b90090cba1a7434c85a106620cbc0438037170600c401980ed178204047bc405d90b212c444b805f00ba22da02fd3df1015017644b805d0ed61f247ae92651105017644b852300ba017c93288830bd23d743d287cb0f8613ac3b08dcf0ee2344c75687290a4112c601b80331db2222476e88b71ce61f5c3b584b09dbb3b3c3b587c91eba220c7a5865127ba202a76cc87d08da220a43ececf0ed621f276ac67722113b3e01b803309613b1601a803721e13b0601a803306ba4d7a2a6cef30a9938f62fa84210a2a416c71e4d13806200dc6894ebb807e166c0fa87c11c360cc4350454d806a00dc2a64e3b827e2cf48e38e3a9d730b9c37b4e17841e0844042802d07cd005e00b8e16966b005c59a416f802e05ba70fc0171c3d363e00b8d8e91ff005c47f4ac3802e2b0a4b4c01712d12ad600b8ab49d5f005c93e4ad5802e2b5222ac01708a93a4600b90a69d1f005c75d4e7f802e505a568c01715a139f600b90129cf7005c9e34e79802e3e5a2ddc0170b7537f600b8dfc9c1b005c7064e77802e49da738c01726d9398600b932e9caf005c97b4e55802e4a220f8c01703e138f600b92ba88fb005c23e4e2f802e39fa70ec0172245386e00b8ee09bd7005c7674dcb802e48aa6e4c017244536c600b8ec49aaf005c70d4d3f802e447a5c7c017171d34ee00b90dc99bf005c73d4cdd802e40f2639c0171e7d0ae600b82b898cb005c66e4c4b802e3d125e6c0171799311e00b8ed48f33005c3cc47c1802e1f02164c0170591310e00b8dca987f005c73e4c37802e39e2618c0171b91306e00b8e3c97b3005c717402f802e00ba043c017010d2ed613f8199070a0e2c1c4925b1be222b4185865305ae3fe434d815f046a16942f78bb5235605e25dac01700d603a495690dc971b0fc44f04b8193660db45214b5b89de19dc977910903460ffc3dc4b55894a127c1f64b41802e102c75c4b3d827e048a593c08901aa1b8c0574b238cee504a42bc8572109144607d851083cf08840f3472384321c8a574c2d31ce1094e2f7939c813f027c12949d582a2405a45cc3f1228515be169856e8073100401c4215842a47ba459c4a1268d22c62fd89d4915f0354a0a48ad84fe3f5a455c27f1f8d0c3613f830c862709fc189430f84fe0c3a331c27f0cc5229e0cb9126914b0b141b2926a914709fc7c5489b84fe3bda44ac27f21c50bb616682ec911713e486542018436))) (q (q (ReplayFast.packedGroup 6 0xdf478f8379236e140498d502f83d646e278fc1071e33071c27d4e2d820e3c6471686510c46326c6f24f19820e188c27d85011e32326c97693969e33041c2114caf87ea3b12361c6c10d861944a01429d853a32ba64bcc970d813886083837d09f614041bc91b7038e4c6c0aa94068b1f163c68c4c9b881614bc64d4d339e322ca659491c718d5325e3618653205d218e5e2818718c1120e10f82191a65041e7698107200a0e1c1c186231eca325c78f85d30ce6111493a88632259041e3118ed31eca325c78f8407248a041c1cf816109fa40141bc83730906101c0b084fd065e46bc8d581792241041e3118ed31eca325c78f8107248a40141c0837906e63d942e985c71c423b4c339827510c6009c95680d106f2473445f4863a52a42344314f1f9e3e14bc9214ba3a23a2e8a083c67302aa04cc0158109020e481a922c535248738447544c97992e188c76992389e23101c7da9303256219747885227831606245e04c97a00a325c7b285d11da619cc1c3850b0c96154434d4c97a44e325a91cc52f0915489e2978516992f40147698379244e48e427c8c97117d48e6311848aa467050c09e8c60a4570fe41fa8daea44f40147b285d30b8e0e1413b522582860524648522399ea32a40c08c0ea443174428750e78952439c2b7521183ba196a904cc131a62061c656520795d24a528ffc0d701b62ea28fcc649184a1a6a8f0d1e107313dd61b283691ee92c462e985c704ea2c448d651ef830e2fc28f6cd07185e32e40068cfea3d70b6401751e184ce0e728efc8c91e2f3c5c65451d582f6062467451cd9dc22fac88ec0df22393c5e696817b19e93b8677091cd1e2d47460c081831801473e2fa8276a39b3b840bd91c7830e2f3a8dfc13d0292330a8dcc5f52327092413a4f1f8b8e4f42778cef1210a09d200ac1d100293c6e06c8c629a1b0ca41864d019b4233d40c28c0e996f34b46d0817f19e9140e038806d0a05326e783850299130e3458447239a0a32dc6168cfd1a1a0a0c3914c8584fe0bf434d4c6f84463aaa634c40b09291c16382816897d72f4c6834831906234b25e9cc8b02f633925d8cbd317d62ec40c58c8497a734045e9818d18dd232646488c51186480c4664c63827e00325f5c18703122faa60cc1a323252ffe2fc85fd12152f7e5ff8d0495e72bcc5ef4ba7974e30625ffcbef030e3222228c5c90baa11425e3c24915a92efe1248c309777372c1874bad8cae4e52280c07f00f61402596c2691e3520c64188c6902fa2eea58ec16106651ebe3d78b1d175a2f1c6314af3977e2ffc0c38c9a8f8f2bcc2f087c70d592c462e385d30b9e0bdc13a4b0d9e3e2c4c5968b0d02f62c428b0c5f322611b863708e449fd3235c1ae88f29a2f107493944ff829213fa659c9570af6255213cc5c90bae09e263dc25b04d6176a63bc5cb1fd1106e2e3841a97f72fec63d8c7697f72fec0c58189177531ee9538bda97bf345c63d818d17bd24ae311892a98bb3174659492ba2c224aa137c40107d5097612e826e974f061c5d3518fa37a06ba599c5fb166528a62e592da944f188c5148585144d461e0a18eaaa30705548de51818dc647d28bec5e1221b443432f517b829246fa5dbc033006e00c45db5089a3b242248bd4cb39966316c09f8c709a83084c1078d40931705841198332882f105c4c5857f130d105e2c284169e2315047884c21808a308262ec14318b91c7e09e871f036d359e8ec802d03aa46826b1c08900621b6437180aa9ac335846b183f11acd35861fc83f51ac145ee2a1865a93ef15844fb4c21808e010c6104c1f808a307a8b2c04f0456021a60fc043183d43f611390fc95e72bcc53a4cb3828a050c09d8cb2a2bf2de432d4fd980963f628a5c04f010d451e07d91f8a28b07cc192830aa0f3310483c8bf0a28708c411b830a984f09fc195869e97472e8c61380d517a531760a4813d18b9416e02580e1010d2bce2bf8af29747036c06b8ba29cab0b5416b8dcb1caa0eba808c223202204fc82d51398446051480851278c324b720a3c143028d404680882aea247111c8ce511f828606da883c04f220d447606c80dd17413e467c891c4a2370a1458b510f82a646f2883cdcb005e07541894147828e04ec65a49e3817a1b9c4f14c5f827a052c62f4b6780922d9a87ec3fb22f543c607684949c7703ec71d41ff802207fa874c5f321c719746fa4d599dfa0af42a74d49808a00cc36686f909fa12d43d54883864a220a575c54715d535160d18ff685f309fc17c865a9a8335146a08225042e35226a0cd451a82086c6ac4d458432089c1118d449a97352c10b8d5a852307541484a25940228941b6899aa1bf04ec8bf8bd7a38e0c6a3d7cb1d03161eba5d6c183030a2eb258ecbd716390036141800c90e7115c4394679827e19e286ec21f044634d2865c2d311b907c616981f111b9406e095901283e3194c0f8836b0d813c3e202849498a7194c326869b0b42168c0434c3786520e620f8c1f111d623bc1b688d106d630dc2f7836918a530de477836d11a207c447586130fce0b5416b8657186e406a0f8c8ef1e1e1f9c16a82d70cb207c428b8e7683e323941b688d1219622fc2bc87e705aa0b5c3298e2f02e207c4473885b0af6238c4748e551f4d432e3f382d50bc20db446888bf1c5e1a9442d87cb11c61dfc74892bf11c1) (ReplayFast.packedGroup 6 0x1b94311840b1fea479c5d18eb123521254222842508921414036841d08a645d425a86630002127c22a84c508c64842591c55903de11523aac00513c2188c75891df081646a424a84450a0a05540b0902b23ce45d47fa84b508ca263c9668755240e2c8a372c6e519712c8e59486e517851d56495875493c3477c311840b000a46a424a850502aa058475891e722ea3fd44f083b7888a1124217841d2056114c1db8559259a191c72c8afd88c609721dbc417076e34c24f0c40b092a1124233829d07391d566b88cdb1a6232b406f917a879f145c8ef42ada10202c637c87111cbd00168ef862309e619dc27a80051fea03c491a922f1e9e0e3c222869b084a2bf422a902f010d00261c7869a800b13d433b84f323be12d400284c70012145c40786231fea10bc22280b1174634743d38be118fa34c46838d2f1a4e3484617822508ae1d541e78111230102c600b82130c46471c2298d1d0f4e2f8463e8d311a0e349c69080dd079e0ab4371811101611d5602486d500d21d4c3af8b228d9b397c5bd8712855b01245c640098c4613cc8ef8ff5000a131c33b880f096a0024634848b01a6039c22982ad00031d540008bf11ad235943668c408eab304c6df8db50d9a3162000cbb7245608943aa800102862f046508c1d0d9b22e404486ef0179000600386d900021b343758757017a22e46274755800e328c604875518a2050c6b143b7982632b49fa8c58855b130c33b93030cba2ba434d82f124e6498480a8f108013188c27991df1fea19dc4078445176e10bc00284c709ea00246458bf11ad235946b08143030e036c0249079238e005c229821313c1002633b880f088a2edc26384f50012304c6568dbf1b6a050c0c3804907e24f2c10982ad002e2c5c62c4009889211148718677101e10bc1db8008980b30140c38ca096470e8c84f83d08eab328c0c38c08876f04142618677076e1a54591901505e2075c8dc82dc876f12fc1ce4009976e131c5948009028648946358bc11942328c59187f10746075c3718c7f0eaa0eda004c225098e48ac06f84f5249e48ac6778c091b5e1fc441286e3008e002400387551aa2005c1db82291a71334604b8dd6800b477c33b880f09e6188c25a800519723fd428b84450dcb1e9c0228be118fa34c46838d2102761eac11280dd1b8d00168ef86230a2e112422290e309e63fd433b880f09ea12d400286e5027a01146458bf11ae235943d580db030e0fe437f91cd00f2352416f8d3504360c546a346e589e619dc40784f5096a037c09e842f0c463fd43728c13195a061c94246e581be04f402286231fea11145db842f044a1b946688bc119420fe436a86cd1dae1be4092800b015d334609e80450f56061c37f91f118091b9606f813d0c463fd421784450dca4a145e046e5844a037c09e87ab1a921be41fc87111c8a3012002c80f24662f1465f80db101e188c66d8863044a001438b8e44800b00c43768b6719a6001424586bb08a6471461140058dca00c42178445015a334400291f0a50b06dc8d2c7110e261be476b91a50249321609e81b6901f32148294807901e24244035281929e14744ae445197060ec48548451091549f606b81b89d233a446ec51f98c9e47e281ed03d1489225e0a58896a4f304f409351458bc24afa40ac0431029207e10f881e9d9f0da48a24c5f82ae411a59ac14318bd13a62028ece883f107c2744af18ca20c0a47fcaf111fd07d62d181f49167012c59a4425884a22ca2a6c5e327d90b3e31e82ce814f15340534073881601ca567c247159d228e33488a29c63056c718482581b620926ccc5f91b3139e633e8e789cc309fc73045bb84fe16ea93bc347073949ce34a927189ea04d2935c40b0a09498e0d7927f020a00ba930c3810359493e0248eaaa4974d2c35652458276352291ac40b244303c42495207834a0e728f6c22f0541477e3118de724a2122a857c1a3073941e66b790af20f1473665f903f1915385e2b68e16a38f039c75451ab88020f9a898d1310f5545ee3d586f90e22447a898c6fb1dae4c4a896cd07185e03648f64f89844645ea7b0c3f510e53c6683e930697032e045454e699cca39a45ac4ee39c2606aa716d235037d33ce2e385cd0541234e2f088d291e7367c679817f1a55235e3ca8bfa83eb07d439048d3923e234c47987e511ad05ae0b58ab302351efe01281d90f7d326e0738f888fa734b4607817d19e900e63e9803902b6492a464c40f226216a23e9cf650b9e19cc1818038820f0ca41cf40399f66188c3e98e2d020e3b4c8db8fe70072069c5768c9a820f1f4c7f381070fa623241bc8f611fce460c9a44e2d8fa6055492587d3200a3d9460c92209c43103c77147d39e32041c31187d30896326a3e9cf19020e3ecc076840b1c4209bc23184650fa602dc23684fa9c43102c08380ed1c423ecc7b18e331c5a186c8964e2d8816041c0768e210c46123c21f91ab1e3e38b28d5cf1911923ecc71091dea25b2bb43e980b69e333b4c08386231e32112c91c4f199eca174408390051c420dcc2878e2d8126482c0bc48c98846188c0838ed3119138860838e2106f20df48db9169035d3886a0e8f189193102c29a90a8820f041c7108fe6820f232471681070a2a13ea78fc37306ca3f72464ce2d1e3e041c27d84231f6611b498388c8a23b036c0564f1f820e)) (q (ReplayFast.packedGroup 6 0x2e36238846b019d2dee696818b181d2de6696818919512ce6210842709152ca6803835f141523de1b089ea91b33f9446c835d11ed2c8e076907c95bb40dc3594acb9596037c06b8c3c9597340c06c8c2a93c7035c4f14aad829a43f2547cf07273240ec1994a0d9ff2194c6f849e1880a0ffc1d749dd8c6a0e7a4e2c22d27b1232e33390d50d0d23263378a62913f05cc621488f83de00fa242c427178e217a004c32d001111fe242847f010d22266968dc10a4a371243dc0ff26a91f962f487e490bf17bc74940a184fe127c050416f8bae195c0b78e74901f14747e58b468f8f32ac60881871a5d1e7e67b8c11030232aa3c5cba718591d565f38c81030e33f2293cf7101be38b2190c2c506ea0c841ba85268197039c06542f785ba0bdc8c9474b8c264dea293c247275a184c8f644558c2211a2228c4511a0a03745ed445181be036c5f7443982b64c42151c5d5171e375a002c36508a219dc002864908aa1a6c2d382c10b9e17542eb85430a8213d421c8f33058a005c1518f4f06fe0e7222ac6971d9110e621c886108a9114600285cf1d42001427985271bce1142293c4f3000a322428b836910c21d2c2a1854108aa4dfc29f8001150207ec32486770d36149c780904c8e970cbc06780b518c9149e64486550bae172432486770d360e742bc8acd06d609d43c584d9078e417a188c311159a1a6a002c00510c217c221cc49f27210d1e2f4925e865706bc1a381a88643184c05f901c85df10b48b88a2880130cac0434005800a002428b93368013001474b93df1ea219dc27990f922223ecc95684bf164500161b2836900120014177851727410bbe00280090a2e0bbc33b830309ea13cc00083590af2166c21c83210a4e1d2c3aa847b0f3e271474189dc8f3f0db431f879f15963e1456e479f8bca3a0c92e8a0c8eab166c2d385791b1e227c741887a8e9723f4741891a8a4f2a3c7418aac86431a5c340835909b61aa46b68ca91b0a1f340a282230da20c843a187331ee214b221cc5ef1e2a184c1238f310872363a19fcddf111100261b480050bda3c5423782ef0cee13d4279835900123a049cf93ad090a0cfc34a832f019e46bc01082dd21a10cfe19f84db0a4e28ec4d589f3059a10c43a587370b72396c87c81e1247609d2293c6a90f861f346e786d10a5a149c0d9851d073a0dac7468a5a867f237435487c311aa234470384308013001427a886100110bbe1b283690cee0c0c177833e8d63009435844398bde184c15a433f8a2e23bc98f89fa85df13d400288ef0bde21840048e81273e40f44fd811321f2396c91d92e505dd00262428d8e800b0da40008359000a06cc4fc86a90f9a1c3447581132702063a002c00113f200040f18359000a0e7418b82cd0d521f244758737207100161ac800103c60dac16686a90f86381c9c0833e800300040048359071a0e445cc86230a7e2c2471084db08163fd48ba853d0a7e10e444780048d9b218c65c46918bc23c4a2f8c4f309ea312a2d8c5170a1d0ede06b851085d3178490d865e801300240008623081620ac1c1839105d202040ad84f51bce099c31190ad1056107422484370b6217c41db8467243d17c60d7846716590ba620585050002102c00486771cb2014462540098002102c0aa804d189500068ef80010c9e0ba420585f10c463fd45c1853d0a7e19241ac84db26fe1a445cf8b2515ee0fe436687c700122d8a366cb4b008a2cfc0618b83006e48cc0c38eaa8d23188c2058ff50b9e17547b488b3219a11a42179235164a2d8c3668b3e8be3203c8ba44398a7a14fc311892b26c50ba6311800124b219242e4853f11921a04612840f1e0208bc29e85cf1e822ce484e864f0bae195c2a1854126fe46c4750879f1c1a413413a839d0872030c1bf827d16f22df4782901083270ba469a400d9bde0a041428c388003477c006800102be494c2f886910d2e103c0c9867981e241320c9c677093e422c43090d10a2e10843118195038a05c426c8c53010e154c0c944c59ab632fc86f8c8a832711240c990a087a3327c601818119d5028672a8d7e801b000400692530c46103c04085b1086e3ac2006c0a1001a000434b90af0be10d261d183f107a10bde17b91ac83bb088c6a5400d8be2477c91d91df0a2e000405085f103ba10bc8d884b5001a13120eec697240d00368ef80010d2e17c48d880a10d220d2437280df10c6111421e844918ba19dc34084b5073a0dd472c81a502da05c486881931c2e19e40c38be9001a2ea20c9c46303ba064a1a4c42f00021a5c2f891b1014212d462e839d034a2e8c1a481b68cf3324433c8c828dcb47bc64545f1a3be0f3e87c851686931c4438986f91dae0d248fa91a518450d265e087ab178902861e780010d2219dc20791df0c4617c422486e50b5a4dfc1a480a10ad21d52372d1df0cee000434884490c46428437283490142118c3aacee710bd1b963118dd9214117c600086910dca17c48ef844f11951b96000869124e200042d184f5002e2e8c348840f0b221b943aa86770af227847708349004e2c8e1f38e5893c30d645ff917c8eab19dc7184349a11605e41a490d08dcb00042d184f508e22f6442f44c598fa2f8465c9131185d00163e38d30800300148ef840b22ea188c7fa84b523523ac48f38505092a01b40aa8449088a10944f087551646) (q (ReplayFast.packedGroup 6 0x26c46986191bfe23248008dfe91930af430983290d420e742d285a726f2070c0cd81971fad186646486190f92380a464c8c9040a234c3098dff1e3a19d40278a6313e6380c24c87c91de63a3c53749ab9eaa1a82469c7d11355081653b820506d6234c5578aa50bf619bc0e986b491a70d7c102837511a51ea62f085fb0cbe445c3e587c90f2e1dec1ca457b86da4d9463643958afe1ea425b8684840b37fc53b857b0652309410288d314060e545394a03865e031c1068393195515ee51d857b14ed1a7e24c8fed1c0515ee539857b0af22c822bdc2050136234c34f90d904fe2c841ca8a71284a3bd42bd905514dd1a7e32f87c90c322a945018a3f204e4bca30cca6313e64cfc53843958bf617844648a57222d02fe0e280bf195508165bc820514e629dc2fd88c90bc20ca461291172782295a102cb790c3219d4893809b177a30941598247203a09fc1ca82a1017e1a7c0e1820521352ef65398b79013629dc2fd88c90bc219d4893865f1642445c3e5857914ae1dfc7d390d921da0f7c5d6ce0d1bc52de64698a3b86be28ea469ca731f5a234a5afc3df1c192cee33a865d21dd2c862fd917c952318fc7c249dfa2261aa204dc09b09f50d460c6835093af0dc455949cda2de2d5a48ecc9d1a3205ec674433f86da0cfc6ee48c18932044c925488f9e12341a418c653218d1e2e1af865e872b0d6461283290729026ea0e809a8eab2d7c59d818716411c8e7e68cf688cf19543278c8288a32ef45fe43fda64a377c63641c18dca341a0b7cb791b41026e0e082c503822fbc205816f15f2384427e80cf02aa056c1fe88e5035220c458682970a2e30b42378f8b013618b471a43fd8352457423791ba82df23940b783751ed607045f7840b15f23844067839f06e217bc78a820f06b213f409c91b1034a30641b5868102da05c45c783fd15aa073c1248451084238d4285862d1859114683e84510f161d543918bdf042e0a0c46043fd8bde3c5457c81650a2e141c237826f0c7a223c51d8a910faa24747ab846713ae277c28f83fc923b1794537463d888a177a233cf57139907060b7837106ea0dac5f7863d070e0e0c58481c108ce23946218af11879119e612891c83832be41c1838706d61a040b289e71832239423391b118a637c4185840f02160b54131826504ae07e47a38cdd175a07045decc7917ba06245de4bad85be2eb2233cc2508cd310e97e87ae975b34646b98c49237e035c0df87150e820c8c10c821f1a9a421469b463d82de0dac5f7863d0d2e0e7c1ac891d94e6234e32f87c31b9e29dc4648e648c7b05bc1b8837517de18f457c891d11a6041c82948d391a638bc6f848d391a61ebc75b8cb6923b18f4921816f0702318a31ecbef0c7a0e7c0b08c928c7b05bc1b8816506d60d641b4846794e6119c2f0863d263a40f2233cca114e507060e0835f08cd05be65182c502dd119e5528c4315610ea68c781ac82df32d46518bef24fe102c07990ad019e1074649815502b606bc9a6846508ce32241d4816f1ccd0ea67d683a9123a2eb41854c8999122cb2649c40b09f90ea661288d31b1633146498d89097a0ea265acca317de32d40d581ad02aa04cc07280230566033265acbef1946460c159940899472fbc6518161065e005c655c1ad221e06ba651cbef073932862f08f9b1475327e8c1931a9907195c5c7895e981b300c6af80dd18193206616939f0a2531d62e789b708d131968928eae98c730b46f14c5384fe0c3c626c6530d35310e28f8a9a94af295c28f8a62892312447394c3d852e1432616c64b0ca21a6a606cd5f199e31346ba8c631a9d2fbe2059076977f335c6c28d6d1c7633d250ec5cb0ba2108494b49e589ca2b6a4c2cb35028e31d24c1c2190446351a4a1d1ff01aa30ba48fc403231608ba03dc08300f6124a48dc4e509ba288a2cec59f0b3a021a489c4550b260eb2483c4051f6923f620292928c673cec319862f243d23ce670852519ed0f0e237861123820f0a42cc0f30c6a2162346c6930d1a196a46bc427177e217a44fc0891f21006644480191b8a310c44f817702ea49d44c2802f084e0b642858dff0ca2231c46b8ff92299235e6f89299128522ee12594268033222400c88bb259232dc0e0c1c1123d22ee444801911e6239235fce2f061d13ae25b83f309d50ea60898a1c8383244c28f8906803300640b6817115aa49d40e082d5088207b488392a30619070600c8ad5049249d4444914d038210842fa850b1af219646ff83a903de0f049478273052a388a1d4cc25229a27946ff84210a161944325927523b61a620e0cc2513060f0c4f24019985a49d44448dff0d02235c16f832917de070400c8985084e142c32c90d9075237c468b8f0720fd07063ee8f6f03f216442d08dcb04e200ec35f882a803349d40e084210bea00620e0cd2b1b3e30346c1818b01b6070448d88bb11f9235e4448c3d130a109c28584a7229a235a61ec889184a367a616c8891bfe17bc162934f073e3c54198837f275a184c15a8d8e930b25bc4c24c279dbe418a46bc8d7118d30967f4835f06c2280a5ffc35f0d212fbe3ca810b01fe24766f88dfe91a7234c48e4be786ba1a425edc4dd122d2f1e1738dda95972b2c6818c2b1a1632d46318cfa9787035c1738e4a974f370466b84bb1b752e666f893fd0ca6309a370c0db0dc1) (ReplayFast.packedGroup 6 0xdd405f833b14c2294c2f486ab0f961f243cb876b040a2a2c7fd8a85076a213c53f433b817e0d7c9dc848106ea0c5c19d85e9067e181c28f84130d561f2c3b3845c867f1aac9738a5e86770d7c19d851f14a20cf68258ae686772b149458f871c0502fe30981c727720dd419880bf24fe363c3c442bb857626a415d848114da0db452a82cf14910aee15d833b136a120419e86070a3e0d7c4d285e9232e26ca19ec35f13a6270424c84df0bd2380c4dc924b0f92273c089876b0ef617ac1b7899886770aec4d389b509020d7c4d285e908260c6435589af0f961f243e192c525e6373c19d91a285770aec240833d0fa20cfa1d9c2cd0ed10cfe1af8a530bd2104c1678f850d562e0432087cb0f921f0c3b0876b1c0e4acc428933a867b1f4453042bb89020c641d982bb14a6405c7c242bb86be19bc1b6851f23460cfc3ea8749067a4bc43218f85149a27b41e5832905750ece530835f0c120db470c863f148e0b342f489ef1eae3a1c19481650822144c61685790b363a0c52c43198c1a164c3c442cf86be2a4202ec09b00ba50740e38dd306f24f7416785d10c3a19442808c9f0a250b3e0e38dd306f24f7429b85d10c3a1944054c5150a2605c491881af27d246f202ec3b314da0ecc18c809b07da01745548a3f155601862f0857f0c02435a02eca691666299c394866d0a760d7c2f08f130cbe1f2c3e187610f2e1dfc6e789091d5a3a34300857f0b06160402e82cf0d3e125c24d849d1e962b249ed92df0152090c12080610d96440a394c5e115b615fc3c58601a86e1f2a1f6ca3914ce29a4340805d14aa178433686010a760d7c701911724be1f2c42487610efe0b3c34f84971e9621721d9c09b06320ecc54483ed147e178435287c925e61f2c3bf8aa30e8e40f43c78a968d3f3fb43c543ed87da29822d5cd951b2612e466343ed950a0f2c338853b06be0fb46cb869f06d240f227cc659078112461f68d2302fe062c6dc8ced2476301a1d9c3b3063212440f18a3f146e1ca42bf8912892312441af866f166617844dd835f0cde296c3d48a5e87670c641d98a3f146e147c1e583ed1b790ece18c809b0766297428f860706be0fb4540853b079636e428a8a4f0bd23e1435589b10f961f241ba92df25e60cec6d343ed87da16ac1f58b5513c10ece599835f076639cc3ea86cf0cbd0ece0e385e106be19bc1d9837514b614ec24c933913de0ca41ce82ab05d10ece1af85e11e26269a18cc09b09f229b45348a39113617841af8f130bf61e2c3e587c914d629544d4884b0f1a1d843bf877b06ea0c645248f4b1cae194487643198cce212442285e1257a22149ed8a6527a60ec41d982251fa602a418c89f09137295451c86750bf617841af8f131352212c3c583750f961d843bf90ed1cae2176524943b110a4f4c53283b1113513e627c809a8e8f145442e87472241226e2bc90e88f1f17f42f0943b0c4a4ad455c47479b76371425e845719ae068462a454783f24a3a27cc4f9148a13e42a3837506d626d4544864513f617841ba89b5047e0dac53b827f06be14fc33a8329200221f434d830314fe15e444d82cb0e8d191631d8a8889f3151c1ba836b14e6071c5588837148228dc3c785e10a3e19141ac84f9205a290a27cc27f20023e6408384f918951916520866f0c892ac63378a9b155f1f444d84a9b83a63992539c66f135629cc5208a370f1e17844dd4a738cde4c8433789f914ba26c428f833e92272a1c5528aa08153178420993db086a02a476d45478a8e244c5398a45151229de545866b0f16137c3e4876b0ef63fec87f83b11fa629fa539ca7314822a9451b4a7394e612462488a5c94e70d7c33785e10bf6445c28f8a5f0f16137c3e4876b0ef63fec87f83b11fa62962489c547122629dc5058abb157a0d845394a778a8e244c53b9029150e380c7d192b294ef0d7c2f08a71951629c44fd491394ee2a6c7f28913154b17847e28e7295372a6c8258e72953f1b3c3544a9b93fe2a7c5398aa094ef0d7c2488a5d13de297c539c5e114e3126408984df24951da6089876894c712647794a578f4a4c1a4f9cc4b0739151e24c85469377147c88b491386c20d7c4ff4547838e244c2a3859186d230da2a3c5911356151c5448a4113f229ec33782cd0a721a7a4d5c35f11ed164633a865d1d161644947887d1f323e7c1198d668a8f17f42f0865f0f921f0c39b8dcf1ce640f44fd8a7f1f4a40e42dc8547062e419c736491394c228dc52e88430cde0d7c3e8878b134e1f2448989ef04fe0ca48008f991ef9244e39b82cd1de616e49488a5891a749b494e42b7856e3b0c9da926923763894514409b813650746ff45578c2e155a1fec36d07f92296329869c90df2e3c2e0409b81362392428c18108691e161b88fc1114a0b141b2902107360e5c32981c310a2075c79683328e9705cc3c286551bc518661b5860382e631921d6cd9d199a12e46d1409b9c2a026a103c0c71f621d2a102c2bd0c061eec0fe857919e63bf204dc205013618645588aa510de26ac6ff88d30d521f0c6e78e731536031c213942508de11d477a85170c96196432884a515aa244c1d68207234126ae30c8ab1154a19bc4378205013626ec6ff88d30d521f0c6e78fad2649234e1ac8c2506520b144d581068c33186453b48c98c260af48e146198c320dd44694619840a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeec5118a01144a199c05f43bb8776199c1e08aa911b20ff44ec43c194720d6c2bd89a887772a1c5558be713b50ee61068394876728244cf835f07f90b760b993d484930ecc54341f59c2a4f041ca852327aa059459489fb1fe21f0c7038a45059a4cec4da405f83ea11bc124805f1c2a0b741b0835f14010b769e08e1505ba2884500869113350b7670a93c11fe21f0c70382dd1352178470a8f13147109261ca805f1c2a4f04106c20d04920d841af8996849320fc835899c841b146c33786090d661f54367820d21ae3f92106c66f0a36182482586b283eb0e5402f81f50a464f5421380c5171e05cc0b2847b0c2217bc1628ea30f1211d478a823d0af23d54067839d06d6069422a83c720be21c451f41f580be0e5429193d502e64f040fa820d144228045ff899a841b148c9ea817302ca083442d8fe4841b19bc41f8a0707fa26720fac05f072a07d49e08ff10f86381c1248523041a4f5216ec9d908622aa2124c431135108360b98a3883eb4f041ca852327aa05cc0b2851b0cde0d847f8885b0f86373c70386b30b7e18247e789bc83df19742d083ba832712dc25e8cc880bf3854594805e8147064c6ad405f94da109c1ca805f01460316025805108a9028e291846f03f6145c242405f9c2a03149e0839510d2135c0fa820f09f20e5470a80a3018a135c0fa865d10d2017c0b6842703f6141c10681ef05ba38341dc841f225e01541ea868d10aa0e7c2319394841b385402f8507018a4f041ca80a309ae07d4107865d10d207ec1248bad0782194c1064249884e107c57e912e841b19740b690c5235a11147e840a3818a21a402f8395041a3794051865109ae17cc2aa420d8a960e52062c67500be083430b92dd0a02028e1ca85230a2e453477a80a31112384478c40a38c96071483b857680bf109c9e083950a464f542898651094a017c05185130cb221a426b8c3103ea083c1e040a3818a028a0f7c24903de403202fc5f5084e185c71f92dd049a092402f44f99bca13e456a45018bea05c40b68e3f04922b54706850707be18f226bd03d09ae1f2457044d7895e4bcc51744af8ed641221a0c3410d6512465f98c8d1a1111b62978350868319bc1a0445d8bfa4e12208d1bb062a28a21f6c7cd1f2a16dc36f43d986ca4d3a1cace1500b90dbe0b98cdf1c390cee8a6907d06750d46983912b0fa50d063338a6a867f3464600817d19d10cee9d283510b1d0aee59b8d32856f303c6d0818d1951083630b83d90b324b8a02fce0d1861017602e942300ba017c23b809a80bf017c544805f013601741068a4485530da46258106841b29b49e089b5041a11b4529420d86be1e2c3e481c70bc208341b582a914ee29c2154c7370932164481e89fb25e63e941768a85076a0c5c43e8a7e841b1e2c3e18e07047e0d7c0e381fb0c8a0d044fd816514ee0da46f18329020e310c32883032431017e02e805f14824f04557415386da26c202fc05d041a026c02e8a39038e0aa402f90d7278219bc3e587c90f861e5c3b5877b1b9e1e74732836b170249fc1ca8a3f0a7e185c71e88f7146a3fec49b83b125ad017e33781c70bf6178432f93210f960dac3bf82b71bd24d348de815300be18a215bc65f0f921dec3b5866f26422e0426f92b31ff643fc08983b1147a3f4c4f542a9838e19bc154835921ae1f0c6e78e6506d630dc47b42a98cde071c2fd85e10cbe4c843e5836b0efe0aa40638cab06750aa60e382b7147e0dac4d182a90b2227aa15bc46d084e185c1b581c70bc228d424c859113d64ae429f81131f4a32741da825d251e28f2106c5e106be3c4c04d820d278226a2106c35f038e17ec2f0866f056e4c8432f82bb067e0dac3e58de9269a1dfc8de862901020aac106433f8a7e19bc1af81c70bf61784990865f06d61f2c93f877f057637a4a12816d02e20f7c0178629049e0aac7d842bb86be197c3e4877b0ed619bc99085e11e262e0426f92b31c1643fc0898579135a1f744ca42b7856e071c337835f0bf61784990865f06d61f2c3bf82bb14060cee26b839c85770dac337835f1e2626bc29d8499267216444ca42b78c2e19d496e846d0cde17841af8f130bf64c8432f836b0f961f243bf82b71bd250948768b5e856f1dac30b867525ba19bc4d28499056e136c80084b1132a2cec77989ac856f12642578989022626b42a389948553197c3e587970bf619b42f09117158e1264089924b096e159c14082e883fb19a42fc857f0aca158c0fe83c70551097e3e889d8817f2a6c87b82cd1441017602e940500ba02fc04d42058c2617bc12393b5203a46ec9e48274817f097c24082b7249a0dd405f8359148a28e415e833b0bd20aec28f833d06de1aac55b87cb109e1e5c1028a3e86772a54546851f0679097e24082b7148a28e419d81c7146a17a451b851f07da0d6419f860d0a7e17bc162906f109e0e7c12f881b08a10fb628f833d0d562e04a1687c28677071c51a833b153221b41628ebb154e0dbc1ac8361020e28021b7c5e90d561f2c3b085e686770cec1b585e9038e28dc28f91a30faa1b3c3558319067f28fc1e584908677071c93f87c0857717a455084df137212647ae924b153a1f2408985eb0ed61dec1b789fe856f0aec19d848114920af41ba8a55067e14f442782b6867f0d7c2f486ab0f961d842f38a6486770aec240835f057a) (ReplayFast.packedGroup 6 0x2940c8870f24a91216028839d057a50241eb82c88767354c20f8f1b076502be16280ae83bb218424240af86ea13140d281a30332188c01f869f015e148c394914d18ba2e8c89681c1037e077491b472f89de3bb2394c48116451a7e34f86dfa4761b2e9288b22815f00fc26281a30332069431184b50d96453405746d3800a3bb2057d307161631745d1912d0382218c0ee82b10e621cbc37e8ed722b21eac00580af17811b2e07684c520fa00fc346d23b24a11316162803f0d1a071c0e284c485bb3bf420682dc89ab071c33b80052432135435080511ea9131687c8dd71bb24ddc9cf40a3898a028c64546c58a6e22246ff468d807e1a34723469f8bde1a7a346c6c520a61a3401f46c5807e0e741cf86c51c2600fc6eb82ef04da34ca362c5ef06ea06a426883cf08ee15743f49169004a093433e879b0c1a44d413a469f83b23bc441a82108d23335c6aa8d851ada3c6c62a468d8c0234ca338c3f307ee36ba322ccf102fa302a321c50709a507660ec92fe8c571a0c3154641845a1b1204ac0ed012904a633b812889231a0c8e543fd89222ecc1fe45698cce15a231fc49f09a2134c33e87b88c7b19f488443fd87fa34221ecc28107b118766eb861785462872300ccd122e1051e59a81468be72a7c3c145b79c261eba2ccc13f0c551646643818717d9160e4f7851d13f515ee2ea8a1c8aef134c96084d08adb191c32584d28a03091c28082748ad319b454144d781ce068426b84d08acf039c26b45659fd62c720a3c147130a050462d45558d0647ea2a5c91f0ada1fca2a3c547177205f46334547830e05ec5e54501a03a394c14f420f8422083c012807d019913e61eb8fd889af11941bd44af92e209d220fcba5083e30aa1e0c3c11a21121627a84f3010d107e0c38c1688232d3c5ab43fd97aa31c21f6c06f00da0cca1ecc28518690f560ea87be878332540c38bf8877715a431043b993623fc43e18e07267a29021d9cd0b191e061c5fa4129823e0474829812886f70ffc249435b9b3612ec66543419a8630ea18cc16109f9097e1ff922e83eb184c99440c589f6138428c8dc280bf14649de403f872a00fc0fa805f018909762bf90d71cd64512062d3e3143e0de42919405200a28845878a2280bf07d401f839500be4f8ca0e8b19018908362bc87bd0865031628c837b280a3f945438a2d0d5219ac27083cb0f921dbc72e405f80be0e540fa803f27c628541bc9405200a285c0628a1883eb00fc02f820d03ea09741bc825f280a29a212fc3610bfa45f475e8a670afe29aa12ed41d007d07d61ca941d15b60de4a028ebd15b22b5c4f29114807f07d401f89f083eb00fc02f839504ba27bc0fa8e730fae1f543b586cf06323854354835f1412138412f880e8633385473987d50d9e3f0c55283190d520d641af8a051df6166c1628789088e106a18cce03140d07d602f8395007e27bc28c81f51466138470a8b291e9a1aa20fac39513de07d45058e030f9a1b4428c8df683eb2c64518883303e9097e0c4876284bb017c1ca803f04be0d0428c835b1ce61f643ea87db0ec21b3c368831914220cf442d835f141e09744fe435b8a32284ca078a328683286c1248a18864313843c0425f872a27bc12f8e730fb21f543ed87610d9e1b444f683198bd20c6212fca130bd227bc209883303f60c840fa825f058a17bc5948a0b13423c54356823f1d0a28ba190c9ef072a2c6451843199c0a37540c59068807f017c01f820d14da0e547f887c31b9e295428e860706810b7615e8375073a070c190425d86e2097201fc20d007e017c1ca8ff10f86373c52a851d0c0e0b7418c8adc85c715e48a242dd80be0e5401f8e15041a28e452a868114d23fc43e487371d82181c28e87cd0da21f2c3bf83610bc245149d587c505d20fec0da8225109238ac176420da0d60e5201fca6d1c2a2ca41ca803f0419097e16283750c263b0c9da92692386104201fca4506320b3426e849920921ce43b5876d03c21f241f6803f1e4a19c4580420d841a0e5470a82dd04be0b3458c883915010b761ca820d1c2a2ca412f84dd1632126482487390ed607843e4928f1e4a2c0a12fcb191575083670a805f15460b341ca820d15ca0c6441c8ae2841b385402f8aa3072a0834900425d84960d941ec905126c2509a0fac37104960d941ec82c50f0a509c1cb81c308160cbc8c8405fa846017a062c4e1222902fe333941e80bf07d405f805f08de0312106c4af0f9103169e083950a46109c3a593d5018a05945c78ea3047a083412e8a01144a21c212ec52327aa059412e866714720b341ad8813138617a4369425d95562b243f289da841b05943a593c10cde083412483b2841b146c3378427018a2e3c751823d02ca1d2c9e0820d0493138428d866f0f0108361b08ff10f86373c70386b30c123f3c4df41f5817e11bc1ca8e15165207ec2918ea327aa05944fd823d148a0b3492b8342817f02fc0fa83951c2a08349e0824904be2aa2124d3c10bc228e41af8f131351083628d820d173a430a0fac0bf00be38541ca852305fe13ec5c981f514622bbc1248aba83eb0e5429184fb05fe2ca46ce8a6d165207ec20e82dd03ea1aa488a87c9145e1dac3bd86171ff61cec219825d07620b8c51542dd9d2a178424c924a83eb178446040bf872a148c16e81f500be4f540b293c10772)) (q (ReplayFast.packedGroup 6 0x1de20b8958807f00fc0a9812900ee03841c781c7038a0cbc14c82b7007e03840a981c7038a01dc19782991cb6218430b4299879e06540ee860083830f641a0415380ee03840ae83332426054c070807701d200fc1f6925120fa18720a9c03f01c2071c91d83ce8223199c82c868881c300fc088812901c213bc002816f01c2044401f84ef02520014151803f01c20444277807709e6218406780b50a2d0446070815306a200fc08881c124ca46ea0e0c0e10382054c1a841c180ee00fc08881530d3e163a0a9c0e10a5e044603b856501c301dc01f83d7055e19dc198832f25de013473d84b108fa038487583ff221103862ac803f07ae0abc03b832f25de068c1cd804d0962485c73d81a1025a19dc71c93df01c2398c0e081110d26127c08090d11c2a15e41ac846d1c2e0bdc00685dd02a622c488641539512054c4de411181c201dc2ac8e39038200fc1eb82af06620cbc97781a31cc606840038ba3009a11f433b86810a4612d477f92090cba0a641128bb707720fe40888e29050a49bc20f41119db64d9c088814b19490abe03b85591c72038427c82af0ab20f5c0d0803f09a211941ff80990aba039c0d2854524ca123a2a2c481040914862c88d02855f01dc2db90bb0ab2068c01f812b066608dc1198213010a4e641f683d7105a148c71c80e1096a1064932848f08a62e8c3e381c1001a148415787330ef91066740841889af2ebc0c68bd087af156403b8e3901c24c1c01f855907ae145c04c81a109a2012c26b846510de48c21ebc0770ab238e407093070ab205cc28b8559007e01dc0708e390a8a17b40d183d7071a11b402693df0f8e398c7d68b8d088a160c9b381130a4a32921ebc55900ee03841eb45ed835e18041c08bfa8a8b01dc2ac8e3901c24c1c03b803f273216dc0958333010a08ec11b8545151e17bc2f6454580ee00fc2db812b066608ec11980e10ab2068c11b844508920214096939907da09d48dc85451d0231cc2ef926307ba124a2dbc0770ab238e407081af07020a8a2acc0e11a6603842ac803f00ee384c7bc81ab09a2008c1ba855c8ab301dc0d681a9070216da070c03f01c2156429b40e1807e18848dd868d007e0384348462180ee00fc36f83cf0b1f163c0d646018cee190a2c7c381196d156691d860081c301dc01f8e131c723de40d4801f01c2187227cc38d054512be10d8b6687af38e415143b9980a348216ece13229a414c08f80830c7d09a6134932719c109a60bf818b179d09666878ce702fa2fda0dfd23b054503963d88bd90d4102be8ea818319c101de05781c7037e00fc072914d00ee0e0c93f825909da13c46254259a29a406c0e3838324fe355c350826713e60acc12c826904c20ffc20285591a4a198c24f816d02e235fc25785de80ef071c15180eb00ed0a8e39c858e81cb02bc0e381bf01ca0e0c771854e81cb02bc0e3803f07320dd416e40af837e0afc07281c5007e02bc0ee81bf015e0afc07281c5038614140388e7e815f06fc07282a3032a458c0e280af007e13441eb837a8547039401f81bf0722458c1e7850081cb00fc0df80af0d8a1a4407281a307324784983817302ca0134095850906b200fc9ef851718960a8c1598b2d0e6211ac1ff863d0c41039601f86c50d2205cc0df803f015e1b1438787390b1e0e0c0d780e50d22059415f82b326360ee400084f88e73489c5f0818d18f90f5e80d84d100a20f5c625470f807e06fc362869101d6099c83e844b02dd1b168a6905302520f3c3624555a3fe250c5f0454f84ce34ca2a5cc0b030e32922a3c17f18d513166788c0b030232920dfc4c5037e152c0ca8547195235b46c28cd70446044c86f45478a9605cc0df854b032e05942a3839706b206cc2a7870f08d9153e2a38397037e152c0ca8165038e02bc01f8359038a06cc1dc851700021344028854f06f60f5c1ee8855205e38322a7c16506b21c3a2a5c03f1c8e06fc0e383cf007d151e0df8199038e4dfc01f4501995233d40c18da0898b458c0df446d8a9e14021d9c547166106fe1ce803f096a0ecc29184c5034606948a68c5d0e722e8c23681bf0e221be4093886288db00fc25a80af0766148c1ce84c503460694397914d0e7211b426881c1174631743d38c1f1a5244b4687854b04461554698446d8e7211b41d94739898a00fc1d9869fa4ca2c8a1d9c39f06b20e741ba8371015e00fc9ef84c502ca068c0d286d30d3e0ecc398c00107710ece6ff849f18ba134426986c50c9e19f428b8509247611240e087c70e52176c9fd912d0a4a0ecc431472988c618821dcc3b913f11a7e8a684c5898a0e72348c3cf1e2d13161ba803f05bb0b7469986011e2d0b7601f8e1305ba06a4262905309a619f43f444c5807e384c82984d085bb192c3288655259502be05784c505ba06542f9c2c5073913e6268901309f117b631b86110919135602883ff10a90b7616280af073a00fc1cb84d505ba3cd40e1926a890b00346af8d470512310216ec0af098a00fc268914d202612140e382dd26c2145c2f68391056d17b6057803f09a213148a69013090a071c0cb82dd0a2e081434f869085bb0b142628173015e0e5c1ac84c5007e13448a69013090a065c2f68eed038e06cc9ef82dd0d3e1ca46ff8c0d170217cc182852c8e5300fc05784d1098a45348098485072e0d640d981650e1f) (ReplayFast.packedGroup 6 0x4322387c0732131176e03985da8cb701cc32d403d966e193c192803c8dbf1a8480090e68dab4e6424746d3864a0c9c70d46c5864a0c9c68a46bd8d1a1a92349c3870d411a362f085e9120119a633388ec8cc7435c7ae896a8caf0d8449f4655804e00b42158c308c9f0d8c45643b389be4acc08783b28c930aac7664539882617a496f92c30a72261a1a5c6690afe234c1a545ed8cd217b230ecfd31609110688384408c2f1f4452045ed8bf24daa2ebcdd71bb218fc216807f1f15175604c90be8b9f25b495989668b9b00fc4ac45c9844a3b6a2a7c8e111be50ec47340a7927e25343fe80a712a915362a780ae8a93020483f45458fbe3a3454145438cce1de22a0c61d185114fe333866f12fd14f64ac895d07b2038499045038bf6181c48644678c9a229221dc61721550f8e39786d285ff148c17f43b982f6392a188c10b1ee90b0679f87c0814b02944a142a581aa227a149c52f1d8d09e61b288ba84ef10ec47e426984fa153210ec2d31585085e2b683e283f7052c420416b86e205aa0f1c2e72271060606f8f88802b00d400a4115843e3b62039c5d50caa142c08a81e30caa193c0c0853100e601c44ba90a283c7045410b81e28303045478180730b9a0144027804d0a7e06020f1c0730b9a0144027804d0c9e195429e853f12ea140c5a18899111a2244449857d16d22d820c0cb4321e904560c08115042e19240f1827904d207ec08a821700e60874160827684f306041c88181071a09a40fd821700e609de8a8854314e909a65c2818083c7119c1344181822a06040ab81e283f7045410b80730c9e195427d917508022cdc26c41e3852604520c0c311022a085c03985cf0b9218dc5b18ec7173a2e7c5ca852515e9045610e811503020e4c2a4839104f106060c085d70b92087413b418386be078a0c0c115042e08741888073170600dc32785cf0caa195c2e486490d7a0ee431b818303f62e748af8b3f173e2c945be83f915ee2bd406e8181028a147428d8b51054a2dbc02386d90db61bac37f91c50f562cac4598b4a822b085c2a0821d022a15141eb854904f115160398544822b150413085ed043a2db45b18b3f16fa045459245ed871a15022a2cdff0a872e745b185251729079e0f386d48a830c4410b8eb71bf20ee2188c0731d3e08d410e831087af03cc2058db0877301cc2e785c90c6e24ba10bc3b9058a085c34643b980e61a3410b85c90b9e18dc243884d01020a4e2ea865520fe144a10bc5150a5e173c2ea8655166e454c28989b7160e41fc23493e88187066c7fb4073842e0f5c039801f217a030c32b853d077237c441387e280e70f5c149815f077203c42058087042e172432785d70c9201cc433869a87730f5c1c983b887af085c1eb85410cae150c18682630bae509c584454387ae1504584821720da3f7a2a0c3d70a8614fc89f823705261a5c0b080c30c9e19240798073156a14fc5c587ec8823102c29790ac87af085c1cf83b98652085c2e485d72005085e10b9030800b13bc00242178c9e19241dc82170c9e19241dc869b159a0a4c29785d70b923adc13a43b985262d241c6923b0d2e060e0c183118bae172413a42c1a2d609e20c1cb830762193c32a853d0c9208cc17d90888187198c14980c302be3d3c01f865703060ca46f8864f0c920b0434d8f55003e42f2160c1830526193c32b853d0a7e1924349869a83070a4c0618663000a2fba061c2930186060c16091b108210b060c1865705820c441318d0c8623060c08342c18526414c06141838526030c0ad840b0cc6001427e40c385260b0406183d7030648ec20586630b9e195c6f390a906220c4c18782630f26214a188c0c30a890b0606181830526102c331864f0c922be47b5831916d6085e5c2869a81870a4c331840b000a0c4418c83b904da17b45bb8b830a7e1504a158b8707e213f40aa9157018604e45c1803723f2188c16082171e550c463628755161a173c7b281fb0526198c00285d50c920c4404d84670a3614740258c75110d0c462e78f6503f614fc2a082930cc60014a15840b0c9e175432b864912de11a40258c9b01ce1b7c00483108dbf193c2e48649019e2b3c8a4869a8d8b198c75b4693861a08d475a4217842e1a4a149cf8f05260ca4855469f889603b48b6882c8d23146c28e88868cc7193c32a86570c921a4433186910c9e14f429f86490d321a74753823b02b23dfc2db8e1a8d273eac5b846918baa1954285868d8a5e0a4a331d1b112bd079e38d875303cd087691d8b48830727348b78b4d03062cba10bc21d042e2d92208cb4f08222c4c0c28b4c8c8b0e241a7464380e201ac24a463d820a1e522dbc01f0b6d1886076844b157d187660a818d1741185e0ac8325206918061fd92468bdb099c1dc45cd80e201bc42645b780da04622c8ccf119aa360471d8d6a8b1f04fc0a48cb88b0709fc41845658c8a34a22acc5d30b9a21ea2a3c4450a2d15162e78fdf058a452442944f9849616ca236c9831a95107e1b9865320410fb64ad84e112a10f664ad866712b90f5e8b38b1316ae063459743b9963e2d721a8cb7b1b410936012801d0046093473e40af923a02bc2a38c7c8107020c04283328683112c768433f86c20d7c4a042f789f60062157c07d0102455214cc001007109a607780c882a709a419f412981d24b4a070cfa91269))) (q (q (ReplayFast.packedGroup 6 0x1a62053c515200a0a741b98f651ffa19cc91d8507067e0594053865d15d21ccc588841a853b154434942758d3e203a09cc03d08e611e404bd29b236e3d447d98f6306e6465403b83e91391025699187a080ef4ab432a403d807a120404a8ad10fda01dc01e8095012e04e423b8489090e09d4470860711da19a4162829d0576175c6eb8e7b04660bba15dc48124760aec7ae88de85770c5c16284770f921f0c3bd8dcf0d0e1ad42bc836b083216341198e1a853b0e7c1ce835906d64c5a13ac0cf1a7e48345e4413991de025e01e809515a200fa04ac8bf007a01dc240849f090e025404b863e812b00f403b8477090e48ec2848279255a1d2c1bf82c5073a0e6c7c1831109a215b46bf83e680ef00f403b81390129093648b890326ae243a09cc523072a11dc47788e111da04e44714095807a11dc03b8095118a233c46188cd0273137c28f8dc2812b257401e8477090e122404a843b0b122b7c391409592ba01dc01e848108ee121c2918adf012a19541f283bd12b63db46e18d871a5e36f46d986710c6a012401b88771add025691d895b1eda1f1c31a86310c5a03fc3f987a680ef01dc01e84870912033c35085930129025e59b853e80ef148c1ca803d090211dc2438489019e34fc160920d0d4248641f586350c6218b42cd83c5053a1e0403b85d904f20dfc9d1885704e902562cd8579090211dc16089dd06d60d6447788e1012a245474188fa812b468c3ec87d50f2e1b3c3dd8f25124101de28987e5075e04dc04f855902c500f628a8097007a01dc04a868d0d4a1f0c6e787cb0efe093447786690a061ad41b5868d11d604e4314867d055644241ce83ff0da9093624f910511d6237c4768d9911d1025634686a50f86373c3e5877f04fe025447785030cd21ad40f88d7f027323ac47088ed08ba23a204ac68d0d4a1f0c6e787cb0efe127c882824d0d8a23ac2fd853c80ef025c01e8077012a1a3447586bd0f961dfc9e985791dfe19742a740958d1a2414498891121ae50ec2fe87cb124e1dfc32e86250af23bfa03bc10107fe4bbc24f8479220a378c06784b31e462d6c4f9403d812e0ed424f8139007a01dc16e853f247600fc9f48f390b9a1534268856d09a648241ff91d30cfa123c1f3841700fa00b48ec928c80ef4fa403b923b20fe0da4151407784fe127c71785131afe172c2ec85d108be025415d84d0807b0ed409c8097093e11cc23c8de3247600f419d82dd0e7200fc4ac849f220a15a435487cb0efe00fc6f185e10bf60ba499093d305560dac1ce8365255a0ef47c1856d22c201da01ec49f1bc64414213803d0d8a150c4ac8617096226c22a1c5e10bf6435c3e587c30efe373c29ec6290c921512259c1051e723e0479142f18cee09fc34e82f10ef90ed654480970bc204e486b87cb0ec214f44ae803f0b76294c53084b3243a0ec41da861c8a7f34cc28980ed272514f609c8097093e44145298a8b096736645424139812e04049778fff07fe2cdc01f813927d21e9479c8d32827304e404b44b186ea11cc362934d0256187a01ec47908e61b14169803d06c61fcc18684d103a7118c3c641399ffe00fc08083ff25de127c23c91051bc6033c7918f38812f145409c80970d1a074c35287cb0f921f0c3bf8dcf11d617ec31482ab11c6150c732836b073a0c5c3bd928b11d9074e34688eb0d7a1f2c3e1877f1b9e4f4c2bc86a1096217ec85c86b311c2147c471413991de025e3fe8523072a04e404b84b30bf614fc0e98adf0d6512ce4be8a8709663d6204bd3e90a7a047c04b84b31526251204bd3e9023e15342c48d3301da02dc04b8fbc8b1348ec56f87c68a9b17842bc840d27a61e943d18739153d14f69f483290d42103415441398a460e543fe86df0a7e04e46f1864b0ca216242e6876903a634cc057854d1cca46ec1ac836b06ca4efc29e45898a7e1b144ac85e10bf6198c3e587c30efe373c31486491cc904e629f923b026e04e48a685cd21ae1f1c39c86cd0bf61f2499082e90ef60dac155839d062e256c344854b8972254209cc13708f2148c36281390f8e1b344a884b90a9634a209cc10f20fe03fc4ac81390baa17842fd895b000e198c3e587c90ec21dfc3b593d30c52173c2bc82250b124b3c7bd8f728dbf11e423987fd019e48646f1847308f2033c35085790a460e5409b89590ff61b7c2f093d3067e2a7c3d1480f87021eba3fec523072a25723fdc47308f2033c36f86a108ce40043fd81631dee34523fdd2ad20fe4aac45446df8d421b7c8a681631aae1fce93b839e8fdb0dd415e8204849b241449889331b3224b2039c0730499188603986208fcb01cc85a409580e602522acc0730ab1160e03985828fc701cc98247c580e6235a319c0730c650be603982f8849f01cc12747c180e6271a3dfc07318f51ef60398ea28f5301cc42f47a780e64d523cec073252d0a76039829c8f3701cc785440980e610223c9c0731931110e03984428f1f01cc3fd478d80e64e52065c07301951e160398af08f0701cc423430380e60c0a3c0c073157d1df603990d0826b01cc09a477980e643123b6c07327c11da603992ca8b8301cc2e0476380e64c223aac07321851d4e0398f428e9701cc934474780e62e4239dc073115511860398460851f01cc147473380e6422a179c07305e50bd603982f48e6301cc83a472f80e6) (ReplayFast.packedGroup 6 0x12342298d6f097a0f3445c83a1077a359223cc049042601f4042812116ce1b6c6b883f307e235ac6b293030b3e12520e8c545197e04fc09284bd1add006e042806f00fa020410980471ad2047c1a08ce508f22fc478480db0062012409084951ade15646b882350b3a34d400d83f307e235ac9818d648037036c018814902423bac36d85250dea35ac00d81d08ab3011c0a4804904260fd475544799ada02141e1c12108310d061a0811f1ad2020403e812120fa2fc423c8d0707860fcc1f883f51ad635946b893110b464c0a23ccbf11ade036c65f84bd008e32fc09f821324f21c7c380803f0e8a478a1a0c545008e0c5c0d18f491a0d047e6b680470682341c2a28cbf027e112c5f880311ad20c5c1098081010a04842228d6507e20e8c1e18ce501f611e46b784bd2216114c91085591ad65044182811f05be451a2acc081010a3dac282898f0b4e19dc34d447987e2012410981210db61bfc84881251ad612d47b543c3808e151465f813f0426065c6208d6f01aa205422b82a68683112c5f88031085e35a40248047042602040a480db088a35941f8882519ca41fc64586e5230d011e023808502420f0c1a08d6c8787356c023808502420f0c7fa8d6c878718448a042eb824215ac841861108f105ae6b8812107f20fd46b28d690ad6420c1d283c2808f356c0b58215008e35ba10acbf11a0e1b94447818b233e3572023cd5b02d6341c5f880db046634d401a807d010a020460d8d47008e08ec6b88213042a35ac17583f907ea35946b483a5024208ec1198081010a141434a91f285d7084c6ad807d010a020460d8d47008e08cc69a803502d6341c5f880db1d56341c09e8143197e08be59b8c8a842b052c1fd85251dd507fe09384b91add05ae1198d3501020e3c71383251aba00fc46a82eb191638e4672816b16fd05a638086fb0e8a1c1c18d82df007e05a20e8c7831915045e04081211e9e020404280f1045e351c2a28cbf03a203ec07b8ce51916065c0cc81171882357c16f81fe83a3151465f8081010a03c41178d47046a34d40e88031027e084c02281230e021bec3928745042a207c18d827d19160b7c1728117023635746728023070a022c6af86c905120e8c620855d1ad11516090804d02a2151407889d50aa2021c2ac8d6d0ad30f3c7b545598aa235b40909411088a12344838de28aa3102c20294108a9f0b7c01f454d846a35c22a2c0fd2179150e26484c305e914fe06b8c2724f914f60ca8e468a731c2c05e44e9881a08ba090cd6d024214bc6b54121824232fc02684db0a66029a195c105032a3f52090c523024213a46838d6d0a5e35bc6b584b90a72029c025801d078245c44028bf100ba062c1958d5c8a7313a46b6852f1ad635bc25c80a707821faa290c7110df245fa274c5331ad9134e4f48bf0897f035c258c0171881128e1fc8d70890f04f40a18cbf1fee322a23cc0ed088e1e0221dce331e761d2a20cd1711fea0d042f78072882f30445f085251815072e0e581c9010d0406277867702023bfc3258ee90d42121c24480ce820313bc2c985a5082e106408092ef0f7211e4082843a88f313bc23b85a50b4e164c29b8deb0d4510ee7ea80a68833105c2d3859308ee2f2470d441789de21921f4c75916e50dde03281b8858337cc8cd4193881e4ff4043414f8c3623e46f2409787ca0e1c1bc838b012e3ccc769895907d210642f88038812f3ecc1f2838707060de41b9838b029e025c0c9867b266a254c24f838b07ce13b425f80771629064e4a983e7007210ea0a7c3e5070e0e0c1bc838b029e025e30d929b084e0b0423480f307fe025a0a7c5231f660de40a783770cf643cc03d819286ef148c417838712b63db44a88519129d053e0a7827f0a4613ec1bc8fb3055643cc750849f0eda256471085c70bee39346fa8cb31cd9053e1bb8379029e105a239c94f04ba255a0a7cfb30556053c21dc2c512b1053e4e882e906ba053a20cc82f0d41105e1bc837312950fa61f384ef00710f9e053853685df08ac17743e586f21ffa1e2c6770e8e3bb21e0c04d1e510ed601c8ffc876709fc3cd435b8cee1df219dc49f12d2375a0ffc13f23120a2439e86f90e3a07fc59e431d827e47dc18e4311858a0e5a177d08504110b7625d84b91af50b3e27684f105910b061cc89e7073d0aee087864e853b23bc13ac8dd06da2342108c52f014d06fe89e830e8327128c1ff92151e7a4c32054c1bf015d029e01e80a7280a00f4053837d06f24f749ef8dd3236e19442e880a8828f026491840a7814e22fa09cc5ab03260d6a053c515027200f47d98f63014e051c99a8655042209d4244860f1c821e041b5893512a20a7426f856484eb256449a89d1129e252c13a878b047e03b42bd87a509d21f2c3e18513081a192c02a8539129909d64a8894b0f161f243b583b312b508461b98c96828f00f405381391ec614547d9923b0a123c7c13a848721e6183c72083eb026e254449a836b0d6208440b28f53053a051c16085db0ab20aec0b142c18bba3d5c4a54147890e41fc164814705771b4c1c0833f09be0f020a3c1470c46148c26f8acb1982149c290429d92ee258c167896c84eb3c7c7d993e91e722c6c4ac8951129e252c3c587cb0f2e256c9d88956814f04e401e85151e6619cc7b28ffd200a4fa42e8811f014e144c325921904ea)) (q (ReplayFast.packedGroup 6 0x2dd43c180231a6a356c03f83ef080e103c05b8035043e35946b8842f03cd01e60218d6b0242047c0b0926b023e048c65f80fb008a010c6b5816101f204c400d848702421a5c6b8816b033e0c6425a81250dfe01e469a823320b64f9c6204123808635ac00d813502f5047e0218d6b0036048c65f8ff702f6322c08f80051fcd048e0988510823f356c0988d5d05ce0ee207cc0431ad6006c0908bf101f2056c7fb8cbf033e047c27e40f99916006c243813103a232fc8cc80f90dfa048a0e8c0431ad606cc00d812102aa05ec09a819f09fa00141cf419f8086102c6b5417b808635ac0aa812124d504d60aa8695026905a60458708823f03ec00d8487096a047c092413182ca010c6b5801b0242036c06b8bf11882102c79d81310a1d047e37c811e826310ec7fa411f8e223912051d0c120c5010e0d9801b1ade010c25a84b9197e1c640518beb0dca04c43f9863c8147006c6b785250242231a021cd6f0a4a048400d8043118d026638186f90e9e1c441bb8b72808704846b78525003625e426d809900860f146ff40439ada06cc02140999ada06cc00d8ff7008702e45f5401b8242011c68380431882028c65f8045027a006c6b5811f17e200c406d816919ca02646b68d6f0a4a12e40bd86bb0ace1574224843d088a184c6b285db07ee0a6c0fd8b73042a1ddc23686da82f7006c6b580a31ade011c68385250242134404d4169808631040238d07023e2fc406d81691dae006c6b580a3197e04f409080fb02fa1fc421786bb1ad212ac848411f8086047c62041698df6006c6b580471a0e028c65f813d03fd006e0238d07014632fc0218c410036005c0ad81611916356c07b917f0e021bec37c87450de21c4440f82451cbe34d46ae826d17e1047e04891711ad9028e11780471a0e043c05180db17e20baca0880471a0e006c0aa84be8147028c0218c41034233940238d0702f6447a051c0471a0e050c0878043188235bc0d08ce502421c543ba80a31ad6504429283051ada13ac6b491d3085e113c8ad8bf08147010c620801b02aa005a021c04701463394021811f197e068c1cd411f9ade010c0238d070146339408f8d6d2362322c06b801b024203dc0b48161033e141434a86970d1e35c47b08d69245235941fc92450442086c69a8d4703aa476428382f2833f0fbc20088731ad1010e0cf84b5008e341c0518ce5023e46c4645804301ae35bc0e8917b197d074608f819f000a12d40518ce5008e341c8d88c8b0086035c0908155098e4c446b48d6508ae0fc44108717223d067e6b781210136028c672811f008e341c6b691b11916010c91d8bf1033e114c22b85190a3a35a448c8fb304dd067e044814313c505a66ae8043008e341c06b8bc71ab5059e25587aa823f35bc0238d07008635ac0a5852524fa1c4c76b80a319ca35b406b923b09a5010e0518ce5008632fc0238d071ada2cdc05c4043808e35b40518ce50086356c91d82148087011c683813d007e0b7c6b680a319ca035c021811f236235ac91d8bf1031635741838d3521ba50c484b8bab07e635949148d68823f028c67280471a0e35b405cd23b0dc9028e05c804702ca06a459b80471a0e322c0b28beb01ae447c645804702ca2fac07c808f0e09019609e9064808f35bc00d80471ad6057c25880471ad6151465f812100ca12d425e8d69080241da032c0471ad6102c00d885500ca151405c81b1197e339407d80511ad2115c05186ff03a20e246ad40a38dda1d6c8e288b917e20bac6b240658332357c0cb8c41008e35ac0af801b01e2102c8a580871a8e0a7c1448816808f151465f84b9008e339407d80750df61c1c03283891abe06c41c78d5d1ada0ce40b3917317e101966ad8545197e011c67280f10972070c07d80750dfe1d6c26d801b00ca35741cb8d6d033e3104051840507fe35946b4811788ae22e2051c121010e10641e087eb030a2fc2032c545197e011c0e18ce501f6006c1c28fd7092210346b840478a8a32fc0cb8c41008e018c033806502ae05746458d5b08da21cc11390dd1ad235c40ea91dc808f151465f84b9008e356c0ae8065a4b606646af81971882151465f84b909b6006c0788551010e452c1e08d47053e0a2440c40478a8a32fc09083050b31006e1098047062e006c6b5814d022e01942a28cbf1ade12e4051862b0a990196032935d008d019608b8c8b008e006c6b5814d00ca33940cc81a3034a341c65f8d6f1ada310425c852501ae420437c923b0e221b940dc411780ca1524672401b81020214090850500ca339402391b11916006c65f80f704261a0408b401b80ca339400d810500a5045e65f813f2391019608b8065089635b208bc065085e05940238bf1022e341c4478149247a1fc208bcbf10116011c1098545197e04fc07d8169167901960b2801b008e084c03e80850242047c0038c41022e341c0a480d7091a0d042298bf1111e47146b780310a7e1bac37485250db235b46b5878300c9045e08f8c41000e006c03e80850242045c5f88341a1e23b442318780822f011c2a28cbf027e01f4090801b0426021401880d5091a114c8e991c51aca1bac08b84a30db1047e00d81210d7501969148c8b23ca359200dc08500362fc41e18d6c80370d046728031008e35a400d8d070a8a32fc07d81d10dfe1d6c09f811f00fa0214090847900ca) (q (ReplayFast.packedGroup 6 0x3442a42a9801a0aa2050c00d0141002600680088033003400c4309801a11fa178c00d17750bae00685de85d3003479f42dd801a3d5204fc00d013d0b3e0068b408593003421442c1801a220215cc00d1c3d0a6e0068d8e843b003410e4289801a25a2143c00d15a909b60068e90848b00345684221801a16ea10dc00d1bf907fe0068e0c83f7003473b41d1801a39c20e6c00d1cc106460068e56826f003423e411b801a386a067c00d1b91021e0068d5680e3003469d406f801a3732036c00d057101ae0068c4a80a300345e6404f801a311a026c00d0f31012e00682c8808f003461f402f801a00ba020c00d010d008600680ce803f178435287cb0efe17e49c2401d8bc23d44769929b1f66254409b895b12ae44543528ac10f961e5c2f6400d8ffe003400e802122490036006806b00e2124c00f8047008222d443a800d10121f9c02894250441010600f88370fce0d7c00f800d00d601c4249804700da178403787e7007e0b7c321841d003a014402780410096013432f87cb0f9a1dfc368870d02360594234927f048a17dc0d9826104360ba4312818f032214b40ff803301ba07ec5568823113a0ca416e82811979046e00e912480df01ac038800d09260144a12406d801a01ac0388493003e011c00e87e700da013c025806f101a20042f085fb06be3c4c17489730fed011e028804b1391007e1b2800d00d601c4249801d008e1f9c00f80a8808f1f9c036806b00a2012c0e6803f247e3ee200fc01d00da007c7e0811a803b00340358071003a011c249864303a21ffa054c0a902dd074600681d1083a01449f5816506d605cc122821b801a1f9c10d88b510ea08863e8881c84371f9c13081ff10f2208c2f08f5683ff1f9c42d886d0fa22062010c523001a1f9c035807102e60082023c523001a1f9c03580710ffe0dc4010c05d0782499424f852f1bca123a00ec287001a014400e804b00e20084910922f083a0e2c1c28469259245c420d4021850e1f9c028804d0a4614d429984d1072a011a006c00d00421f9c2918101072a088429a8533008f07fc4024021804209b4023800d08ee200c11088050846086a023c00d04420144026853509a1008600681c7044100363f3806d00d608840e6803f06d201b40358221039a013c025802107260e2414f800d008d008603687e700d608840e6804f00960134188836b07160dc40108047106e0d7c8218ccd1e363532110c28900a2012c11042898fce01ac028804d05120a6c16082cf24ca13442db8f9710510b3e14d852305120a1c3f3801f003a0e5413c817885830a6c291826d0fce0b041ca8802858309b4143829b00a2127c02684d91086181c3329265058205cc3ff42c18fce007c00e8179106e49fc1af836b068e20f214dc28904da1f9c2db82450f8e1a441304289851212048b64289a2da0a24928826115f22222144d23b050d09b61368868850f1ffc026804b035109be1b4803e84db0f9472042618136254a122c06d00a2013403888610a0a1342117c87f007d088691f87bc8437014402682159b862b046de41ff80a201345d34079827e01e20fdc30509ba2262085c10b23d605e20f3c7dd1479075613f8dcb0cb50746025805115da190a0cfc30517b5061e287850d0ba223e2039c5ef00e61f120bdc5fd1e1905ae2f486070a3a3d743e587c30ec21d9c6e78e051e1a393c3598b17050e18e4305413592363702098c8db007e251a094c2cf273e14bc72d412387fe42a2090c00505e1047e3f187a681730d8c1698d0c816f15e426d942880b303f42a18132801b003440b4021804201ac00e80b708963152010c059185e2ea4036801f0042046c60e81870fcd00865d48059014a30bc0108c45009a308c16f80b905fa307407b81871bb502e602c8c2f175231240c587e680b32ea40108c45003e016460e8f7906020bf41c9827080b30084622804f071e0e4c1c48c4900360a7c0c6800d0fc1008601085b7183a0134611811f009e1eac09f8c3904322f5a010c06d003e0b7c05c8c33004209b462482e700b1008616f8021017230cc08f804f009a30e410c8c23027e01446288007175200c40908c1d0f560b9c37f8c4904c2006c06e8ec516ce0fc462c91b5189d02e616f80b882430b7c9b8411f809a308c0288c51097a315a05cc06d003e0c2203cc21916a5010e25a84fa8037010c683801b024201e4645807f82ae3d3a03cc0431a0e048400d80791ad6151465f807f1aba02e45f8818d118e09c408f82e71ab64b4c713838901a6038c62080890582351c0ea8640823f043c45e903f141a138446640b980fe357400d80431a0e048403c8d6b0a8a32fc0948d5b05ce03dc182831c80ff010c6838545197e03dc1c78d5b167a1c043a2881f1a6a09b40218d07071e0e142a28cbf01ee356c59e87010e8a207c69a8bf1017201fc62040b98086341c2a28cbf01ee356c6af8b3d0dfe1bb404480d5058222bc6a3827d210901fe00d80431a0e04842a28e9900f235ac65f80cb08ca35bc268854a80f3010c683801b024219e2021c07919ca010c6b5801b00fe3b9c65f407f808635ac03c8ce52362322c05c8bf101b601fc07cc521223d02e66b680792476339203fc07919ca010c6b58d6d236202e203cc0431ad6006c24381b302420594098807902fe223c5e9873120a6357485b8007060e) (ReplayFast.packedGroup 6 0x4c68c814b09b6003c00b8da3037a37fc89e93151b4200d46cb83f3096e13ac3b88757079a0e8402b40359f3e39446e8907b2276155a007c0131a32368c05d80351b3a14940078d97099a132c02481bd262a384c53a80fd04fe0bd434e40499b46004c68c80351b3a149405d8049088e11141a888e48093003c8e98d96801f004c68c80351b3a052c6d18525017612d400b83f316e61dc43b987571dae22e41e68d910742003c20283bd1a3210bc223844518020d4488e4035898e365c26184c902aa02ec25a80131a3200d405e8da10816141407a812f00920fc42a38d9080931a0402481550026346402c8da50d2e021c6b9801b044631bc2a784fe80b3102c0248155002634640348d7300b20d1c64e80a9003608948c340698af20c5c034869b04fe00fa097c0db091e3002034c2270092005c0098d1900d231bc3af8d5d07a603cc8b285611a9903d605d8da109863b9c14b4035806600d417c8c9c81bf14bc6d040bd82aa004c68c8149028635cc02c8c9c802f005c05dc0130422368200bc0170176026c00b80131a32368c2928d9d0816055427e40bb966e004c051c0a9117d005e0098d191b46005c0518d9d0a4a254a051c01708a6368c2638d9708ae312420580ca802f004c68c8da3002e14946d08d9d098612ac62481a1052d005e09580131a322cdc64e81430066114c0de8a750176131c2558d971892068405780a301ce005c8e381b904260a6c38b8b671b4902ee33b8453262a368405d85531c9a37447db40bb899e128402b40a381be036c06b8d5d180231248dd9169087e113414740138146004c07880bd01ea02ec0cd812d217a008a05dc0bd017503d607a8e470145041620c91d081eb02f407889d4817b1224299937d0147028c82240bb82a23d3a051c013033644f46d08465009f03c4011d31504ee10142228f0f091a474c22a40138026071c7f380130a6214f47fb8fd5002614c4082850100f9004e0a88023002604b47a74013881637ac1958ce90046132426384b502a2368c097819b033a31246c684ab002642f464e40139892023c078840b1b2e043c027801b050a036405d80130dd60fd43798da50682064c11a8d73007e463469b404f9b2e08dc160914322ca013c89b8da51a9a3c844fb4013806631240478213009202f405186eb00261b640a28d73047608dc1168da5038208046a6402382a204cc7f3903319d2008c600808b01fa32748e880f51b46066c62480d5094512ae6d1845308ae2b4c6cb44a391ca238c28c853880470424011903322e21432244c32b19d100ae6b9821f005634da17ccd3705f2384a232c5331b410ac60788495237630042328d971b4612f402280fb024a1bfc2518d7308a611946cb8da3097a03ec09286ff0eb622e46c887010e6a188c8dd82b110b236941fa83cd07421222158cc010036037411182b089470d040268da500360894657448f81be035c6ae8c49237617d421f825b08c20a3c8b444099a3235cc0a480330db21c540aa8c85199900ae6b982190446089c6a68d5d1b4a1024015908c891310141de4281845a3534042804d00363f841c48325007e363414088d119e64f0a114cc9d1e420c2c7f0803f207d01e60278233046a08a400d8d731b4a35341fc807901ba112c600448785ae0c3223fc3f307ee365c1d28d9088b70c949f9830c889f103423880408763188c850404f8462013a150c40b0a6a41da126d09121620932139cafb09f9093625d834883e7102c84341d98a624132051c4570145061e03682470bea473c13980b503e6010205fd3df0072113a02ac48711c2061c02a9419017e37fc33385fd085e1f7c73988bf08da238c1b5807d038e029c13a8e5b1c8e0a1c59182470566172c2e881d9054101560c38623090e238420985fd0bc610bc1268f5d287611fc24587cb0f8624942bc87610ece1dfc6e7921d086a18a41d8807d0bfa01542da83c708b6446c3348e64817f147405f4187830e23ba243c18711c2121c2f18f5d287611fc3e589270af21d8432e921d07620152243d419117e23843118e7311c61164217848a88b3071c03e83c287cb19dc2fe876708b20f1c8844187830e10bc28b83e5117d11fe2f1868b1eb9061e470842f1eba1f2c3b088850762188c0c3933727d200e483f932a88fb122c91c843a88f3071c45f446d8c321ad2227c1c707ca14da21ec371117d10ee29980a685770c5c15d442989c214647ce441d8a6208420bbc177019d01c60598070833f067c6ff4111860a0442200ca2702610f9e206878887cb071c9ef8039014d0f5e1a08e8080fb01f4094ce15117d01f603e926511bd01f603e8fb311de3d743e18dcf0f921dec27788ed025201f421b850309e213b426d86670d121ad418b88bf04ea01b49db412980fa0f5c2cb812887af13c42768489008101f61eb84f1025201f42cf811a80fb0f5c09484ef229e01f411a852f093e499427884ed0096391c285907d14510f5e1eb84ef11d90f5e47588e909b644521e2c155059d042e30486b8801b003408541d5801a0752039c00d00e504a60068128832700340c943c3801a0f9a0e5c00d03950f0600688b68677003419d43b9801a1b4a1bbc00d0d8901de0068076807b003401e40a7801a029a108c00d04210dbe00686be868f00341eb4341801a42ca17bc00d05ed0c76006836e8623))))) (q (q (q (ReplayFast.packedGroup 6 0x7203cc60f0f1101d60d08f6680d314bc21d4067872e00341cc404b83ba0392007c1490a4d00361c580691d7a0e440078393001a508c7ee804b007e09fc03382c500ae0d7c51f8a3704ba2902025c38b00d2003488888e31d7a0e4c02588e9284623841e5827f00ce23b415582b3058a234447585e10695012e034838b07223f7403c400d80d20e441c58fdd01de0034064806907220e4c1c5804b061e194c360404b8722012c007406980ea01a445f4079815a003a03ac0690722003c02c806901de00340648391001e0e4c456865680d301a401f807507163f0203ac069007e0e44007800d072628ec15982c506be2914007827f05560d7c4d18a410c1201e402b8075061a3dbc0f08a3d275215e442d8f5f0d3501e6736893b0af2079a034c1c307260e2c4778e1505660afc13a8087059e01e403488ec815b23741ae88d4812332a41738d8481170d7c4d14079810e0b3c35040678ce6019c405407588ce1934329806785821a6a006c1c9038e0e4407783930716003415f805101ca1a84233904517b24084033813912a1019e02c88be801b14cc1c586c307160e440e382c50a6649d40338fc91bf6095400640678566071c03340699aea36a43418dac80cf03844ae83d91536256202dc27f0e5e0dba02cc35f1295015e1af8a42809f015446f404d89ee1684350404b867e22fa024d04b2649005e00b802ba3fa46ea00bccf524461f4c6078185002e00ac16f82fd01860e445df402b807e00aa01bc677000a1a72019c50d0ca21cba015c0e325923cdc902402788c245a2011c02b001e04bc68c40138c5e1e0421f87be801f00ac00780d3004e004c6d085330045003e01580d3004e004c00780911b42475c98a400f804e003c6668013193a04ec60083ad0066065c67491d102d100ce0158c0101ba35740138d9d0026003c6668c9d075a11941c98d7300c604ec74c863301960e2c2b391b709a218ac4c08b2112f900ae01580370a46009c6ce80131b46149468c804f1b4100ae0138d9d006e368c07385251a32003c1d68ccd0026327407b813b0066011403a86ff00921b6c98a84050055012601384e31b3900ae109802b02ba010201bc027001e0eb401b8049004e36740078ccd0026327407b8da11a2610ec1824049804e36740078ccd0026327407b813b00ce0fdc1fd847f1b22369405483411ae60494380874500923c84273831e809346748918445056d00de0138d9d001e33340098c9d006e365c02486fd212501260098c9d001e333409d8715009206e468c40499b4214cc4724037804e004c6d092292629009e06f8da10816009c01b8d1902be03c42b48040806f102c0138037025e33a40078ccd1b421064600808b0026327409d8e49161602b201bcce9002632740828500804f01246c88547006e009c9288de7234d012602485171b41012601384b5006e102c078815f0082003c6668013193a03dc019925100f20a041144037804e12d468c8037180248ec6d04037801e333400982ad1939009e0098027081602a40af90a301e23d3c0208021033200fc8a18396804f0a846d0923b1802368c0138d972452364491d8c011a32036c2058013193a003c66681f309f60c643408d73006e369444581812082109c231801b0f1a3c8201bcd73002632740078ccd008a0fe41138408804f34640078ccd0026327407b84bd01624562009c0130092005e0078ccd01f6004c00b80270542003c66680571b39009e0138d9d0026005c15040278dfe1d6c3808745001e333407d801301e2005c0ab84db0282009c62480371b4214cc02583ad0136238c01f82df009a01041098325063635ca026c27f09b6003c1d68da31b22005c666840d07fe36946cb8491049a01a445c8d730abe3534229851d0602083c69b855b06fa2baa01bcda1080a004c078800f199a14cc22282b10919009e0078ccd01f6004c0788157011e00dc02d80d501b230046ae8087009a3644202844723d2010415780270fba0efa026c01302ae021c6d287010e8a1bec0078ccd00b235340348d9707fe01349248d7280d315841264059802603c40ab800f199a01148b2822b07fe365c1d1824d0d92157c0e7820b052a0a34387878e806f023c0078ccd02821bfc37686fb01f6004c0788157008a2e6c13e80591aba021c6d291851a6e08c4020840507fe36446cb80370746093425786c90abe35340e7820a80b3003c66681410dda004c0788157008a41cc6a684e91b4a0fec112918517561d7469b8d91211e300202bc3ad00e9005e009925b002d012e2998f4e802f015c6c880171b3a0fdc0078ccd028212d40098ce901f601d4381874f009611945b9404b896a005c6ce800f199a33a407d80750dfe134402b8d9107ee05040098157008a148c6d08f4f07fe0c4420c821318023b143ae8d5d1892012c2b340178026496c00b84ed1b4242f40818296802f005c00940578026015c20380179b42055c298801680af003c26883a500ae3682024d25b19d1004e68c8da30026148c2928d9d006b102c3c1401784e60c0a009c01712a6004c0de8a75013619dc181401781be004e1e1800f075a36746668d19027a254c04d84d11b420ffc91484191b2230041fb80db07d1003e00780131a32368c00b85251b4236740aa81f2802f003c00b8d9d02aa324c00b80df1b39005e00984db0786) (ReplayFast.packedGroup 6 0x124a045c00109f50126024808b00ce066472380490116019c0e38199079d022e0518049001a070c0e28389019e022c01f87270205022e0118fc10b5e04cc242808b020504ce32090850285033e0e380cf009200347d783ce819f01240068faf1c8d028e0e380a303324dfa051c04900ce0ca401f80ca809300341c7810907c609bc0e388e5070a4444067813306b223bc334851d11c2028c02488d0826723948888e15053a04cc28e80a311c104ce88888ee819f00341c7810904de071c47283852222006c25a81b319b2361c0678fbb11dd04260ca81c703864dfc0998109187905162c181be82870f54138409f92aa027c70a8a3c813f027c4734141807e046e1b48022814709b47d8824e811b028c0618a7f0a3619bc046832114f90236473808d147a027e1af802304de2552046c09f14f6239c162811b06b20d844fa808d020d046e473802306c6046a061c09f14f650144aa40a392aa12d4051409f818629bc04f8a7f12aa4f7c532801d14b2146401c8379200a370c2708a7c826b00e41e140c3813e29fc05f8954813f04d44aa809f0f86435a04fc8e7018609fc6e787871c0e027c1b5814314de050453e86770bc20f0451e90db06be0db43e587cd135a0d6c19d86d105960b540b2834304da170c52c851d2756136c1f24141813e0dac2fd8667168e29642368141147a0db44d641439b9e027c1b587650f0e239c061900914fa385493285e1147a292c1b68f5d135a1f2c0a087610efe296422e826914f1050616481fd14f104d6473811b807e2552061ca65072a00fca1087d50d9e178486d887f1479028e70a805d11cd027e2fd87df268a3a3435a8a7d14f219bc532843714b2147453784ef044200fc473408190fe0b4c040830f014600341c483d71c85020604f808120fe086a04fc09f02ae046c7a7409f81860f0c1698e9b026a027c061801922e209e209dc327064a010204fc2d306e643ec2c38ff300ce220c89486510bb20c9c02089e1013d04d61258e4306e204d4125813b01e20b4c1aa907f014504ee169824b06aa04ec192845b24b622b209dc13505a6092c1aa8e4306e23ce4061804102730ffc268413788b6046a053c0a71cb504d6193864f02ae49ea061c2d3018637c416980c3061e058418982330571030e0ad80c305720b4c09a906108b5030e09a9061018504d61b881731fe504be0ad8018824b013c47540e981d21e72082c479071e008c0828fe1064a3854056411186ba2372082c8bf0d0205741998479071e0e2400688e5062e041408880230b5e4a0c9e08faf11c205ac303851d11be36ac67b88cb0bea0ce42bc8efd11ea161447541118d0211e40ae800d0666041418b88d104ea182408841058712275c1288fb9114e23444e2848482070a7c24288d081ef00fc46a407b8c4601ea067c2230b3102461c7803f0122032602c802281230e3c006808d811a092c0238091019203a48d99361019e44cc7e08067171207bc01040cf811a092c0238091019203a41c492190af648ec28540c986a60d541c484668123086c04680e9049646cc048808103d603247379046819302349b080e90af6033c7a54091811a03a412591b301924d84033837124b6193c02380f71d3237fc011841924a2024409a40f7839204da064c15d071208cc7e08332808f0234074824b008e03241c490511f82262c8d940c980ce0dc407b404782be0234074824b01920d3c1aa83712366411c0ec805124ea07ac02340c985b20b6c32c81fb011a03a41258e6f03b10236092808d0192092c8e78c7704e20c7410d912b020a142c08180cf09ee07ac0e58bfb117d041610d8125011a03241259343239e438413893030a0e0414298839f1dba1a3c84a869521110416125827118ee473c081408d819204bc350827121c2092c04681d70c89023609780c90d4209c4870824b239e4d0c08280c90272075c1258355069e02341e1848b042e006209cc24b239e029c28b412fa1c209c411a840d04964d0c2d68105239e04bc0e5922e825f0f0c2458517086e0062092c0c9020e4a84064925b241d047e12f84690915032612581250ca60d547bb811f073e229c3289343239e31dc20d812f08d2032412f412f84964d0c8e78c7708fa142a092c12f09f20492097cc77254209c40f6873b019f3804067850724e9049608f88ad04964d0c092803f12b2047c456827121c2106c1259343062a0b44097840106c2008a097c11f115a09c4870841b04964d0c18a82d10b52008c609818d1959049645f837100cd04864958929150d047e13890e10496075c1a783550f220e241b882a3117d041620d83731d3a3f22081c21b02ea380428b92750a1600bc325865103da1da415b831d117d03de07890ce81eb025c72040ef8a12047a065c0ef0cee0cec09080ca81df4f7c47784591c2a00fc47288dd007e23541ae86a90f86373c703843111a24f04470851d02d63ab446f8e3711d103962b9899281c700348e740df865e0cc408d40dd835a22fa06cc0a7082e254a06ac5c111a1032e33b816d1ff2198485b84f309ea4ff418882a880ff0ca41628369073e019c1748f3304fa032c1bf807f0c9d032e1b4832900ce0b141cf8bb505ba3202064c0690a15030e1628363020d02f625283ae817703dc75c40b18c9a3132043c3670439004e0798012808f011c0bb401da846)) (q (ReplayFast.packedGroup 6 0x4d5c061898c82ef041423b8571129d0416240894c808f0d94023410386520d8c03340d5a66a3ecc25940c3832a030a062c4130f961f0c3b087670efe373c90e843502f61cb49ed8e4f1d5a0a1445786ef069102fe3e18dcf0f961d9c3b086af2502253c4a68ead0c0e2d1c88085e712ae256c1e38e8b013d02c6233840f016102ce29180a70729025675687d50d9e3fc445f408d91c6015605f88ef012a19bc05f88dd00aa235405682cd20e20f8446881a111c2181c28f91170bc2179447588c90119015604a80bf00aa035405988ea80ab025433780bf11be040c47580550342506473240718bea3efc038802e816702cc42d88e48167145493a80c50a2a10842fa832906d20acc80f839f01664814178410386d201fc081906f02ee2342062c32906d2019c3c9837f03da071c1088286812b23b40628105038e064446e809511a20db433786090d6a1f5443588d506d21f5c3bd839f062e1a1c09983b911d504160c888dd012a23441b6866f0c121ad43ea80bf10d623541b480c506fe04120c8c8dd012a23441b6866f0c121ad43ea886b11aa1b3c3ec877f05560b1447585e116b215e43ee8fc3013d041623c839a818b041416288e50a3619bc46e809511a20db430486b50fb61b443ea86cf017e12d443588d506d2067c0628fc31eba0bdc0c4c09f271a237a082c8e510b623aa04ac8bf012a0414472851b06ea36aa082c0950566237445f93c106ea042c47081250a3e17d40ce88d506d23efc0c84095820a025447288bf2782091c47688e108521f0446f4105812a239446e88bf2782140c2e287d50d9e041446a835d0d5104161b583692046019c08288ec812b22fc9e0836b0cde042c28188eb11da23842f080951375042e0e382b30902091410241038cea008205fc0bf117d03160d98528817f50741bc9405284612d402e88e5017e2a1c062890c817f01744729423017e2c6448740bf8bc201744728ebd284619ac27080bf0d4e1f243bd86850afe2c6448541018bc2040a010cf3311ba0084468829d00fe4c6446a40218202238c30993ad0b4a169c2c985ef0e960ad422f802103ba1ec2080cf3311de3ccc08088e511ba146c08587d50e921b3c0d6808d1192166c468829d0cc2409446a410b9ce6042c47088d1031222fa0d6c5e511ba434c7ae88d511be035603f80d48203040424088e311be0ba416280df073e0d642f9836b1e6617a435587c311de373c8d1847711c1038e12e8a3e816f4eac05b92be817f0254472811111aa09fc07190cb11e21e6c05f40e3809e044446a827f0ec62344071879b11fe0b2c0f8816521ae3acc77240e3812a239447080bf9632238a04ac0bf009e044446a88ef00c204cc71b829d012902fe05f804f06b244840a785151e96129c3ca8ebf01c502562f0809483430a749e088be809f013c08888d50342238c2f086a50f921dec0998e0a83433d4421b88ef00c30184474419d90d61f541ae86b71d6637820cdc8ed00af256c01f887f007e0da402b8022830308640c04195812e017209ac83b12b2255c4a8894f1f26256a02ed111032a1b0420f8e41026a148c02e88ea832b40143618195042104d605f8135001a40140614135a22204d20cac00d018506361b1808083130b141ba80c7040e164c6ac41558a3a507a0a2d13d061e05140aa92e0830b00d43c2853102ae41fc286416b82b60b3a014c18b02d500960128029088104be0ab812e826f03dc49f40c392b6030c05389508187030c7d9895912ae480c09b894e8187256c307848121e625444a68aff137215e431b85eb01850606022813f0dad05de712825282eb194c347830e82d714940c48bb882d336a46d585251a3504b609d8066821f373c7ed86dc812b17ec04a8624810f03fc0498651010e16ca00fc01f12b900f61b088be803f007c4ad85e10d4a1f0c6e79369021e04b401e928112a504b62f086a50f86373c4a78e7312a1043e4ad85e10d4a22fc3e4877b0ed6043c4a887ef25664a2c15d893e821f256c2f086a50f961dfc21b89570afe4f4a060c36106ca008a00fc95b0bc21a943e18dcf26d21f7c3e4877b0ede1dac096894f018210dc00f89568183109c45f83d912b6254428d826101c21fbc9598e0b09be1264945893f021e162c86f84c1078e383c39880c100d2488c90585d4825b4da4739851d12a204b44a9415d917e0d7c08d414f825a04d209bc069029d029e053816902ba060201ec16b1d2e04dc7238dfb04360e1401e413782d60f0c053806902ea05ac7ea8176814f012405383c309e201f401f81850ca60da40248136830b01241e1807d007e127c0c240a7893e029c0c6807d099200fc0c2c2890309063602483c2814f012424f818d0aee029a0c6c12d27be4bbc475804924ca2a245278f5d0f86373c0ca818d03550656543866706d60dd499289b0831b13b48d8806924ca379c52b418580d2396a096c12d030305ac034817682d714d40b54177a4ea379c24f8e09242a13420b5c16924ca0f0c8d8806916464c1c03e416980d2391a0b0c21b070a37ea096c12d0c4601a40b0412d88b201a47238e5b065604b424f803f051249041e14161a4ca379c72393e91e7105761958ee70785054688483dd093e37640a1c17103a904ce2bc85850fba027a081c5e51245033e17d8fe303bd009e135825b004d028e20687e508c2) (ReplayFast.packedGroup 6 0x144013826300260014006805317c2338407d917711422cf2029c0530a222f3a02ad08517d1014e642800b8e263b5c38886f90156002c59e4051804e098c00680050b1e004c65c8bc501b606dc3898ed7015645e40448cb113ce308a021c013117d009e009843d000a0e0c011800d00a2009c65c8cf9027e0b9410f831b0e7a1cfc37c871b03ca004459e402780a60014028802713ce0b1415982bf00260e0c04b838700da010c002838300460b9404b82b3058a0dac155805513f501b60a48023197630cc69e80d7190a1c4438a874100da120c38f82a70636147c803406d81fe082408e405380a2009c4f38013000a0e0c011814900a60b9410f831b0e7a1cfc37c871b03ca004437b8b3d18c1014e65d8c3318fe035c07c4051804e0acc04b81a306fd009e162802700870e0c021402780a20b141598013000a0e0c011809706d600341559019004e069c709806d00aa338c6198bc318fd009e1c18023012e406416282b3002600141b5800d055601f402a8cbb19c6014c777802717c9015617289f913d626542fd823f00a901f667c82e5026d01b663e8ce1022a33e202ac21f02920c6c39f871b03d2415c7e1872b0515014e67c8cbb18660edc67140138706008c0068013015e054c02a805304b616cc4d5405587060034009826302a5014e1c182c50087025c3c98104802700341c18013078646c4151816f0a2a272a009c383001a02a41c1800d0026010c029834d004601541a880eb010e15ec28540559fee46c491d80d90d8e062c65c854b1a5d014e0218ff7002603fc16283830046025c006879516f646c406c86c703160acc65c8d2f097203944c0896117fe24e2021c01313ce00141c18023012e0e1c0068375007e026c0d182ef008604bc15f80d0808700fc16f809b058a00348d8923b00da1b1c20b80310316029465c8d2119fe0fdc0c04013858a0e0c0118387001a004c5bd91b101e6010c2848051007e068c268905d06f6074c1864051812e402a021c00d070e0e0c009802316f646c41b88d451dda134406c895b245a062c7b9401387060e1c13180432362004a021c09301fe05e42b7914c802700fc87281cc800b0e0c0118387001a343c0028d8502fe062c673923b17ed00161c3800d1a1e010c5fb80eb117e0dc400289e7034631146c391bf1986035c0db87110df201446be805522b2002c4f18453011a014c1e1801306f5014e162807d0245014606b81b70e221be422b84bd13c6002c8ac4005917e00141c3800d1a1e339c0288cc3034e31146c380d7011e026405889e320c6489437586e701fa44f43a8871100a612d40dd8d7d0a46045c21c8d768163114c22b8ad31af902661c3800d1a1e361c6c083c30a4a2392028c387001a339c028838700862fdc6c2844b058a1042028cd871a1e04f46c083c3112e149425c8098808722fc1c3800d1a1e010c0dd87131dae343c06d8050808700141c3800d1a1e036c1c18023031602c41638d870a4614946c28d8105260f1464892251986010c0b340b181e6148c6c385251b0a36041498c69244a10bc3704005870e00346878383004600145fb818b01b602c40db9225166e46fa058cd0f17ee036c0c587131dae01468bb80ab19ce02244f38c44800b0afc13180eb07060e1c028810d000a4bf418680b108ce04960ad806a80a3003402883c2821b098c1c383710706008c0868467061a3092086c0eb03ba026a002c03f0a460dc400280ad815a008a082c10500460d7c47788eb0cd2178415988d11f8a4d02082c105055604345448abd0bc2435c15987cb13461dfc2ff86270af21614975410d820a290415585fb1cda04cc52141058c0a22542438387156503d60338005073903be4f0882a81bb0124046406d888a429a002c383000a444407a80dd1d7a46dc80291110269001616280ef00da00141ac895901e3257441f895081df001406ec36504de0232068c2cf111101b613080058566001424f8383001a01b4068937f01fe03746f3888903f6502489583630d610376036800d000a4dfc07f849f070646c42688e09027203cc3f481af058a1ca424a844901dd0346472826f12a501b61c1800d01a2099c036895303a23eb473188e481a3001424f8383001a144c6ec81ab085a03441338d3301b901b6002826701e201b428b842f020901b60068267260e494403688be81e30e34006800502c600041338383001a0da41b282c501e2398c4754105871a003462e838306ca0acc1b480f11cc6300c3708d1a80db0e0c0368001058a23aa036c1d1001a22240b48509053a0af40368fc7024900160028dff06ca0da41c1800d05660afc07883c502d103c614e803f01c1001624f838d070600342f98677000a00dc26786a10cba100c11c85ad086e20aa06fce150119011e29a84fb01be00fc0238185038a03c41b4806681e3011c0af83850326314a06fc535209d011e06f8531001a071c1c78479030a011c28082b70f2a4d840868f4a81bf057c078840b00820cbc205827a81230ca4048401b8186003e2918623058a0ba400d82111a5a037c0078d848187030c23b894f014e04144ad817712a105ee16f8dfb117e05948a6811306c2063c65481b3042105de7ae87c90ef61dac2f5866b09be12649ab84ad0c8e09fc0bb82e11d4a25220bbcb97083a2e4a061c17708ee253c053810512f6))) (q (q (ReplayFast.packedGroup 6 0x23449e08375014e005407a4013803a23449e083750216004c47288e1003e1f0c6e788ef168e23b200fcf5d013a237a00ec8dd04fa0a746ee874d0f9e197c00988dd11da4d6447740138026023200dc023007e044407b401581064e6403240138cee0082007c3790017002c009805d1e3e003c1c280c9117d003e0078013029e002a008c3c71582429410a400f8036004a005c0130016007c061400b8016004400a400b917e24fc00e8013001e00444d5865f0f92002c39b8031059a252a018c013001e17ec01881e10e4215e48be401d8026003c00889ab0cbe1f2439b8023001619744a48965059a0bb418b887d006e043a008c0130016030419483630172013400281f70395002e00980a712ba002c009800f002222fc2f086a50f9a1c3449f895106c219bc990836b02f5002e45f8013001e016400a865f127e1f244a5809f0016254200ac8bf00b2046a009c0151e3e00744a98013117e26ac01c893f1ec6014475e836b129618ec49a40399e3e01e40758097011e3d8c2bc836b0cca1aa43e18e0700720fb44ef40398262258c812893c8027005408185e1200a3c7c00e80131da600e44a788bf13561ab401187cb07021dfc17186a080630d842dc4015802a257200ec031003a00540ae896506c60202018cfb3003a01dc08180ff12a6255c4ad803d00a625440188433129e1edc04986cf1eba2532029c01d012d00f62bc857d00a601a404f40318206256c03b80ff0852253410680ac803b00c401e807300be0074086405f80e600c44ad895300fe253c86b87cd0da2017c4a8407fa7f200f2039c03d00621854028c95b003a11ca01ec01f0063005401883b512b900c600a801312b900564a986af002a09fc01e8335006217842fd90d710b61f2c3e687970efe1b4400f807312a20ca432980b7129e10dc6ec8957012a19b456383c701c2158c9418cb28063254c00a803d01460cd4035807f12a2027c337851b09321794028900f066e00c2051c3350d5e028c04f8fc3017e109c21b809912ae038420a40bf8f86373c357894f017e4f3404e80e081470cd403fc6af0fba0354051857907b2256c07087b51e5d014604f85e51e262d140288934807b252c00a827f12a61abc169825106c624d4039807f12b603146bf803d12ae4a0475688a30952027a062c251126a09fc169807300fe256c124895080e71abc00f885b06b6254201ecde70126145a00ac93f12a600f435487cd0da21f2439b87cb0efe005435780d91e8a3b0403985e1107e03c421b80c5129e38dc28e93ab228a4a7c45f87f507f614ac0da814b0b9103162f08437129e1474062894c80e7254c01e801500d6041c0398437129e147419e895a80e725444a9893f01b20b3401e86a90f86381c6e78e730b8a253c2df834302ca01ca06cc0c1129500f601e893e812b127c9b79108802b255c49f809512ae19b429d80c1127e254c28d851d129e109c00a80731bb2144c2f08961092e4ce200ac16512a614744a7851b12ae030449f86af117e3fc43e587c30f2e373c4038e8d002a25846f38953018214744a786af0a2e1d540704015927e254c45f8ff10f9a1c343e18e071b9e1f2439b87cb0f2e03044d5851d129e109c336853b059a4d041a187ad047a090c12080d905da044c2dc849d09363e840a485bd002a3b2c3d940c1927e030445f410f93224bcc4c04051848e1d4c4a7402780a2009a009c6230025006e00d802681df188c077400f801e009a061c0c3004d042e0858026821b188c09a40218042009a083d119004d02060408026820b188c08f41039e66009a03fc07f004d04061f3802680f301e4013407380e6009a07fc2c5004d03f6310802681f707d401340f98c46159a079c623244103ae720802681cb188c59c40dba84e009a06cc7a9004d035e184802681ab1fe401340d18c46471a066c6231d5102f63118ef88177188c45440b185ba009a056d40d004d02ae1228026814b501401340a3874e009a04ec5c1004d02663a58026812f43cc013409388de009a047cea5004d02262cb8026810f1654013407d8c26009a03bc60f004d01b6306802680d717bc01340698bd6009a032c6230925018e23d802680ab11d401340538c6e009a028c18d007d012e0348546808b01a475b4043885602f2018c357021e1eb43e18fee804f23ac0c18959028223aa009d00506e63b4c33980d5093e2c6c7d984d900ee46aa002c005073d00461b1920f0206000c083925b2541002e3378a62800b019c001c02700060a441188013012e0e1c1b582ab00860dc416182c5011a04ac025806b000a07e4475810111de19a4734857902420f6c2ba400580860e0c00983710159000e028802704c60b14159800d000a163c11880130706008c04b80530aaa000c5f08c2f0062022415280ab08a61b8c37986fd1daa049c63e84b5001634c40088f8d0776499c1d5878c8023103c092400b844e18040b58d28800701141318c850e221be438e800b17521c7c59e82a7000600442298055096a08641018eab0abe0f241f783eb1811014e028802704c608c400980050706008c00689e700a6018c03680db179e019405d86f917821c440b58417037501b6013800d00a6018c4f3805104ae099416182b3000a163c11880130706008c1c38ce1017603ec2308c7d239203340b5809d1ee60f0c051405393ce) (ReplayFast.packedGroup 5 0x445358a5500a60c146e14003800600040128029009648ec284816d0026351489e8221002a05442128653099a07fca128469247e03d406787910075000e014816d035e0054001805c8053007c0544025a3620094004808b0545009691d80018052002400080250d9613ea014c889001237fa000c0091bfe2224004835100023a249834025803e32da004c01f0011005603d8118801300240028329006100260058091001200940068199030a486400a40098012002a012c09100cd002600480490386071404882a1009d0026004851702dd002600580af02de48ec057816d02e200fc0118025005e00b404d800902de141c2288029088a3f4c17580f90a82010c0d183290d020c3c0b1830b07fa4b8411a8811089e347c41780d309ae2ec478d828303c6316a021c0f9075206bc196807b028a0f7c05d402d801200fc057816f0a0e108433b81cd02a20164077839a801302bc0b8803f02de141c21080230d0205d40308ca700b613d401680b500124a940ee402d8842141c6538173007e09fc0b8877905be11145db84250086028406680d1076203bc0ed80d3184209c40fc818705e602f462e83fd1a8200b202dc421015e05bc283803f02e20184653805a805b2bcc191802d0e8501860ba81d4805b1b6c2c0835f147d0096016802480bf000474440438992131c021805880bb007c002405b8632001202cc5070285014e28c851d14d900de01b8c3c809f013401f830f17320dbc32c82d705aa4b84037817117b20baa026c04f001601341b881d0809b002c009804d01fe014c035801f1f7e0a1c02d805d00b223a202ec04d06d609d404e80fa80b7127c13f806d0cfa35fc19d828905ae05c404c8e7880b3014c0098f27082a0622029c04d007223ba028c0d70a2d0136026804f80420232026c04d014e2394477800b019619a4476815500c210dc470404d8bc23d6c78f9111266a234400988dd06d60ecc0b2823f05960d143a687cf0d490046008821519a612e46db4045838e002a020c0a7001602cc06f403d8112021c0204039814a002a01bc65100b6004a00dc00b007200dc00d86030026023414b827f0ca21cbc02283d08073002c024801a806f006c00581b1002e058406e4021804204a4018c03f0015008643f800a803f0da41b28012803b0c145c040198bf215fc8be400380160e241c08003003a0dc400f832900460064076847104e20c04151804f033500661bb942302760ffc205846b09a2145c00c401f86e2004a00ec05500c6002c1b8813b0025006e0d5800a8027004c00540158a2614342218c76802700fc04680cb007e023400d80dd01ee0d649ef8013003a)) (q (ReplayFast.packedGroup 4 0x7c0068cb701fa1eba006c0131d9e00042e9800b02020c42004c041001600fc0068001064a00240ac8050801b003401f89d7006e0172006c03500ba00fc4eb8001000e01240e28109014a03fc16f83850036164400e800902ae00fc13f800100fa003401e867f0e5d003600080ad0a2d00260068009001e317c01f827f0065003e022800d8012391c89e800b005606a2004c00b0fa6012400b913d03620e14680400781621a82000c04100120004003800d06b20a641c28fb3236e444402b807b01e60ffc7a7810900220052006c00d001e001a006c00900ae003401140158032299a006c007002a001c78f835f146e001c75e800c802b508c005400d800e3c7c1af80e2800f0004006801f00020054005819701ca00940b6803f000e01c425289e0804b4d84082800d003e106a00ac0091bfe002c01f827f000203942878dd70a2e144c22584230ca21cbc3cf84c505fe146c00a4007801600040cc803f000707140964001801608bc00180091bfe004c0008517085e111422581531a660c1c02f82fd17c6105c2b2825911e605340be8d2f1a4233e41fb821f000e03e469384b7002b13941e78a6a800f001c61785550db22c9a001c00b0026000400181a5002a039c0a380f5027611ac28b401580060df4063802500ea00246ff80f909a2) (q (ReplayFast.packedGroup 2 0xa003c329000d000e0008039003e012415080090332004c00180850012012419581b31bfe000418884d500aa00445358a551bda29b2004c001001200c405580450013003c000806b001a007c06d8031001203a42e885b0801300040048ecf001e002c0e180d6801f002400f80ae801b00042e980090042) (ReplayFast.packedGroup 1 0x4d00060004013800a8007007c0018009000e4a8c00240078152000e0058001002601240238007038e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30007 : (runProg 6 (evenMask 217) (s30007,get4 s30007 0) p30007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h42 h46 h62 h64 h78 h86 h91 h96 h104 h106 h109 h111 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s30007 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4068 u15 15),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,Z5331,Z940,Z940⟩,⟨(R u68 Z1853 68),(R (R Z6847 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u68 Z171 68),Z4498,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1134,(R (R Z5499 u27 27) u91 91),Z1134,Z1134⟩,⟨(R u104 Z2070 104),(R Z7103 u46 46),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3052⟩,⟨⟨(R u65 Z421 65),(R Z4845 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z5856,Z1328,Z1328⟩,⟨(R Z2292 u106 106),Z7424,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3428⟩,⟨⟨Z657,(R Z5028 u15 15),Z657,Z657⟩,⟨(R u96 Z1633 96),(R (R Z6598 u64 64) u128 128),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2672,(R (R Z7726 u64 64) u128 128),Z2672,Z2672⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4250,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),Z5386,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6904,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,Z2857⟩,⟨⟨(R u65 Z219 65),Z4652,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,Z5539,Z1177,Z1177⟩,⟨(R u121 Z2123 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3103 u128 128)⟩,⟨⟨Z493,(R Z4889 u78 78),Z493,Z493⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z6018 u111 111),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2423 u15 15) u45 45),(R (R Z7467 u64 64) u128 128),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,Z3501⟩,⟨⟨Z742,Z5207,Z742,Z742⟩,⟨Z1659,Z6716,Z1659,Z1659⟩,⟨Z2706,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2706,Z2706⟩,Z3826⟩⟩,⟨⟨⟨Z88,(R (R Z4326 u27 27) u91 91),Z88,Z88⟩,⟨(R u53 Z1041 53),(R (R Z5427 u27 27) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1957,(R (R Z6981 u64 64) u128 128),Z1957,Z1957⟩,(R u57 Z2927 57)⟩,⟨⟨Z317,(R (R Z4737 u15 15) u78 78),Z317,Z317⟩,⟨(R u86 Z1221 86),Z5658,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2213,Z7243,Z2213,Z2213⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u4 Z555 4),(R Z4938 u15 15),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1471 u61 61),Z6174,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7567,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3583⟩,⟨⟨(R Z784 u32 32),Z5247,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1762 u106 106),(R (R Z6747 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2732 53),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4359 u27 27) u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1113 86),(R (R Z5463 u27 27) u91 91),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u104 Z2007 104),(R (R Z7052 u64 64) u128 128),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1291,Z5738,Z1291,Z1291⟩,⟨Z2248,(R (R Z7306 u64 64) u128 128),Z2248,Z2248⟩,Z3373⟩,⟨⟨(R u68 Z592 68),(R Z4970 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u62 Z1519 62),Z6342,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2623,Z7660,Z2623,Z2623⟩,Z3675⟩,⟨⟨Z864,Z5298,Z864,Z864⟩,⟨Z1805,(R (R Z6792 u64 64) u128 128),Z1805,Z1805⟩,(R u62 (R u53 Z2755 53) 62),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4108 u15 15),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z964 u91 91),Z5337,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1860 68),(R (R Z6868 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u1 Z176 1),Z4541,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1146,(R (R Z5505 u27 27) u91 91),Z1146,Z1146⟩,⟨(R u104 Z2076 104),(R Z7114 u46 46),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4853 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1334,Z5867,Z1334,Z1334⟩,⟨(R u109 Z2330 109),Z7434,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3445⟩,⟨⟨Z664,(R Z5043 u15 15),Z664,Z664⟩,⟨(R u96 Z1638 96),(R Z6642 u111 111),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2683,Z7734,Z2683,Z2683⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4290,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z5404,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),Z6936,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R (R Z2883 u40 40) u64 64)⟩,⟨⟨Z243,Z4683,Z243,Z243⟩,⟨Z1181,Z5555,Z1181,Z1181⟩,⟨(R u42 Z2138 42),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z523,(R Z4894 u78 78),Z523,Z523⟩,⟨(R u96 Z1433 96),Z6054,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7482 u64 64) u128 128),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3517⟩,⟨⟨(R Z753 u111 111),(R (R Z5213 u27 27) u91 91),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u65 Z1694 65),(R (R Z6730 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2713,(R (R Z7790 u64 64) u128 128),Z2713,Z2713⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4335 u27 27) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5445 u27 27) u91 91),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u104 Z1964 104),(R (R Z7000 u64 64) u128 128),(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R u121 Z2932 121)⟩,⟨⟨Z328,(R (R Z4746 u15 15) u78 78),Z328,Z328⟩,⟨(R u96 Z1228 96),Z5677,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2225,Z7252,Z2225,Z2225⟩,Z3319⟩,⟨⟨(R u4 Z563 4),(R Z4951 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1479,(R Z6222 u111 111),Z1479,Z1479⟩,⟨(R Z2581 u58 58),Z7586,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3591⟩,⟨⟨(R u96 Z803 96),Z5254,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1773,Z6769,Z1773,Z1773⟩,(R u117 Z2738 117),Z3876⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4368 u27 27) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1117 86),(R (R Z5477 u27 27) u91 91),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z2029 u111 111),(R Z7064 u46 46),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,Z5802,Z1302,Z1302⟩,⟨(R u42 Z2258 42),(R (R Z7361 u64 64) u128 128),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3384⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z4997 u15 15),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z6358,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2645,(R (R Z7672 u64 64) u128 128),Z2645,Z2645⟩,Z3707⟩,⟨⟨(R Z890 u22 22),Z5309,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1815,(R (R Z6817 u64 64) u128 128),Z1815,Z1815⟩,(R u62 (R u53 Z2761 53) 62),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4120 u15 15),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),Z5360,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1871,(R (R (R Z6882 u64 64) u111 111) u128 128),Z1871,Z1871⟩,(R u117 Z2835 117)⟩,⟨⟨(R u65 Z202 65),Z4600,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1160,Z5526,Z1160,Z1160⟩,⟨(R u104 Z2080 104),(R (R Z7127 u64 64) u128 128),(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3092⟩,⟨⟨(R u42 Z453 42),(R Z4858 u78 78),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨Z1338,Z5966,Z1338,Z1338⟩,⟨(R (R u109 Z2346 109) u125 125),Z7448,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3469⟩,⟨⟨(R Z676 u46 46),(R Z5050 u15 15),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u96 Z1646 96),Z6682,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2694,(R (R Z7747 u64 64) u128 128),Z2694,Z2694⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4310,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z5414,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1931,Z6957,Z1931,Z1931⟩,(R u104 Z2897 104)⟩,⟨⟨(R Z254 u22 22),Z4698,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5571,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R Z7187 u64 64) u128 128),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,Z3231⟩,⟨⟨Z541,(R Z4900 u78 78),Z541,Z541⟩,⟨(R u96 Z1439 96),Z6114,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2493,(R (R Z7488 u64 64) u128 128),Z2493,Z2493⟩,Z3547⟩,⟨⟨(R Z757 u111 111),(R (R Z5218 u27 27) u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1712,Z6736,Z1712,Z1712⟩,⟨Z2717,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2717,Z2717⟩,Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4343 u27 27) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5451 u27 27) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,(R (R Z7021 u64 64) u128 128),Z1975,Z1975⟩,(R u121 Z2937 121)⟩,⟨⟨Z333,(R (R (R Z4769 u27 27) u78 78) u91 91),Z333,Z333⟩,⟨(R u57 Z1254 57),Z5702,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2237 u111 111),(R (R Z7271 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3337⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4957 u15 15) u27 27) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1496 u125 125),(R (R Z6290 u64 64) u128 128),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2602,(R (R Z7617 u64 64) u128 128),Z2602,Z2602⟩,Z3620⟩,⟨⟨(R u1 Z814 1),Z5263,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z6780,Z1789,Z1789⟩,(R u117 Z2744 117),Z3880⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4398,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1123 86),(R (R Z5489 u27 27) u91 91),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u104 Z2060 104),Z7071,(R u104 Z2060 104),(R u104 Z2060 104)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4815 u78 78),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1315,Z5815,Z1315,Z1315⟩,⟨Z2275,(R (R Z7391 u64 64) u128 128),Z2275,Z2275⟩,Z3413⟩,⟨⟨(R u109 Z640 109),(R Z5005 u15 15),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u96 Z1582 96),Z6450,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2660,(R (R Z7687 u64 64) u128 128),Z2660,Z2660⟩,Z3725⟩,⟨⟨Z899,(R (R Z5318 u27 27) u91 91),Z899,Z899⟩,⟨(R u4 Z1822 4),(R (R Z6828 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2785 117),(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4220,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z5370,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1883 53),(R Z6897 u46 46),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z212 65),Z4612,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1165,Z5533,Z1165,Z1165⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7134 u111 111),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4875 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1410,Z5990,Z1410,Z1410⟩,⟨Z2406,(R (R Z7452 u64 64) u128 128),Z2406,Z2406⟩,Z3488⟩,⟨⟨Z734,Z5197,Z734,Z734⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2700,(R Z7759 u46 46),Z2700,Z2700⟩,Z3795⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4321 u27 27) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5422 u27 27) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z6970 u64 64) u128 128),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R u57 Z2920 57)⟩,⟨⟨Z281,Z4726,Z281,Z281⟩,⟨(R u96 Z1213 96),Z5576,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2196,(R (R Z7201 u64 64) u128 128),Z2196,Z2196⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z546,(R Z4928 u15 15),Z546,Z546⟩,⟨Z1450,(R Z6154 u46 46),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7551 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3569⟩,⟨⟨(R Z780 u15 15),Z5226,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1744,Z6743,Z1744,Z1744⟩,⟨(R u53 Z2725 53),(R (R Z7827 u46 46) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4349 u27 27) u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1104 86),(R (R Z5458 u27 27) u91 91),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z1998 u40 40),(R (R Z7036 u64 64) u128 128),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z340 4),(R Z4795 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),Z5721,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2241 u111 111),(R (R (R Z7291 u64 64) u111 111) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3353⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4962 u15 15) u27 27) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1500,Z6322,Z1500,Z1500⟩,⟨Z2609,Z7641,Z2609,Z2609⟩,Z3645⟩,⟨⟨(R u65 Z849 65),Z5281,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,Z6788,Z1797,Z1797⟩,(R u117 Z2751 117),Z3884⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4420,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1127 86),(R (R Z5494 u27 27) u91 91),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u104 Z2065 104),(R Z7079 u111 111),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z392 1),(R Z4838 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,Z5844,Z1322,Z1322⟩,⟨Z2287,(R (R Z7410 u64 64) u128 128),Z2287,Z2287⟩,Z3422⟩,⟨⟨(R Z646 u78 78),(R Z5022 u15 15),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 Z1589 96),(R (R Z6490 u64 64) u128 128),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2666,Z7713,Z2666,Z2666⟩,Z3732⟩,⟨⟨(R u86 Z908 86),(R (R Z5323 u27 27) u91 91),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1834 4),Z6843,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2807 53),(R (R (R Z4061 u15 15) u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4080 u15 15),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u27 27),Z5333,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1854 68),(R (R Z6855 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u68 Z172 68),Z4501,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1135,(R (R Z5500 u27 27) u91 91),Z1135,Z1135⟩,⟨(R u104 Z2071 104),(R (R Z7106 u64 64) u128 128),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3072⟩,⟨⟨(R u65 Z422 65),(R Z4846 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1329,Z5859,Z1329,Z1329⟩,⟨Z2293,Z7429,Z2293,Z2293⟩,Z3430⟩,⟨⟨Z658,(R Z5038 u15 15),Z658,Z658⟩,⟨(R u96 Z1634 96),(R (R Z6626 u64 64) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2673,(R (R Z7727 u46 46) u111 111),Z2673,Z2673⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4252,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z5387,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),(R (R Z6916 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2859⟩,⟨⟨Z225,Z4674,Z225,Z225⟩,⟨Z1178,Z5541,Z1178,Z1178⟩,⟨(R u121 Z2125 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4890 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1420 u32 32),Z6022,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2454,(R Z7471 u111 111),Z2454,Z2454⟩,Z3503⟩,⟨⟨Z743,(R (R Z5208 u27 27) u91 91),Z743,Z743⟩,⟨(R u1 Z1663 1),Z6719,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2707,(R (R (R Z7767 u64 64) u111 111) u128 128),Z2707,Z2707⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4328 u27 27) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5428 u27 27) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1959,Z6990,Z1959,Z1959⟩,(R u57 Z2928 57)⟩,⟨⟨Z321,(R (R Z4740 u15 15) u78 78),Z321,Z321⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5659,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2219,(R (R Z7247 u64 64) u128 128),Z2219,Z2219⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u4 Z557 4),(R Z4945 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1472 u61 61),Z6206,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7568,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3585⟩,⟨⟨(R u96 Z790 96),Z5249,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1763 u106 106),Z6749,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2735 53),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4365 u27 27) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1114 86),(R (R Z5474 u27 27) u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u104 Z2009 104),Z7053,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R (R Z2998 u106 106) u126 126)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1296,Z5746,Z1296,Z1296⟩,⟨(R u42 Z2253 42),(R (R Z7319 u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3375⟩,⟨⟨Z595,(R Z4976 u15 15),Z595,Z595⟩,⟨(R u96 Z1527 96),(R (R Z6346 u64 64) u128 128),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2634,Z7665,Z2634,Z2634⟩,Z3677⟩,⟨⟨Z873,Z5302,Z873,Z873⟩,⟨Z1808,Z6798,Z1808,Z1808⟩,(R u53 Z2756 53),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4109 u15 15),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z966,Z5339,Z966,Z966⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z6877 u64 64) u128 128),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u1 Z180 1),Z4550,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1151,(R (R Z5507 u27 27) u91 91),Z1151,Z1151⟩,⟨(R u104 Z2077 104),(R (R Z7117 u64 64) u128 128),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4854 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1335,Z5954,Z1335,Z1335⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z7439,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3446⟩,⟨⟨Z666,(R Z5044 u15 15),Z666,Z666⟩,⟨(R u96 Z1640 96),(R (R Z6650 u64 64) u128 128),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2684,(R Z7738 u111 111),Z2684,Z2684⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4291,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z5407,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6941,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R (R Z2885 u40 40) u64 64)⟩,⟨⟨(R Z249 u22 22),Z4690,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1182,Z5556,Z1182,Z1182⟩,⟨(R u42 Z2151 42),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨⟨Z526,(R Z4895 u78 78),Z526,Z526⟩,⟨Z1435,(R (R Z6098 u64 64) u128 128),Z1435,Z1435⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z7483 u46 46) u111 111),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3536⟩,⟨⟨(R Z754 u111 111),(R (R Z5215 u27 27) u91 91),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1698 65),Z6732,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2714,(R (R (R Z7795 u64 64) u111 111) u128 128),Z2714,Z2714⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4336 u27 27) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5448 u27 27) u91 91),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u104 Z1965 104),Z7007,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u121 Z2933 121)⟩,⟨⟨Z329,(R (R Z4747 u15 15) u78 78),Z329,Z329⟩,⟨Z1235,Z5687,Z1235,Z1235⟩,⟨Z2230,(R Z7254 u111 111),Z2230,Z2230⟩,Z3321⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4952 u15 15) u27 27) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1481,(R (R Z6230 u64 64) u128 128),Z1481,Z1481⟩,⟨(R Z2582 u58 58),(R (R Z7587 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3593⟩,⟨⟨(R u96 Z804 96),Z5255,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1782,Z6774,Z1782,Z1782⟩,(R u117 Z2740 117),Z3877⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4374,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1118 86),(R (R Z5478 u27 27) u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u104 Z2057 104),(R (R Z7067 u64 64) u128 128),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4809 u27 27) u78 78) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1305,Z5806,Z1305,Z1305⟩,⟨Z2267,(R (R Z7369 u64 64) u128 128),Z2267,Z2267⟩,Z3385⟩,⟨⟨Z637,(R Z4998 u15 15),Z637,Z637⟩,⟨Z1553,Z6362,Z1553,Z1553⟩,⟨Z2646,(R (R Z7681 u64 64) u128 128),Z2646,Z2646⟩,Z3710⟩,⟨⟨(R u86 Z891 86),(R (R Z5313 u27 27) u91 91),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1816,Z6819,Z1816,Z1816⟩,(R u117 Z2780 117),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4190,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z970,Z5362,Z970,Z970⟩,⟨(R u53 Z1874 53),(R (R Z6883 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z206 65),Z4604,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1161,Z5528,Z1161,Z1161⟩,⟨(R u104 Z2081 104),Z7128,(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z3093⟩,⟨⟨(R u42 Z459 42),(R Z4869 u78 78),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨Z1339,Z5970,Z1339,Z1339⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z7449 u46 46),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3470⟩,⟨⟨(R Z677 u46 46),(R Z5053 u15 15),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1649 96),(R (R Z6685 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2697,Z7749,Z2697,Z2697⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4312,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z5416,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z6958 u64 64) u128 128),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R u104 Z2901 104)⟩,⟨⟨(R u86 Z264 86),Z4718,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5572,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z7191,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z543 u91 91),(R Z4902 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1444 u91 91),Z6122,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u104 Z2495 104),(R (R Z7500 u64 64) u128 128),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3548⟩,⟨⟨Z758,(R (R Z5219 u27 27) u91 91),Z758,Z758⟩,⟨(R u42 Z1723 42),Z6737,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2718,(R (R (R Z7816 u64 64) u111 111) u128 128),Z2718,Z2718⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4344 u27 27) u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R (R Z5453 u27 27) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,(R (R Z7030 u64 64) u128 128),Z1977,Z1977⟩,(R u121 Z2938 121)⟩,⟨⟨Z334,(R Z4777 u78 78),Z334,Z334⟩,⟨(R u121 Z1268 121),Z5704,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2238 u111 111),(R (R Z7277 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3341⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4959 u15 15) u27 27) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1497 u125 125),Z6298,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2606,(R (R Z7626 u64 64) u128 128),Z2606,Z2606⟩,Z3633⟩,⟨⟨(R u1 Z817 1),Z5265,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,Z6781,Z1790,Z1790⟩,(R u117 Z2745 117),Z3881⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4406,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1124 86),(R (R Z5490 u27 27) u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u104 Z2061 104),Z7072,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4819 u78 78),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1316,Z5838,Z1316,Z1316⟩,⟨Z2276,(R (R Z7392 u46 46) u111 111),Z2276,Z2276⟩,Z3415⟩,⟨⟨(R u109 Z641 109),(R Z5007 u15 15),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u96 Z1583 96),Z6462,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2661,(R (R Z7696 u64 64) u128 128),Z2661,Z2661⟩,Z3726⟩,⟨⟨(R u86 Z901 86),(R (R Z5320 u27 27) u91 91),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1827 4),Z6829,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 (R u86 Z2786 86) 117),(R Z4054 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4234,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),Z5372,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1887 53),Z6899,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u65 Z213 65),Z4618,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1167,Z5535,Z1167,Z1167⟩,⟨(R u57 (R u42 Z2091 42) 57),Z7135,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z490 u106 106),(R Z4883 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5994,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2407,(R (R Z7460 u64 64) u128 128),Z2407,Z2407⟩,Z3489⟩,⟨⟨Z736,Z5199,Z736,Z736⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z6702 u111 111),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2703,(R Z7760 u111 111),Z2703,Z2703⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4322 u27 27) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5424 u27 27) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z1951 104),Z6972,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z302 u15 15),(R (R Z4734 u15 15) u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1216 96),Z5583,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2198,(R (R Z7214 u64 64) u128 128),Z2198,Z2198⟩,(R Z3237 u61 61)⟩,⟨⟨(R u4 Z548 4),(R Z4932 u15 15),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1458,(R Z6158 u111 111),Z1458,Z1458⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3570⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z5228,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1750,(R Z6744 u46 46),Z1750,Z1750⟩,⟨(R u53 Z2726 53),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4350 u27 27) u91 91),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u86 Z1105 86),(R (R Z5459 u27 27) u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z2000 u40 40),Z7038,(R Z2000 u40 40),(R Z2000 u40 40)⟩,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨(R u4 Z345 4),(R Z4796 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),Z5722,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R (R Z7292 u64 64) u128 128),Z2242,Z2242⟩,Z3355⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4963 u15 15) u27 27) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1506,Z6330,Z1506,Z1506⟩,⟨Z2610,(R (R Z7642 u64 64) u128 128),Z2610,Z2610⟩,Z3647⟩,⟨⟨(R u65 Z851 65),Z5282,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,(R Z6789 u46 46),Z1799,Z1799⟩,(R (R u117 Z2752 117) u125 125),Z3885⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4488,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1128 86),(R (R Z5495 u27 27) u91 91),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u104 Z2066 104),Z7080,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z398 1),(R Z4840 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,Z5847,Z1325,Z1325⟩,⟨(R Z2289 u106 106),Z7418,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3424⟩,⟨⟨Z653,(R Z5023 u15 15),Z653,Z653⟩,⟨Z1595,Z6494,Z1595,Z1595⟩,⟨Z2667,(R Z7715 u111 111),Z2667,Z2667⟩,Z3750⟩,⟨⟨Z914,(R (R Z5326 u27 27) u91 91),Z914,Z914⟩,⟨(R u4 Z1838 4),(R Z6844 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2808 53),(R (R (R Z4062 u15 15) u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4088 u15 15),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z950,Z5334,Z950,Z950⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z6862 u64 64) u128 128),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u68 Z173 68),Z4510,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1137,(R (R Z5502 u27 27) u91 91),Z1137,Z1137⟩,⟨(R u104 Z2072 104),Z7108,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4848 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1330,Z5861,Z1330,Z1330⟩,⟨(R Z2294 u106 106),(R Z7430 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3441⟩,⟨⟨Z660,(R Z5041 u15 15),Z660,Z660⟩,⟨(R u96 Z1635 96),Z6634,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2677,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2677,Z2677⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4254 u27 27) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z5389,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),(R (R Z6931 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R Z2880 u40 40) u64 64)⟩,⟨⟨Z228,Z4678,Z228,Z228⟩,⟨Z1179,Z5552,Z1179,Z1179⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z7166 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z515 u15 15),(R Z4891 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1431 96),(R (R Z6026 u64 64) u128 128),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2461,Z7472,Z2461,Z2461⟩,Z3505⟩,⟨⟨Z745,(R (R Z5210 u27 27) u91 91),Z745,Z745⟩,⟨(R u65 Z1689 65),Z6726,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2709,(R (R Z7768 u64 64) u128 128),Z2709,Z2709⟩,Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4333 u27 27) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1044 u22 22),(R (R Z5430 u27 27) u91 91),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z1961 104),(R (R Z6991 u64 64) u128 128),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z322,(R (R Z4742 u15 15) u78 78),Z322,Z322⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5660,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2223,Z7248,Z2223,Z2223⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u4 Z560 4),(R Z4948 u15 15),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1473 u61 61),Z6214,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2560,Z7576,Z2560,Z2560⟩,Z3586⟩,⟨⟨(R u96 Z792 96),Z5251,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R Z1764 u106 106),(R (R Z6763 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R (R (R Z7850 u46 46) u64 64) u111 111) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4366 u27 27) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1115 86),(R (R Z5475 u27 27) u91 91),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u104 Z2010 104),Z7058,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z2999⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4806 u27 27) u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1299,Z5749,Z1299,Z1299⟩,⟨(R u42 Z2254 42),(R (R Z7342 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3376⟩,⟨⟨Z599,(R Z4978 u15 15),Z599,Z599⟩,⟨(R u96 (R u86 Z1528 86) 96),Z6350,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2635,(R (R Z7666 u64 64) u128 128),Z2635,Z2635⟩,Z3680⟩,⟨⟨(R Z885 u22 22),Z5303,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1813,(R (R Z6805 u64 64) u128 128),Z1813,Z1813⟩,(R u62 (R u53 Z2758 53) 62),(R (R (R Z3990 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4118 u15 15),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z967 u91 91),Z5356,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z6878 u46 46) u111 111),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u1 Z181 1),Z4596,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1156,Z5521,Z1156,Z1156⟩,⟨(R u104 Z2078 104),Z7118,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3087⟩,⟨⟨(R u65 Z431 65),(R Z4855 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,Z5958,Z1336,Z1336⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z7440 u46 46),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3456⟩,⟨⟨Z669,(R Z5046 u15 15),Z669,Z669⟩,⟨(R u96 Z1643 96),(R Z6674 u46 46),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2690,(R (R Z7740 u64 64) u128 128),Z2690,Z2690⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4298,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z5408,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6942 u46 46),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u104 Z2891 104)⟩,⟨⟨Z250,Z4692,Z250,Z250⟩,⟨Z1189,Z5566,Z1189,Z1189⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z7172 u64 64) u128 128),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z532,(R Z4897 u78 78),Z532,Z532⟩,⟨Z1436,Z6106,Z1436,Z1436⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z7485 u46 46) u64 64) u128 128),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3545⟩,⟨⟨(R Z755 u111 111),(R (R Z5216 u27 27) u91 91),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u65 Z1700 65),Z6733,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2715,(R (R Z7796 u64 64) u128 128),Z2715,Z2715⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4341 u27 27) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5449 u27 27) u91 91),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u104 Z1966 104),(R (R Z7008 u64 64) u128 128),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u121 Z2934 121)⟩,⟨⟨Z330,(R (R Z4748 u15 15) u78 78),Z330,Z330⟩,⟨(R u57 Z1242 57),Z5694,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,(R (R Z7256 u64 64) u128 128),Z2235,Z2235⟩,Z3325⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4954 u15 15) u27 27) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1487,Z6234,Z1487,Z1487⟩,⟨(R Z2585 u58 58),(R (R Z7596 u64 64) u128 128),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3596⟩,⟨⟨(R Z806 u78 78),Z5261,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1787,(R Z6775 u46 46),Z1787,Z1787⟩,(R u117 Z2741 117),Z3878⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4388,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1119 86),(R (R Z5480 u27 27) u91 91),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u104 Z2058 104),Z7069,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R (R Z4810 u27 27) u78 78) u91 91),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R Z1311 u58 58),Z5810,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2273,(R Z7380 u111 111),Z2273,Z2273⟩,Z3386⟩,⟨⟨(R u109 Z638 109),(R Z4999 u15 15),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1568,(R (R Z6398 u64 64) u128 128),Z1568,Z1568⟩,⟨Z2649,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2649,Z2649⟩,Z3713⟩,⟨⟨(R u86 Z895 86),(R (R Z5315 u27 27) u91 91),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1817,Z6824,Z1817,Z1817⟩,(R u117 Z2782 117),(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4194 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),Z5368,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1877 53),Z6886,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z207 65),Z4606,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1162,Z5529,Z1162,Z1162⟩,⟨(R u104 Z2082 104),Z7132,(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3094⟩,⟨⟨Z461,(R Z4870 u78 78),Z461,Z461⟩,⟨Z1340,Z5974,Z1340,Z1340⟩,⟨(R u109 Z2376 109),(R Z7450 u111 111),(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3471⟩,⟨⟨Z732,(R (R Z5193 u27 27) u91 91),Z732,Z732⟩,⟨(R u96 Z1653 96),(R (R Z6686 u64 64) u128 128),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2698,(R Z7751 u111 111),Z2698,Z2698⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4314 u27 27) u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5419 u27 27) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6961,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u104 Z2904 104)⟩,⟨⟨(R u86 Z270 86),Z4720,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u86 Z1211 86),Z5573,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2189,Z7197,Z2189,Z2189⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4922 u15 15) u27 27) u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1447,Z6126,Z1447,Z1447⟩,⟨(R u104 Z2498 104),(R (R Z7511 u64 64) u128 128),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3550⟩,⟨⟨Z773,(R (R Z5221 u27 27) u91 91),Z773,Z773⟩,⟨(R u42 Z1729 42),Z6738,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2721 53),(R (R Z7817 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4345 u27 27) u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R (R Z5455 u27 27) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1988,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1988,Z1988⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),Z5706,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,(R (R Z7286 u64 64) u128 128),Z2239,Z2239⟩,Z3351⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4960 u15 15) u27 27) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1498 u125 125),Z6302,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2607,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2607,Z2607⟩,Z3635⟩,⟨⟨(R u65 Z840 65),Z5267,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1792,Z6782,Z1792,Z1792⟩,(R u117 Z2747 117),Z3882⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4408,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1125 86),(R (R Z5491 u27 27) u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u104 Z2062 104),Z7077,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u121 Z3027 121)⟩,⟨⟨Z387,(R Z4820 u78 78),Z387,Z387⟩,⟨Z1317,Z5839,Z1317,Z1317⟩,⟨Z2278,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2278,Z2278⟩,Z3417⟩,⟨⟨(R u109 Z644 109),(R Z5008 u15 15),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1587 96),Z6474,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2663,(R (R Z7704 u64 64) u128 128),Z2663,Z2663⟩,Z3727⟩,⟨⟨(R u86 Z903 86),(R (R Z5321 u27 27) u91 91),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1828 4),Z6834,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 (R u86 Z2789 86) 117),(R Z4055 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4240,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),Z5383,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),(R (R Z6900 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z214 65),Z4620,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1169,Z5536,Z1169,Z1169⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z7136 u64 64) u128 128),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4885 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1417 u27 27) u32 32),Z6002,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2409,Z7461,Z2409,Z2409⟩,Z3498⟩,⟨⟨Z737,Z5204,Z737,Z737⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z6706 u64 64) u111 111) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2704,(R (R Z7762 u64 64) u128 128),Z2704,Z2704⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4324 u27 27) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R (R Z5425 u27 27) u91 91),Z1023,Z1023⟩,⟨(R u104 Z1952 104),Z6977,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z303 u15 15),(R (R Z4735 u15 15) u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1217 96),Z5585,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2207,Z7216,Z2207,Z2207⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u4 Z551 4),(R Z4934 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1469 u61 61),(R (R Z6165 u64 64) u128 128),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3581⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5231,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R Z1760 u106 106),(R Z6745 u111 111),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2728 53),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4354 u27 27) u91 91),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u86 Z1107 86),(R (R Z5460 u27 27) u91 91),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2001 u40 40),Z7042,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1282 u91 91),Z5732,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u42 Z2243 42),Z7297,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3357⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4965 u15 15) u27 27) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u62 Z1507 62),(R Z6334 u46 46),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2611,(R (R Z7651 u64 64) u128 128),Z2611,Z2611⟩,Z3649⟩,⟨⟨(R u65 Z854 65),Z5292,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,(R Z6790 u111 111),Z1802,Z1802⟩,Z2753,(R Z3895 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4490,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,(R (R Z5496 u27 27) u91 91),Z1129,Z1129⟩,⟨(R u104 Z2067 104),(R (R Z7081 u64 64) u128 128),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z415 65),(R Z4842 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,Z5851,Z1326,Z1326⟩,⟨(R Z2290 u106 106),(R Z7419 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3425⟩,⟨⟨Z654,(R Z5025 u15 15),Z654,Z654⟩,⟨Z1599,(R (R Z6530 u64 64) u128 128),Z1599,Z1599⟩,⟨Z2668,(R (R Z7717 u64 64) u128 128),Z2668,Z2668⟩,Z3754⟩,⟨⟨Z917,Z5328,Z917,Z917⟩,⟨(R u68 Z1848 68),(R Z6845 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2809 53),(R (R (R Z4063 u15 15) u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4103 u15 15),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z956,Z5336,Z956,Z956⟩,⟨(R u68 Z1859 68),(R Z6866 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u68 Z174 68),Z4520,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1143,(R (R Z5503 u27 27) u91 91),Z1143,Z1143⟩,⟨(R u104 Z2073 104),Z7113,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4852 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1331,Z5865,Z1331,Z1331⟩,⟨(R u109 Z2328 109),(R (R Z7433 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3443⟩,⟨⟨Z663,(R Z5042 u15 15),Z663,Z663⟩,⟨(R u96 Z1637 96),(R Z6638 u46 46),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2679,(R (R (R Z7731 u64 64) u111 111) u128 128),Z2679,Z2679⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4258,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z5403,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6934,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R Z2881 u64 64)⟩,⟨⟨Z237,Z4682,Z237,Z237⟩,⟨Z1180,Z5553,Z1180,Z1180⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z7167 u46 46) u111 111),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4893 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u96 Z1432 96),Z6042,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z7473 u64 64) u128 128),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3506⟩,⟨⟨Z748,(R (R Z5211 u27 27) u91 91),Z748,Z748⟩,⟨(R u65 Z1692 65),(R Z6727 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2710,(R Z7779 u111 111),Z2710,Z2710⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4334 u27 27) u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5443 u27 27) u91 91),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u104 Z1963 104),Z6999,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z2930 121)⟩,⟨⟨Z327,(R (R Z4744 u15 15) u78 78),Z327,Z327⟩,⟨(R u96 Z1226 96),Z5675,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2224,Z7250,Z2224,Z2224⟩,Z3317⟩,⟨⟨(R u4 Z561 4),(R Z4949 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,(R Z6218 u46 46),Z1476,Z1476⟩,⟨Z2576,(R (R Z7577 u64 64) u128 128),Z2576,Z2576⟩,Z3589⟩,⟨⟨(R u96 Z794 96),Z5252,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1765,Z6764,Z1765,Z1765⟩,⟨(R u117 Z2737 117),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4367 u27 27) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1116 86),(R (R Z5476 u27 27) u91 91),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u104 Z2013 104),Z7063,(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1300,Z5751,Z1300,Z1300⟩,⟨(R u42 Z2256 42),(R (R Z7352 u64 64) u128 128),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3382⟩,⟨⟨(R Z620 u15 15),(R Z4993 u15 15),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u86 Z1531 86),Z6354,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2639,Z7671,Z2639,Z2639⟩,Z3684⟩,⟨⟨(R Z887 u22 22),Z5306,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1814,(R Z6814 u46 46),Z1814,Z1814⟩,(R u53 Z2759 53),(R (R (R Z3992 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4119 u15 15),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z968 u91 91),Z5359,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1864 68),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u1 Z186 1),Z4599,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1158,Z5525,Z1158,Z1158⟩,⟨(R u104 Z2079 104),Z7123,(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3088⟩,⟨⟨Z440,(R Z4856 u78 78),Z440,Z440⟩,⟨Z1337,Z5962,Z1337,Z1337⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R Z7443 u64 64) u128 128),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3458⟩,⟨⟨(R Z675 u46 46),(R Z5048 u15 15),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 Z1644 96),(R Z6678 u111 111),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2693,(R Z7744 u46 46),Z2693,Z2693⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4303,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z5411,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R (R Z6945 u64 64) u128 128),Z1924,Z1924⟩,(R u104 Z2895 104)⟩,⟨⟨(R Z251 u22 22),Z4694,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5568,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z7173,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,Z3211⟩,⟨⟨(R Z540 u91 91),(R Z4898 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1438 96),Z6110,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u104 Z2491 104),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3546⟩,⟨⟨(R Z756 u111 111),(R (R Z5217 u27 27) u91 91),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1706,Z6735,Z1706,Z1706⟩,⟨Z2716,(R (R Z7802 u64 64) u128 128),Z2716,Z2716⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4342 u27 27) u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5450 u27 27) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,(R (R Z7015 u64 64) u128 128),Z1968,Z1968⟩,(R u121 Z2936 121)⟩,⟨⟨Z332,(R (R Z4750 u15 15) u78 78),Z332,Z332⟩,⟨(R u57 Z1253 57),Z5701,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2236 u111 111),(R (R Z7264 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3331⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4955 u15 15) u27 27) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1495 u125 125),Z6254,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2600,(R (R Z7604 u64 64) u128 128),Z2600,Z2600⟩,Z3613⟩,⟨⟨Z811,Z5262,Z811,Z811⟩,⟨Z1788,(R (R Z6778 u64 64) u128 128),Z1788,Z1788⟩,(R u117 Z2742 117),Z3879⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4396,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1120 86),(R (R Z5488 u27 27) u91 91),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u104 Z2059 104),Z7070,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1313 u58 58),Z5813,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2274,(R (R Z7382 u64 64) u128 128),Z2274,Z2274⟩,Z3390⟩,⟨⟨Z639,(R Z5003 u15 15),Z639,Z639⟩,⟨(R u96 Z1581 96),(R (R Z6446 u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2659,(R (R (R Z7686 u64 64) u111 111) u128 128),Z2659,Z2659⟩,Z3719⟩,⟨⟨(R u86 Z897 86),(R (R Z5316 u27 27) u91 91),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1818,(R Z6825 u46 46),Z1818,Z1818⟩,(R u117 (R u86 Z2783 86) 117),(R Z4034 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4196 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z5369,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1881 53),Z6896,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z208 65),Z4609,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1163,Z5531,Z1163,Z1163⟩,⟨Z2083,(R Z7133 u46 46),Z2083,Z2083⟩,Z3098⟩,⟨⟨(R Z487 u78 78),(R Z4873 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1394,Z5978,Z1394,Z1394⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z7451,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3472⟩,⟨⟨Z733,Z5194,Z733,Z733⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R (R Z6697 u46 46) u64 64) u128 128),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2699,(R (R Z7753 u64 64) u128 128),Z2699,Z2699⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4316 u27 27) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5420 u27 27) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1949 u46 46),Z6969,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R Z2907 u128 128)⟩,⟨⟨(R Z276 u78 78),Z4725,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u86 Z1212 86),Z5574,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2194,(R Z7198 u46 46),Z2194,Z2194⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z545 u91 91),(R Z4926 u15 15),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1448,Z6130,Z1448,Z1448⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z7530 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3566⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5224,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1735,Z6740,Z1735,Z1735⟩,⟨(R u53 Z2722 53),(R (R Z7826 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4346 u27 27) u91 91),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z1103 86),(R (R Z5457 u27 27) u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1995,(R (R (R Z7035 u64 64) u111 111) u128 128),Z1995,Z1995⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z339 4),(R Z4792 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),Z5720,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2240 u111 111),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3352⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4961 u15 15) u27 27) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1499 u125 125),Z6310,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2608,(R (R Z7632 u64 64) u128 128),Z2608,Z2608⟩,Z3642⟩,⟨⟨(R u65 Z845 65),Z5278,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1796,Z6783,Z1796,Z1796⟩,(R u117 Z2748 117),Z3883⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4418,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1126 86),(R (R Z5493 u27 27) u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u104 Z2064 104),(R Z7078 u46 46),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u1 Z389 1),(R Z4822 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1319,Z5843,Z1319,Z1319⟩,⟨Z2285,(R (R (R Z7396 u64 64) u111 111) u128 128),Z2285,Z2285⟩,Z3418⟩,⟨⟨(R u109 Z645 109),(R Z5009 u15 15),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1588 96),(R Z6478 u46 46),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2665,(R (R Z7711 u64 64) u128 128),Z2665,Z2665⟩,Z3729⟩,⟨⟨Z905,(R (R Z5322 u27 27) u91 91),Z905,Z905⟩,⟨(R u4 Z1833 4),(R (R Z6838 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2806,(R Z4056 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4242,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),Z5385,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),Z6902,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2848 117)⟩,⟨⟨(R u65 Z218 65),Z4650,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,Z5538,Z1176,Z1176⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z7144 u64 64) u128 128),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3102⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4888 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1418 u27 27),(R Z6014 u46 46),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2418,Z7466,Z2418,Z2418⟩,Z3500⟩,⟨⟨Z739,Z5205,Z739,Z739⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6710 u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2705,(R (R Z7763 u46 46) u111 111),Z2705,Z2705⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4325 u27 27) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5426 u27 27) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 Z1954 104),Z6980,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u57 Z2926 57)⟩,⟨⟨Z315,(R (R (R (R Z4736 u15 15) u27 27) u78 78) u91 91),Z315,Z315⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5657,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2210,(R (R Z7237 u64 64) u128 128),Z2210,Z2210⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4937 u15 15) u27 27) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1470 u61 61),(R (R Z6166 u64 64) u128 128),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7566 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3582⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5232,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1761,Z6746,Z1761,Z1761⟩,⟨(R u53 Z2729 53),(R (R Z7832 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4358 u27 27) u91 91),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u86 Z1108 86),(R (R Z5461 u27 27) u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u104 Z2004 104),Z7048,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1288,Z5735,Z1288,Z1288⟩,⟨(R u42 Z2245 42),Z7302,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3359⟩,⟨⟨(R u68 Z590 68),(R Z4968 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u62 Z1510 62),(R Z6338 u111 111),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2613,(R (R Z7659 u64 64) u128 128),Z2613,Z2613⟩,Z3651⟩,⟨⟨Z859,Z5297,Z859,Z859⟩,⟨Z1803,Z6791,Z1803,Z1803⟩,(R u53 Z2754 53),Z3963⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4492,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1130,(R (R Z5498 u27 27) u91 91),Z1130,Z1130⟩,⟨(R u104 Z2068 104),(R (R Z7094 u64 64) u128 128),(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R Z3050 u91 91)⟩,⟨⟨(R u65 Z418 65),(R Z4843 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1327,Z5853,Z1327,Z1327⟩,⟨(R Z2291 u106 106),(R (R Z7422 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3427⟩,⟨⟨Z655,(R Z5026 u15 15),Z655,Z655⟩,⟨(R Z1605 u91 91),(R (R Z6566 u64 64) u128 128),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2671,(R Z7724 u111 111),Z2671,Z2671⟩,Z3756⟩,⟨⟨(R Z938 u27 27),Z5329,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6846,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,(R u53 Z2810 53),(R (R (R Z4064 u15 15) u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30007 ok30007)
