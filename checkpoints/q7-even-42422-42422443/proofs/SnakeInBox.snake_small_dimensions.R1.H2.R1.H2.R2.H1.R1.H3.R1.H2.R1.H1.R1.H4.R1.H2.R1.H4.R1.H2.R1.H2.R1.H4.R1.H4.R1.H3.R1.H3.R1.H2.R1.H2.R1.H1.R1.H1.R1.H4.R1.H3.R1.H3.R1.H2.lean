import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s25161 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064484343862) (lf 90117) (lf 90117)) (node (lf 12550758539) (lf 1026932871938129996) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 6789194530728616263694) (lf 114912724033677) (lf 114912724033677)) (lf 7986815033)) (node (node (lf 1138699) (lf 131950455947354) (lf 1138699) (lf 1138699)) (node (lf 99517816152213) (lf 1022420478901846028) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 8117360110635189665818) (lf 1810525) (lf 1810525)) (lf 3162391)) (node (node (lf 10268876947) (lf 138546787303468) (lf 10268876947) (lf 10268876947)) (node (lf 105016045559963) (lf 1022418281489170468) (lf 105016045559963) (lf 105016045559963)) (node (lf 7584161893) (lf 6936804530807277813808) (lf 7584161893) (lf 7584161893)) (lf 3178833)) (node (node (lf 1237135) (lf 8855355989767643299894) (lf 1237135) (lf 1237135)) (node (lf 8412634141899923931268) (lf 140750105632828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927759) (lf 8117450202418946539582) (lf 7449927759) (lf 7449927759)) (lf 3473789))) (node (node (node (lf 1597575) (lf 102263641784378) (lf 1597575) (lf 1597575)) (node (lf 2886000655) (lf 8456421454) (lf 2886000655) (lf 2886000655)) (node (lf 1712209) (lf 792714901499150356) (lf 1712209) (lf 1712209)) (lf 1711436586065559612)) (node (node (lf 42334217707533) (lf 1080990363466727526) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 1022431474152505358) (lf 1499191) (lf 1499191)) (node (lf 17248788697) (lf 972874282441244704) (lf 17248788697) (lf 17248788697)) (lf 3260709)) (node (node (lf 3825410071) (lf 819754093462863924) (lf 3825410071) (lf 3825410071)) (node (lf 68723570810925) (lf 1022435873809694758) (lf 68723570810925) (lf 68723570810925)) (node (lf 1080992019110232232) (lf 7674701315354766327856) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3440987)) (node (node (lf 55528894341157) (lf 1026920779055136822) (lf 55528894341157) (lf 55528894341157)) (node (lf 126457193447558) (lf 1044959921408114758) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507191877809) (lf 1153040265822011472) (lf 132507191877809) (lf 132507191877809)) (lf 102263507337260))) (node (node (node (lf 1105927) (lf 112159246434380) (lf 1105927) (lf 1105927)) (node (lf 11879645328) (lf 125352782102614) (lf 11879645328) (lf 11879645328)) (node (lf 6241853523) (lf 8117396136133673811988) (lf 6241853523) (lf 6241853523)) (lf 14093884496544902529086)) (node (node (lf 5435957263) (lf 98961818288172) (lf 5435957263) (lf 5435957263)) (node (lf 135801968320663) (lf 846759199962005526) (lf 135801968320663) (lf 135801968320663)) (node (lf 13134568224772871192612) (lf 140750776483872) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3391797)) (node (node (lf 50031738707987) (lf 8486421107193269551156) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325111) (lf 990888681689284656) (lf 12819325111) (lf 12819325111)) (node (lf 1941675) (lf 1153049059767681072) (lf 1941675) (lf 1941675)) (lf 3342697)) (node (node (lf 127005875298467) (lf 1080966172667134010) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399365) (lf 6493920523659648335884) (lf 14027399365) (lf 14027399365)) (lf 974931) (lf 8456077317))) (node (node (node (lf 1106053) (lf 138547525812302) (lf 1106053) (lf 1106053)) (node (lf 12148170899) (lf 1080989263351119972) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788998) (lf 7969822184643240591382) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3293449)) (node (node (lf 1812127763) (lf 102263037575212) (lf 1812127763) (lf 1812127763)) (node (lf 466969) (lf 124805710135328) (lf 466969) (lf 466969)) (node (lf 135805726957799) (lf 1153024869706203172) (lf 135805726957799) (lf 135805726957799)) (lf 3473729)) (node (node (lf 12684796045) (lf 8855464075059188760628) (lf 12684796045) (lf 12684796045)) (node (lf 4765294659) (lf 140749837197368) (lf 4765294659) (lf 4765294659)) (node (lf 7315693613) (lf 1153035866164822072) (lf 7315693613) (lf 7315693613)) (lf 3424627)) (node (node (lf 7046897705) (lf 1026922978078392378) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140427) (lf 1153042460281896972) (lf 51132727140427) (lf 51132727140427)) (lf 16980549861) (lf 1026919677798285317)))) (node (node (node (node (lf 155655) (lf 1026920779659116598) (lf 155655) (lf 155655)) (node (lf 33538393350181) (lf 8486529206778466173004) (lf 33538393350181) (lf 33538393350181)) (node (lf 8117504253868195217548) (lf 7010591488410552565774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 206716105719864)) (node (node (lf 1812062219) (lf 9060728922) (lf 1812062219) (lf 1812062219)) (node (lf 101716973625493) (lf 1022435872064864268) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369933) (lf 1153022670011826202) (lf 8389369933) (lf 8389369933)) (lf 3293463)) (node (node (lf 1237015) (lf 131948912263212) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 1022425978070679588) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7047258153) (lf 7969822198936891752496) (lf 7047258153) (lf 7047258153)) (lf 3342673)) (node (node (lf 158331889188880) (lf 1026920777310126134) (lf 158331889188880) (lf 158331889188880)) (node (lf 1630279) (lf 1022431477373730878) (lf 1630279) (lf 1630279)) (node (lf 909391) (lf 1153040264614051902) (lf 909391) (lf 909391)) (lf 3383707))) (node (node (node (lf 1335443) (lf 1080966172666970117) (lf 1335443) (lf 1335443)) (node (lf 11142328850567661961230) (lf 138546787336270) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 12396716465226540187664) (lf 140747420729364) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 141304224719037)) (node (node (lf 9887797121270329483268) (lf 126452293746695) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34638307581975) (lf 140754333843470) (lf 34638307581975) (lf 34638307581975)) (node (lf 827491) (lf 891813885987192864) (lf 827491) (lf 827491)) (lf 3309863)) (node (node (lf 5972893717) (lf 9297978767246163886132) (lf 5972893717) (lf 5972893717)) (node (lf 16980091061) (lf 828759095103651888) (lf 16980091061) (lf 16980091061)) (node (lf 893003) (lf 1153025970023153712) (lf 893003) (lf 893003)) (lf 3318163)) (node (node (lf 125906229436579) (lf 1080963974583681078) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 1022438075651555408) (lf 5973286983) (lf 5973286983)) (node (lf 132507057660081) (lf 1153042465382170712) (lf 132507057660081) (lf 132507057660081)) (lf 9060401196))) (node (node (node (lf 581639) (lf 1035940073541779532) (lf 581639) (lf 581639)) (node (lf 131953274978448) (lf 131949851967574) (lf 131953274978448) (lf 131953274978448)) (node (lf 6241804309) (lf 1153030366190682132) (lf 6241804309) (lf 6241804309)) (lf 3187075)) (node (node (lf 3288604689) (lf 1080962874132037676) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 1022438071759241238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108474179749) (lf 1044956066809085984) (lf 128108474179749) (lf 128108474179749)) (lf 3408183)) (node (node (lf 1269907) (lf 98962086936628) (lf 1269907) (lf 1269907)) (node (lf 4228325409) (lf 140752723509296) (lf 4228325409) (lf 4228325409)) (node (lf 1859787) (lf 1153024871048380472) (lf 1859787) (lf 1859787)) (lf 3457387)) (node (node (lf 1035927981128999046) (lf 1026922976333447226) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15638077641) (lf 6789194529629104635916) (lf 15638077641) (lf 15638077641)) (lf 679987) (lf 819754097153851444))) (node (node (node (lf 1646727) (lf 125353251864662) (lf 1646727) (lf 1646727)) (node (lf 12550824099) (lf 1135033558391292006) (lf 12550824099) (lf 12550824099)) (node (lf 729175) (lf 1153025968278323222) (lf 729175) (lf 729175)) (lf 3260685)) (node (node (lf 10134659219) (lf 1026932871938015276) (lf 10134659219) (lf 10134659219)) (node (lf 101717040857256) (lf 103360737280032) (lf 101717040857256) (lf 101717040857256)) (node (lf 128108608413863) (lf 1153049058962374692) (lf 128108608413863) (lf 128108608413863)) (lf 3195205)) (node (node (lf 103364428988556) (lf 1035926878798266420) (lf 103364428988556) (lf 103364428988556)) (node (lf 13624729795) (lf 1022421581634715708) (lf 13624729795) (lf 13624729795)) (node (lf 16175177957) (lf 8560280143281303289912) (lf 16175177957) (lf 16175177957)) (lf 3375481)) (node (node (lf 15637749927) (lf 1080966173606936634) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140421) (lf 6789077437138304417806) (lf 51132727140421) (lf 51132727140421)) (lf 1040503) (lf 1080962875541815348)))) (node (node (node (node (lf 286739) (lf 1135007169977434117) (lf 286739) (lf 286739)) (node (lf 59926403915789) (lf 9298194953222417596492) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 1153029266276384782) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1040507)) (node (node (lf 9597722763) (lf 1135032458745249797) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460757) (lf 124804099473422) (lf 134702859460757) (lf 134702859460757)) (node (lf 16980353229) (lf 1153030366593335322) (lf 16980353229) (lf 16980353229)) (lf 3178785)) (node (node (lf 10256777044238889312262) (lf 1135032458745249836) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094124077) (lf 140752723410980) (lf 4094124077) (lf 4094124077)) (node (lf 132506789404901) (lf 7010609521500759752752) (lf 132506789404901) (lf 132506789404901)) (lf 3473749)) (node (node (lf 12013838499) (lf 100061598629942) (lf 12013838499) (lf 12013838499)) (node (lf 56630151012419) (lf 1022425980218163268) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129454063665) (lf 1153030369411907652) (lf 62129454063665) (lf 62129454063665)) (lf 3506559))) (node (node (node (lf 106501) (lf 1135009369605242938) (lf 106501) (lf 106501)) (node (lf 401453) (lf 126452293746766) (lf 401453) (lf 401453)) (node (lf 16174948557) (lf 7231916391796985692180) (lf 16174948557) (lf 16174948557)) (lf 9445872513900345131196)) (node (node (lf 1171471) (lf 131950321844336) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 846758100450377748) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876195) (lf 140749836845088) (lf 1876195) (lf 1876195)) (lf 3440941)) (node (node (lf 10268893333) (lf 8412553066105004310580) (lf 10268893333) (lf 10268893333)) (node (lf 516155) (lf 1022420481317765168) (lf 516155) (lf 516155)) (node (lf 909355) (lf 7969930285327948841008) (lf 909355) (lf 909355)) (lf 3424613)) (node (node (lf 8412526037914533249156) (lf 8412634134196832010298) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 1044959922616074328) (lf 7047028805) (lf 7047028805)) (lf 141303419117745) (lf 126452763508780))) (node (node (node (lf 1630343) (lf 112158642372615) (lf 1630343) (lf 1630343)) (node (lf 3959857203) (lf 1135033558256894042) (lf 3959857203) (lf 3959857203)) (node (lf 6241689621) (lf 936831191234117654) (lf 6241689621) (lf 6241689621)) (lf 3482023)) (node (node (lf 11879456911) (lf 1026920777309929516) (lf 11879456911) (lf 11879456911)) (node (lf 3825655861) (lf 828747000475746330) (lf 3825655861) (lf 3825655861)) (node (lf 8707908163813707907236) (lf 6789194542823244169252) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440955)) (node (node (lf 12550627467) (lf 98964502855732) (lf 12550627467) (lf 12550627467)) (node (lf 4094042145) (lf 855785090914435128) (lf 4094042145) (lf 4094042145)) (node (lf 9224444023323630321834) (lf 8117423177522647384120) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375473)) (node (node (lf 3288670247) (lf 102263037804602) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 7969786150348663422988) (lf 5302231115) (lf 5302231115)) (lf 2007219) (lf 918833288956182580))) (node (node (node (lf 1646725) (lf 131950455947350) (lf 1646725) (lf 1646725)) (node (lf 29140480991253) (lf 1022399588180606988) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564262040) (lf 7969930271034297679894) (lf 14564262040) (lf 14564262040)) (lf 3211535)) (node (node (lf 10403111059) (lf 5772001324) (lf 10403111059) (lf 10403111059)) (node (lf 101716906541208) (lf 124807857881120) (lf 101716906541208) (lf 101716906541208)) (node (lf 8781695141208057757862) (lf 1153018272770555942) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342661)) (node (node (lf 120958896734348) (lf 837769592289312822) (lf 120958896734348) (lf 120958896734348)) (node (lf 6778560579) (lf 936852083230507068) (lf 6778560579) (lf 6778560579)) (node (lf 15906676941) (lf 8117450201319434911804) (lf 15906676941) (lf 15906676941)) (lf 3473785)) (node (node (lf 12416589993) (lf 1135019264605536332) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 792711602964267022) (lf 51132458639373) (lf 51132458639373)) (lf 8523800679) (lf 1135006071204577332)))) (node (node (node (node (lf 1597573) (lf 100064484638774) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 1135019264740130892) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920481182758551622) (lf 1153042460416114702) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2056379)) (node (node (lf 10403045515) (lf 125352782102533) (lf 10403045515) (lf 10403045515)) (node (lf 9002857885867424759956) (lf 1022418280012775438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777873) (lf 891802890870751264) (lf 1777873) (lf 1777873)) (lf 3326241)) (node (node (lf 819738705199775878) (lf 1135039055815114796) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 68723570860077) (lf 1022420480646676518) (lf 68723570860077) (lf 68723570860077)) (node (lf 1080992019110461640) (lf 7969840213335401267248) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424599)) (node (node (lf 55528357404707) (lf 1135007169977729078) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217821732469624815622) (lf 1044959921273897028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13577312604388730732592) (lf 1153035867104346182) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 9060728837))) (node (node (node (lf 1155205) (lf 102263037575175) (lf 1155205) (lf 1155205)) (node (lf 925745) (lf 138546787336278) (lf 925745) (lf 925745)) (node (lf 712787) (lf 1153018271562596372) (lf 712787) (lf 712787)) (lf 1720444884832141422)) (node (node (lf 1187857) (lf 138546921832455) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 1044959918052671508) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876069) (lf 936853181466918944) (lf 1876069) (lf 1876069)) (lf 3408175)) (node (node (lf 14563877013) (lf 837768495193604148) (lf 14563877013) (lf 14563877013)) (node (lf 1040447) (lf 1022421580829409328) (lf 1040447) (lf 1040447)) (node (lf 109412288176133264657432618) (lf 8560262124484747264048) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359079)) (node (node (lf 3691323431) (lf 918836587021303866) (lf 3691323431) (lf 3691323431)) (node (lf 13490512069) (lf 140753059471464) (lf 13490512069) (lf 13490512069)) (lf 9445818464107209818288) (lf 131950455947308))) (node (node (node (lf 598033) (lf 125353386082382) (lf 598033) (lf 598033)) (node (lf 3959840787) (lf 138546921832538) (lf 3959840787) (lf 3959840787)) (node (lf 1531274456344330260) (lf 8117360108436166410262) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 3178761)) (node (node (lf 14027202705) (lf 102260621656108) (lf 14027202705) (lf 14027202705)) (node (lf 466999) (lf 1022424877887946778) (lf 466999) (lf 466999)) (node (lf 57731273252903) (lf 1153018272636338212) (lf 57731273252903) (lf 57731273252903)) (lf 3350935)) (node (node (lf 14832328853) (lf 1080962874132348980) (lf 14832328853) (lf 14832328853)) (node (lf 1441185969645944864) (lf 1022435875017654328) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 7584194637) (lf 8117450199120411656248) (lf 7584194637) (lf 7584194637)) (lf 3482023)) (node (node (lf 3825541157) (lf 102263037837370) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 1153024868095590412) (lf 13758980291) (lf 13758980291)) (lf 2056419) (lf 98962086723589))) (node (node (node (lf 1384601) (lf 8926511190) (lf 1384601) (lf 1384601)) (node (lf 33538661720085) (lf 1022413881831981068) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696388745191374874) (lf 828746997589868570) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3227925)) (node (node (lf 14161240211) (lf 8456355884) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 127558583386144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274597) (lf 1153024869840420902) (lf 7047274597) (lf 7047274597)) (lf 3342663)) (node (node (lf 12819062927) (lf 837769594705231926) (lf 12819062927) (lf 12819062927)) (node (lf 112713432342723) (lf 990895278759051324) (lf 112713432342723) (lf 112713432342723)) (node (lf 8523751535) (lf 1153040264479834172) (lf 8523751535) (lf 8523751535)) (lf 3375485)) (node (node (lf 368683) (lf 1035940071327055948) (lf 368683) (lf 368683)) (node (lf 114912724082829) (lf 140747018076174) (lf 114912724082829) (lf 114912724082829)) (lf 7986798647) (lf 98965107228724))))) (node (node (node (node (node (lf 155653) (lf 1026920777309929477) (lf 155653) (lf 155653)) (node (lf 102266058326154) (lf 1080976068271882316) (lf 102266058326154) (lf 102266058326154)) (node (lf 121510062301325) (lf 6936768483318561112078) (lf 121510062301325) (lf 121510062301325)) (lf 7986683961)) (node (node (lf 1006739467) (lf 138547525812314) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 1022424876948422668) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241869901) (lf 1153018271965249562) (lf 6241869901) (lf 6241869901)) (lf 3211543)) (node (node (lf 12147925139) (lf 8456421420) (lf 12147925139) (lf 12147925139)) (node (lf 9224227824150620029098) (lf 846766896543399972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 62129454227529) (lf 7231952435987167510576) (lf 62129454227529) (lf 62129454227529)) (lf 3211601)) (node (node (lf 1564823) (lf 9298077847537477845046) (lf 1564823) (lf 1564823)) (node (lf 1026930679425286276) (lf 140752723607612) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909415) (lf 1153029269497610302) (lf 909415) (lf 909415)) (lf 3506557))) (node (node (node (lf 1204363) (lf 102263641817146) (lf 1204363) (lf 1204363)) (node (lf 4228177935) (lf 125351037190222) (lf 4228177935) (lf 4228177935)) (node (lf 62127843434573) (lf 891794094777696276) (lf 62127843434573) (lf 62127843434573)) (lf 14020088513050138345532)) (node (node (lf 9887652990688889487364) (lf 1135033558995271782) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638441930775) (lf 1022435872199081998) (lf 34638441930775) (lf 34638441930775)) (node (lf 17248788689) (lf 990888681219162144) (lf 17248788689) (lf 17248788689)) (lf 3309861)) (node (node (lf 5972893719) (lf 819754094268170292) (lf 5972893719) (lf 5972893719)) (node (lf 12685107381) (lf 1022438072832983078) (lf 12685107381) (lf 12685107381)) (node (lf 1080992018976014504) (lf 7969849220534656024624) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3473755)) (node (node (lf 88253503491431971867082756) (lf 9298194941127789690934) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 140750776721478) (lf 1646665) (lf 1646665)) (node (lf 132507057856721) (lf 8560280156475442823248) (lf 132507057856721) (lf 132507057856721)) (lf 112159112134700))) (node (node (node (lf 122887) (lf 112159112249420) (lf 122887) (lf 122887)) (node (lf 16107577512) (lf 1135033558256894038) (lf 16107577512) (lf 16107577512)) (node (lf 5973368901) (lf 1153022669609173012) (lf 5973368901) (lf 5973368901)) (lf 17249050865)) (node (node (lf 2214731789) (lf 98962086723628) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 1022424877619511318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 130307766132933) (lf 140751447654432) (lf 130307766132933) (lf 130307766132933)) (lf 3424565)) (node (node (lf 50031738707979) (lf 8855355988668131672116) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819316918) (lf 1022438073504071728) (lf 12819316918) (lf 12819316918)) (node (lf 1958115) (lf 7010609525898806263864) (lf 1958115) (lf 1958115)) (lf 3359083)) (node (node (lf 819747502366670982) (lf 1135009369000886330) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14564270277) (lf 936825693675978764) (lf 14564270277) (lf 14564270277)) (lf 974899) (lf 8926511148))) (node (node (node (lf 1187975) (lf 9060728910) (lf 1187975) (lf 1187975)) (node (lf 12550856883) (lf 1135032458879664228) (lf 12550856883) (lf 12550856883)) (node (lf 12618104419557713788950) (lf 8117396137233185439766) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3326217)) (node (node (lf 3422740499) (lf 112155421147180) (lf 3422740499) (lf 3422740499)) (node (lf 101717107974313) (lf 124806381305888) (lf 101717107974313) (lf 101717107974313)) (node (lf 131407277777095) (lf 1153025969217847332) (lf 131407277777095) (lf 131407277777095)) (lf 3522881)) (node (node (lf 14832279693) (lf 1026919679543509044) (lf 14832279693) (lf 14832279693)) (node (lf 13356277955) (lf 140752723574840) (lf 13356277955) (lf 13356277955)) (node (lf 8389501005) (lf 8117540271112959230008) (lf 8389501005) (lf 8389501005)) (lf 3473779)) (node (node (lf 11342766245) (lf 9298194943326812946490) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921869) (lf 666610812324053006) (lf 44535388921869) (lf 44535388921869)) (lf 16980549813) (lf 1026919680013271092)))) (node (node (node (node (lf 155659) (lf 1035927978779656246) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 8855464088253328293964) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 7674674275065304383502) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 206716105588792)) (node (node (lf 2885804043) (lf 1035953267681312868) (lf 2885804043) (lf 2885804043)) (node (lf 134702591025317) (lf 1022438071088152588) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353229) (lf 8117414153830718210074) (lf 16980353229) (lf 16980353229)) (lf 3326231)) (node (node (lf 10256632912558071889926) (lf 138546787336236) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9224227823600260169882) (lf 1022431475628900388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7584161865) (lf 8117396151526836600880) (lf 7584161865) (lf 7584161865)) (lf 3375445)) (node (node (lf 2617548835) (lf 1080963973643878454) (lf 2617548835) (lf 2617548835)) (node (lf 56629748359235) (lf 990896378270679102) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175194343) (lf 1153042463637340222) (lf 16175194343) (lf 16175194343)) (lf 3408255))) (node (node (node (lf 1597587) (lf 1080966174076698682) (lf 1597587) (lf 1597587)) (node (lf 11142328850567661928462) (lf 8456454222) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 12396716465226405969936) (lf 7231862348601457147924) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 141304224653501)) (node (node (lf 13758472331) (lf 126452897923174) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855654) (lf 124804502126612) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843875) (lf 936849882931986464) (lf 843875) (lf 843875)) (lf 3326247)) (node (node (lf 3825475609) (lf 819754096684089396) (lf 3825475609) (lf 3825475609)) (node (lf 138551150198964) (lf 1022418282294476848) (lf 138551150198964) (lf 138551150198964)) (node (lf 892971) (lf 8117450194722365145136) (lf 892971) (lf 892971)) (lf 3514795)) (node (node (lf 125906229469349) (lf 1135007170112225334) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028807) (lf 1044959922079203408) (lf 7047028807) (lf 7047028807)) (node (lf 141303419314385) (lf 1153049062720471132) (lf 141303419314385) (lf 141303419314385)) (lf 8926216236))) (node (node (node (lf 1171591) (lf 1135019265344110668) (lf 1171591) (lf 1171591)) (node (lf 131953274978448) (lf 138546921832534) (lf 131953274978448) (lf 131953274978448)) (node (lf 6241853509) (lf 1153042460818767892) (lf 6241853509) (lf 6241853509)) (lf 3195139)) (node (node (lf 5436088337) (lf 1135006070465789996) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 1044959918186889238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705543946405) (lf 140752253059104) (lf 134705543946405) (lf 134705543946405)) (lf 3424567)) (node (node (lf 1269899) (lf 1026919677798498356) (lf 1269899) (lf 1269899)) (node (lf 4228259873) (lf 140749300523056) (lf 4228259873) (lf 4228259873)) (node (lf 1859755) (lf 7305766438277950718008) (lf 1859755) (lf 1859755)) (lf 3506539)) (node (node (lf 1035927981061849222) (lf 1035930175722405946) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638143177) (lf 6936768482219049484300) (lf 15638143177) (lf 15638143177)) (lf 13651140118577370775602) (lf 819754097288069172))) (node (node (node (lf 1187973) (lf 125351037157383) (lf 1187973) (lf 1187973)) (node (lf 12550824083) (lf 1135039055949430896) (lf 12550824083) (lf 12550824083)) (node (lf 5973401673) (lf 1153029266813255702) (lf 5973401673) (lf 5973401673)) (lf 3293453)) (node (node (lf 10403094675) (lf 1080976068271767596) (lf 10403094675) (lf 10403094675)) (node (lf 101717040857240) (lf 124807186710560) (lf 101717040857240) (lf 101717040857240)) (node (lf 135805189808295) (lf 6789194543922755797030) (lf 135805189808295) (lf 135805189808295)) (lf 3227973)) (node (node (lf 120956615032972) (lf 1080962875072053300) (lf 120956615032972) (lf 120956615032972)) (node (lf 14161600707) (lf 882808887701962812) (lf 14161600707) (lf 14161600707)) (node (lf 16980517101) (lf 1153042463234687032) (lf 16980517101) (lf 16980517101)) (lf 3408249)) (node (node (lf 11879653541) (lf 1135009369135480890) (lf 11879653541) (lf 11879653541)) (node (lf 59928820162629) (lf 7969669057857863204878) (lf 59928820162629) (lf 59928820162629)) (lf 974951) (lf 1080962874132037639)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135007170581987382) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723149) (lf 1035940072937799756) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523139599) (lf 1153030365788028942) (lf 44535523139599) (lf 44535523139599)) (lf 1007707)) (node (node (lf 10403029131) (lf 1135032459349426276) (lf 10403029131) (lf 10403029131)) (node (lf 134702322458773) (lf 1022407284896333838) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810649) (lf 1153035864151556122) (lf 1810649) (lf 1810649)) (lf 3211553)) (node (node (lf 100615582834835) (lf 125352782102572) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107771) (lf 1022413883576811558) (lf 8389107771) (lf 8389107771)) (node (lf 132506789404841) (lf 7231970450385677025328) (lf 132506789404841) (lf 132506789404841)) (lf 3490133)) (node (node (lf 11476983971) (lf 1026920777310191670) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 1022431477776384068) (lf 56630687948871) (lf 56630687948871)) (node (lf 13577312605488510992464) (lf 1153035866970128452) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539327))) (node (node (node (lf 172037) (lf 1135009369000722439) (lf 172037) (lf 172037)) (node (lf 7583703085) (lf 131949851967566) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 7674638249566820237332) (lf 16174948553) (lf 16174948553)) (lf 9445872513900345000124)) (node (node (lf 5301739535) (lf 131950456062064) (lf 5301739535) (lf 5301739535)) (node (lf 105015777091751) (lf 1022424877485293588) (lf 105015777091751) (lf 105015777091751)) (node (lf 1892579) (lf 990895278289027104) (lf 1892579) (lf 1892579)) (lf 3457325)) (node (node (lf 12416393367) (lf 8486340042399976734772) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 846773495223779376) (lf 8523341883) (lf 8523341883)) (node (lf 811083) (lf 8117504237917893689392) (lf 811083) (lf 811083)) (lf 3457381)) (node (node (lf 1026919682161262724) (lf 8486421110491804434490) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973352521) (lf 140752723837016) (lf 5973352521) (lf 5973352521)) (lf 9445818464107210014928) (lf 126452897726508))) (node (node (node (lf 204807) (lf 112159246762060) (lf 204807) (lf 204807)) (node (lf 3959873587) (lf 126452293746778) (lf 3959873587) (lf 3959873587)) (node (lf 1531274456747098180) (lf 972859988789952534) (lf 1531274456747098180) (lf 1531274456747098180)) (lf 3514795)) (node (node (lf 14026940559) (lf 1135007169977434156) (lf 14026940559) (lf 14026940559)) (node (lf 31339772813353) (lf 1022418280818081818) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003056068993060733092) (lf 6936768495413189017636) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473723)) (node (node (lf 12550627467) (lf 1135006070466068532) (lf 12550627467) (lf 12550627467)) (node (lf 3825606689) (lf 1022421581366280248) (lf 3825606689) (lf 3825606689)) (node (lf 1941613) (lf 8560145035292481929272) (lf 1941613) (lf 1941613)) (lf 3408241)) (node (node (lf 3825541159) (lf 1035930175722438714) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 1153018271025725452) (lf 6107537483) (lf 6107537483)) (lf 2023651) (lf 98965106835508))) (node (node (node (lf 1253521) (lf 138546787303429) (lf 1253521) (lf 1253521)) (node (lf 33538930286629) (lf 1022401787203895308) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398278171) (lf 1153035863883120662) (lf 51133398278171) (lf 51133398278171)) (lf 3244303)) (node (node (lf 12013723795) (lf 6040436780) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 124808529051680) (lf 1531963) (lf 1531963)) (node (lf 9076843046387410583718) (lf 7010591501604692099110) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162439)) (node (node (lf 10403111055) (lf 8412553067204515938358) (lf 10403111055) (lf 10403111055)) (node (lf 6778593349) (lf 1022431477239513148) (lf 6778593349) (lf 6778593349)) (node (lf 16980484301) (lf 1153029269363392572) (lf 16980484301) (lf 16980484301)) (lf 3539321)) (node (node (lf 15637815465) (lf 112158642389068) (lf 15637815465) (lf 15637815465)) (node (lf 59929625468941) (lf 828740400520101902) (lf 59929625468941) (lf 59929625468941)) (lf 8523800663) (lf 98964502642693)))) (node (node (node (node (lf 1138823) (lf 100064014286855) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307602444) (lf 6040502350) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920481182758551566) (lf 1153049057485979662) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2072701)) (node (node (lf 13624270987) (lf 125353252077668) (lf 13624270987) (lf 13624270987)) (node (lf 9002839869819446395028) (lf 846754801915494414) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2105561) (lf 972868784883023904) (lf 2105561) (lf 2105561)) (lf 3178789)) (node (node (lf 1253401) (lf 131949851967532) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 1022421580158320678) (lf 4094074925) (lf 4094074925)) (node (lf 1080992019110461608) (lf 8117414165925346115632) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473751)) (node (node (lf 29140078370853) (lf 100064014581814) (lf 29140078370853) (lf 29140078370853)) (node (lf 109964519030918) (lf 140752723673156) (lf 109964519030918) (lf 109964519030918)) (node (lf 132507192074449) (lf 8560280150977884684358) (lf 132507192074449) (lf 132507192074449)) (lf 98964972404780))) (node (node (node (lf 1220741) (lf 102263642112058) (lf 1220741) (lf 1220741)) (node (lf 3288702993) (lf 8456454230) (lf 3288702993) (lf 3288702993)) (node (lf 745555) (lf 7010591491709087449108) (lf 745555) (lf 745555)) (lf 14093884496544902529086)) (node (node (lf 1140973581) (lf 138547525828732) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669463) (lf 140752723279892) (lf 135802102669463) (lf 135802102669463)) (node (lf 57731139018789) (lf 972881979022753824) (lf 57731139018789) (lf 57731139018789)) (lf 3457327)) (node (node (lf 14564139161) (lf 918833285802065972) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705591) (lf 1022424879364341808) (lf 69823216705591) (lf 69823216705591)) (node (lf 1958125) (lf 1153040263674527792) (lf 1958125) (lf 1958125)) (lf 3424615)) (node (node (lf 6912663591) (lf 102260621819962) (lf 6912663591) (lf 6912663591)) (node (lf 14027399367) (lf 639588115048153100) (lf 14027399367) (lf 14027399367)) (lf 9445818464106941382832) (lf 138546786959365))) (node (node (node (lf 335897) (lf 126452897726542) (lf 335897) (lf 335897)) (node (lf 92484965266054652776169490) (lf 9298194966416557129828) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1531274456746983444) (lf 1153018271696814102) (lf 1531274456746983444) (lf 1531274456746983444)) (lf 3211529)) (node (node (lf 1204243) (lf 1026922976333217836) (lf 1204243) (lf 1204243)) (node (lf 3825655849) (lf 1022438072027676698) (lf 3825655849) (lf 3825655849)) (node (lf 108203214782563847118798918) (lf 6936804524210208047140) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375425)) (node (node (lf 12684845197) (lf 1135006070466101300) (lf 12684845197) (lf 12684845197)) (node (lf 1441185969377509408) (lf 990893079735795768) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 7584194605) (lf 1153029269094957112) (lf 7584194605) (lf 7584194605)) (lf 3539313)) (node (node (lf 7046766629) (lf 8486529196882861523002) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 1153025967607234572) (lf 13758980235) (lf 13758980235)) (lf 1859795) (lf 98964972716084))) (node (node (node (lf 1646745) (lf 9060728918) (lf 1646745) (lf 1646745)) (node (lf 11363464596172608782372) (lf 828739303894351884) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12765696388745191309338) (lf 6789194537325686030362) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3277077)) (node (node (lf 7748434236364146507923) (lf 6040502316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 17181728800) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7584161895) (lf 1153025969352065062) (lf 7584161895) (lf 7584161895)) (lf 3457357)) (node (node (lf 1269903) (lf 918834385313693750) (lf 1269903) (lf 1269903)) (node (lf 125907840311491) (lf 1022438074309378108) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584211023) (lf 8560280145480326545468) (lf 7584211023) (lf 7584211023)) (lf 3391869)) (node (node (lf 3959791659) (lf 1080976068271849548) (lf 3959791659) (lf 3959791659)) (node (lf 112713566560397) (lf 1153011674090078222) (lf 112713566560397) (lf 112713566560397)) (lf 7986667575) (lf 918834388467810358))))) (node (node (node (node (node (lf 548869) (lf 1026920779524898870) (lf 548869) (lf 548869)) (node (lf 33538124898341) (lf 1135019264605634636) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793800333) (lf 7674638246268285353998) (lf 121509793800333) (lf 121509793800333)) (lf 7047159865)) (node (node (lf 1812045835) (lf 8456454149) (lf 1812045835) (lf 1812045835)) (node (lf 103916265447573) (lf 1022425976460066828) (lf 103916265447573) (lf 103916265447573)) (node (lf 8389369947) (lf 7674674281662374150170) (lf 8389369947) (lf 8389369947)) (lf 3227927)) (node (node (lf 12147957909) (lf 125351037190188) (lf 12147957909) (lf 12147957909)) (node (lf 9224227824150620029082) (lf 1022420480512458788) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 62129454227497) (lf 7305739412282139934768) (lf 62129454227497) (lf 62129454227497)) (lf 3244369)) (node (node (lf 1564815) (lf 918834387998048310) (lf 1564815) (lf 1564815)) (node (lf 1026932878448541828) (lf 140750105829436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8523735119) (lf 1153030369009254462) (lf 8523735119) (lf 8523735119)) (lf 3539325))) (node (node (node (lf 1335435) (lf 1026922978548154426) (lf 1335435) (lf 1335435)) (node (lf 11142112670088564097038) (lf 126450683035726) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 12396576851988690042896) (lf 936830091722489876) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 14020088513050138345532)) (node (node (lf 9887797105876965343236) (lf 126452293746693) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772698647) (lf 1044959917650018318) (lf 31339772698647) (lf 31339772698647)) (node (lf 17248755921) (lf 140749299908640) (lf 17248755921) (lf 17248755921)) (lf 3162407)) (node (node (lf 2214797333) (lf 8412535051706494795828) (lf 2214797333) (lf 2214797333)) (node (lf 139100906021045) (lf 1044959919260631078) (lf 139100906021045) (lf 139100906021045)) (node (lf 909421) (lf 8117423173124600873008) (lf 909421) (lf 909421)) (lf 3490139)) (node (node (lf 88255274378863047984037892) (lf 1035927978309894198) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 140752723689542) (lf 4899528773) (lf 4899528773)) (node (lf 141303419347153) (lf 1153042464845299792) (lf 141303419347153) (lf 141303419347153)) (lf 9060335660))) (node (node (node (lf 188423) (lf 112159246467148) (lf 188423) (lf 188423)) (node (lf 131953274978448) (lf 126452293746774) (lf 131953274978448) (lf 131953274978448)) (node (lf 5973368853) (lf 1153024868632461332) (lf 5973368853) (lf 5973368853)) (lf 17249042672)) (node (node (lf 3288473613) (lf 1026919677798285356) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 1022431474689376278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705812644037) (lf 1044953867785797664) (lf 134705812644037) (lf 134705812644037)) (lf 3473717)) (node (node (lf 1270046982567772170) (lf 9298077846437966217268) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4228358177) (lf 1044959919931719728) (lf 4228358177) (lf 4228358177)) (node (lf 1958091) (lf 8117414170323392626744) (lf 1958091) (lf 1958091)) (lf 3391851)) (node (node (lf 1035920284480454790) (lf 102263037739066) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 140746883858444) (lf 15638012101) (lf 15638012101)) (lf 811091) (lf 8456077319))) (node (node (node (lf 1253511) (lf 6040502279) (lf 1253511) (lf 1253511)) (node (lf 12282388643) (lf 9298240003512342544486) (lf 12282388643) (lf 12282388643)) (node (lf 103367511405016791359471638) (lf 1153022669743390742) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195149)) (node (node (lf 5570224147) (lf 112155958018092) (lf 5570224147) (lf 5570224147)) (node (lf 101717107974297) (lf 101161713991712) (lf 101717107974297) (lf 101717107974297)) (node (lf 135805324288199) (lf 1153030367264423972) (lf 135805324288199) (lf 135805324288199)) (lf 3547567)) (node (node (lf 14832607381) (lf 8855473082258443518004) (lf 14832607381) (lf 14832607381)) (node (lf 13624713411) (lf 140749837393976) (lf 13624713411) (lf 13624713411)) (node (lf 8389500973) (lf 8560262128882793775160) (lf 8389500973) (lf 8389500973)) (lf 3539315)) (node (node (lf 11879653543) (lf 1035930177333149754) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 1153002877996924942) (lf 42336231399437) (lf 42336231399437)) (lf 16443547829) (lf 1026919677798285319)))) (node (node (node (node (lf 286731) (lf 1080963975053443126) (lf 286731) (lf 286731)) (node (lf 33538393350157) (lf 1026932873683042380) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132620) (lf 1153022669206519822) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 206715166064696)) (node (node (lf 5033287691) (lf 1080989263820882020) (lf 5033287691) (lf 5033287691)) (node (lf 134702591025301) (lf 1044959917515800588) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810637) (lf 1153024869035114522) (lf 1810637) (lf 1810637)) (lf 3162395)) (node (node (lf 10256777027746147745798) (lf 8456454188) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548349) (lf 1022438072698765348) (lf 1548349) (lf 1548349)) (node (lf 7584161833) (lf 8560118009296671146032) (lf 7584161833) (lf 7584161833)) (lf 3391829)) (node (node (lf 2885984291) (lf 1135007169977630774) (lf 2885984291) (lf 2885984291)) (node (lf 47834058006599) (lf 1044959920871243838) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974385) (lf 7674737355146901635140) (lf 1974385) (lf 1974385)) (lf 3441023))) (node (node (node (lf 1597603) (lf 1080966172666970119) (lf 1597603) (lf 1597603)) (node (lf 11142328850567259275278) (lf 1135032458745249870) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 14027432137) (lf 6789194534027151147028) (lf 14027432137) (lf 14027432137)) (lf 141304224522429)) (node (node (lf 13758505101) (lf 1135039056419192944) (lf 13758505101) (lf 13758505101)) (node (lf 93696104730989123407855638) (lf 1022407285298987028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 811075) (lf 972878680487821344) (lf 811075) (lf 811075)) (lf 3375405)) (node (node (lf 5972959257) (lf 7527109350565335220276) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 828759096714264624) (lf 1564735) (lf 1564735)) (node (lf 909411) (lf 1153029268558086192) (lf 909411) (lf 909411)) (lf 3375461)) (node (node (lf 810740302977712260) (lf 918836584336949306) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416069) (lf 140752723771472) (lf 5436416069) (lf 5436416069)) (lf 141303419314353) (lf 9060433964))) (node (node (node (lf 1237127) (lf 112158642372613) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 1135032458745249882) (lf 1466419) (lf 1466419)) (node (lf 6241853461) (lf 828744798566613014) (lf 6241853461) (lf 6241853461)) (lf 3260675)) (node (node (lf 5436219409) (lf 98964502642732) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 124804904779802) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003074085041039229124) (lf 140753058463776) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359035)) (node (node (lf 1532059) (lf 1080962874132250676) (lf 1532059) (lf 1532059)) (node (lf 4094107697) (lf 846777891659677752) (lf 4094107697) (lf 4094107697)) (node (lf 2056363) (lf 7674701319752812838968) (lf 2056363) (lf 2056363)) (lf 3539307)) (node (node (lf 1384489) (lf 1080966172667199546) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 7010555458514021908492) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2023669) (lf 837768495663366196))) (node (node (node (lf 1253509) (lf 125353386082390) (lf 1253509) (lf 1253509)) (node (lf 1482805) (lf 138001326563388) (lf 1482805) (lf 1482805)) (node (lf 729161) (lf 7969885235038023893014) (lf 729161) (lf 729161)) (lf 3326221)) (node (node (lf 12013707411) (lf 1135019264605519916) (lf 12013707411) (lf 12013707411)) (node (lf 833265998702641304) (lf 124807320944672) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9076870068535266394310) (lf 6936768496512700645414) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260741)) (node (node (lf 120958896783508) (lf 1135006070600597556) (lf 120958896783508) (lf 120958896783508)) (node (lf 8338874188302428700867) (lf 1022424880169648188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177933) (lf 1153049060304551992) (lf 16175177933) (lf 16175177933)) (lf 3424633)) (node (node (lf 12416524453) (lf 112155958034508) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 1153003977508569102) (lf 44535388872717) (lf 44535388872717)) (lf 974935) (lf 1080962875676033076)))) (node (node (node (node (lf 1138821) (lf 1135007169977434119) (lf 1138821) (lf 1138821)) (node (lf 90671650296583557193433100) (lf 9298239989218691383372) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523106831) (lf 1153035863346249742) (lf 44535523106831) (lf 44535523106831)) (lf 1007675)) (node (node (lf 11476770955) (lf 1135032458745249799) (lf 11476770955) (lf 11476770955)) (node (lf 6936804533563976614036) (lf 1022408384407977998) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810641) (lf 1153040262198132762) (lf 1810641) (lf 1810641)) (lf 3244321)) (node (node (lf 12282175639) (lf 1135033558256893996) (lf 12282175639) (lf 12282175639)) (node (lf 33539064504365) (lf 1022418281623388198) (lf 33539064504365) (lf 33539064504365)) (node (lf 132506789388489) (lf 7305757426680649449520) (lf 132506789388489) (lf 132506789388489)) (lf 3359063)) (node (node (lf 12013854883) (lf 1135007169977696310) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1022435875822960708) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13577312605488510992432) (lf 8560280149878373056580) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 131950455947269))) (node (node (node (lf 303109) (lf 102263037575173) (lf 303109) (lf 303109)) (node (lf 401449) (lf 138546921832526) (lf 401449) (lf 401449)) (node (lf 16174948497) (lf 7969786154746709934100) (lf 16174948497) (lf 16174948497)) (lf 9445872513899808129212)) (node (node (lf 9961593089371192508422) (lf 138546921832453) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015777091735) (lf 1022435872601735188) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859779) (lf 140750105313312) (lf 1859779) (lf 1859779)) (lf 3522861)) (node (node (lf 14563877015) (lf 8855274923874838855732) (lf 14563877015) (lf 14563877015)) (node (lf 516151) (lf 1130506872374657072) (lf 516151) (lf 516151)) (node (lf 811051) (lf 1153035865627951152) (lf 811051) (lf 811051)) (lf 3506533)) (node (node (lf 1026919682362613892) (lf 8855355991966666555450) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047094345) (lf 1044959922884509788) (lf 7047094345) (lf 7047094345)) (lf 9445818464107210014896) (lf 131950321729580))) (node (node (node (lf 204817) (lf 9060401230) (lf 204817) (lf 204817)) (node (lf 3691405331) (lf 1135039055815114842) (lf 3691405331) (lf 3691405331)) (node (lf 1531274456747098132) (lf 6936768487716607623190) (lf 1531274456747098132) (lf 1531274456747098132)) (lf 3547567)) (node (node (lf 11879456909) (lf 100064014286892) (lf 11879456909) (lf 11879456909)) (node (lf 3825655861) (lf 846761398985261082) (lf 3825655861) (lf 3825655861)) (node (lf 9003074083391570215076) (lf 7231916400593078714404) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506491)) (node (node (lf 10403094669) (lf 98964502921268) (lf 10403094669) (lf 10403094669)) (node (lf 1441185969646010416) (lf 1022424879901212728) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 7584194661) (lf 1153025970560024632) (lf 7584194661) (lf 7584194661)) (lf 3441009)) (node (node (lf 7046766631) (lf 1080966172667232314) (lf 7046766631) (lf 7046766631)) (node (lf 5302214723) (lf 7231952416195958210572) (lf 5302214723) (lf 5302214723)) (lf 2023635) (lf 98964972683316))) (node (node (node (lf 1384593) (lf 138546787303431) (lf 1384593) (lf 1384593)) (node (lf 33538930286613) (lf 124803965255692) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398212635) (lf 8560280124589605617686) (lf 51133398212635) (lf 51133398212635)) (lf 3178773)) (node (node (lf 14161207443) (lf 131948912164908) (lf 14161207443) (lf 14161207443)) (node (lf 34638710399003) (lf 124809065988128) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076870067985174806694) (lf 8560118003799113007142) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227975)) (node (node (lf 12819062935) (lf 8855274924974350483510) (lf 12819062935) (lf 12819062935)) (node (lf 6778626117) (lf 972880880249536572) (lf 6778626117) (lf 6778626117)) (node (lf 1957999) (lf 1153030368875036732) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 15637881001) (lf 112156226535500) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947140) (lf 855761998686978062) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523800631) (lf 98964973010996)))) (node (node (node (node (lf 1204359) (lf 100064618856502) (lf 1204359) (lf 1204359)) (node (lf 3288653839) (lf 131948912230478) (lf 3288653839) (lf 3288653839)) (node (lf 12322920481182758518798) (lf 6493929535256949604372) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 1711436586065690716)) (node (node (lf 7453250302387237781643) (lf 125352782102535) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857884217955877012) (lf 1022424877082640398) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2105553) (lf 846773490995822624) (lf 2105553) (lf 2105553)) (lf 3195173)) (node (node (lf 1677910037) (lf 138546921832492) (lf 1677910037) (lf 1677910037)) (node (lf 8389107765) (lf 1022424878693253158) (lf 8389107765) (lf 8389107765)) (node (lf 8855486620552901755048) (lf 8560136023695180660784) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359067)) (node (node (lf 55528357437477) (lf 8855464076158700388406) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035937878814244998) (lf 1022435875957178438) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141303419363537) (lf 1153042464174211142) (lf 141303419363537) (lf 141303419363537)) (lf 98965106622508))) (node (node (node (lf 1351813) (lf 112159246368844) (lf 1351813) (lf 1351813)) (node (lf 7583703085) (lf 1035953265466703958) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 7231952420594004721684) (lf 6107619411) (lf 6107619411)) (lf 1720444884832141374)) (node (node (lf 2214731791) (lf 837768490630152236) (lf 2214731791) (lf 2214731791)) (node (lf 100617327796375) (lf 124804636344342) (lf 100617327796375) (lf 100617327796375)) (node (lf 13134568226422340206660) (lf 140750239547424) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3195187)) (node (node (lf 972878684850667668) (lf 918833286070501428) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8523341883) (lf 1022431476434206768) (lf 8523341883) (lf 8523341883)) (node (lf 1941731) (lf 8560280138883256778800) (lf 1941731) (lf 1941731)) (lf 3457383)) (node (node (lf 88859811120682653817520134) (lf 1026922976333381690) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270279) (lf 7674485122781442850828) (lf 14564270279) (lf 14564270279)) (lf 9445818463007429755056) (lf 138547391594540))) (node (node (node (lf 598057) (lf 131950321729614) (lf 598057) (lf 598057)) (node (lf 12282405043) (lf 1035953267077333092) (lf 12282405043) (lf 12282405043)) (node (lf 48934106587159) (lf 7305739397988488773654) (lf 48934106587159) (lf 48934106587159)) (lf 3227913)) (node (node (lf 1543675923) (lf 1080966172666970156) (lf 1543675923) (lf 1543675923)) (node (lf 466997) (lf 1044959918455324698) (lf 466997) (lf 466997)) (node (lf 108203214782563847118798886) (lf 7231952429390097743908) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408193)) (node (node (lf 14832328845) (lf 98964502954036) (lf 14832328845) (lf 14832328845)) (node (lf 1441184869865881632) (lf 1022438074040942648) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 8389501029) (lf 1153030368606601272) (lf 8389501029) (lf 8389501029)) (lf 3359091)) (node (node (lf 3825606697) (lf 8855464078357723643962) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 1153029266142167052) (lf 1679437) (lf 1679437)) (lf 1859763) (lf 98962086723591))) (node (node (node (lf 1646761) (lf 125353251864666) (lf 1646761) (lf 1646761)) (node (lf 11363464596172608782356) (lf 1022418279878557708) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 104576584816600607743361050) (lf 6936768489915630878746) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293461)) (node (node (lf 1220629) (lf 125351037157420) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 1022408385884373028) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 7047274569) (lf 1153030367398641702) (lf 7047274569) (lf 7047274569)) (lf 3490125)) (node (node (lf 1564827) (lf 918834385582129206) (lf 1564827) (lf 1564827)) (node (lf 125907840344261) (lf 1044938474623098940) (lf 125907840344261) (lf 125907840344261)) (node (lf 925807) (lf 1153042463503122492) (lf 925807) (lf 925807)) (lf 3416479)) (node (node (lf 483371) (lf 1135019264605601868) (lf 483371) (lf 483371)) (node (lf 121510062301381) (lf 7674593210272011567118) (lf 121510062301381) (lf 121510062301381)) (lf 16577781943) (lf 100064618463286))))) (node (node (node (node (node (lf 90119) (lf 1026920777309929479) (lf 90119) (lf 90119)) (node (lf 24741897609229) (lf 112158642487372) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 1153018271159943182) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 206716105719896)) (node (node (lf 5033271307) (lf 8456454151) (lf 5033271307) (lf 5033271307)) (node (lf 134702859493557) (lf 1022431474018287628) (lf 134702859493557) (lf 134702859493557)) (node (lf 68725718605901) (lf 8117396139432208695322) (lf 68725718605901) (lf 68725718605901)) (lf 3277079)) (node (node (lf 810731505810817156) (lf 126450683035692) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150619963546) (lf 1022424878559035428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258185) (lf 7674674293757002055728) (lf 7047258185) (lf 7047258185)) (lf 3260753)) (node (node (lf 104463940632718) (lf 100061598564406) (lf 104463940632718) (lf 104463940632718)) (node (lf 1026932878649892996) (lf 1022424880303865918) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1040495) (lf 1153035866567475262) (lf 1040495) (lf 1040495)) (lf 3359103))) (node (node (node (lf 1597579) (lf 1026922978682372154) (lf 1597579) (lf 1597579)) (node (lf 11142328850567661961254) (lf 131948912263246) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 101553901283135817486237712) (lf 990873288056242196) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 141304224719069)) (node (node (lf 81000834017446539126980612) (lf 126452763705446) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 30239992635415) (lf 140752723230734) (lf 30239992635415) (lf 30239992635415)) (node (lf 140752254075088) (lf 855785088431357984) (lf 140752254075088) (lf 140752254075088)) (lf 3211559)) (node (node (lf 3825410069) (lf 8855256909476329340980) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 140752723427366) (lf 16980091067) (lf 16980091067)) (node (lf 893027) (lf 8560145030894435418160) (lf 893027) (lf 893027)) (lf 3539291)) (node (node (lf 88255274414891845003001860) (lf 9298239977124063477814) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 1022435876628267088) (lf 5436416071) (lf 5436416071)) (node (lf 141303419347121) (lf 1153049061915164752) (lf 141303419347121) (lf 141303419347121)) (lf 8926183468))) (node (node (node (lf 319495) (lf 1026932871938015239) (lf 319495) (lf 319495)) (node (lf 16107577488) (lf 1135039055815114838) (lf 16107577488) (lf 16107577488)) (node (lf 6241804357) (lf 1153025968144105492) (lf 6241804357) (lf 6241804357)) (lf 3162371)) (node (node (lf 5435957261) (lf 1035926877187244076) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 1022435872735952918) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705812644005) (lf 140751984590880) (lf 134705812644005) (lf 134705812644005)) (lf 3522869)) (node (node (lf 1270064574753816586) (lf 918833288486420532) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228325425) (lf 140749300326448) (lf 4228325425) (lf 4228325425)) (node (lf 1958059) (lf 8560136028093227171896) (lf 1958059) (lf 1958059)) (lf 3441003)) (node (node (lf 8486322021408760414342) (lf 102260621885498) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564335817) (lf 1153011673955860492) (lf 14564335817) (lf 14564335817)) (lf 811059) (lf 9060728876))) (node (node (node (lf 1384583) (lf 9060434006) (lf 1384583) (lf 1384583)) (node (lf 12282388627) (lf 1080990362862747750) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 1153024868766679062) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 3422773267) (lf 112156226453548) (lf 3422773267) (lf 3422773267)) (node (lf 833265998702641304) (lf 124806918242336) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135805324288167) (lf 1153035864822644772) (lf 135805324288167) (lf 135805324288167)) (lf 3178821)) (node (node (lf 14832607373) (lf 9298194940028278063156) (lf 14832607373) (lf 14832607373)) (node (lf 14161584323) (lf 855787289937690684) (lf 14161584323) (lf 14161584323)) (node (lf 7315497005) (lf 1153040264211398712) (lf 7315497005) (lf 7315497005)) (lf 3252619)) (node (node (lf 12416524455) (lf 9298239979323086733370) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688525) (lf 675618011578810382) (lf 51132458688525) (lf 51132458688525)) (lf 2023543) (lf 1080962874132037637)))) (node (node (node (node (lf 548875) (lf 1080963975187660854) (lf 548875) (lf 548875)) (node (lf 33538124849165) (lf 8855473095452583051340) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 1153024868229808142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1024123)) (node (node (lf 5033385995) (lf 1080989263955099748) (lf 5033385995) (lf 5033385995)) (node (lf 103915996881045) (lf 140752723214348) (lf 103915996881045) (lf 103915996881045)) (node (lf 2072797) (lf 1153025968546758682) (lf 2072797) (lf 2072797)) (lf 3277083)) (node (node (lf 84023517546404981246148614) (lf 1080989262411497516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094124085) (lf 1044959919126413348) (lf 4094124085) (lf 4094124085)) (node (lf 108807456308923179341512744) (lf 1153022671488221232) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424597)) (node (node (lf 11208532131) (lf 100064014483510) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 140752723623998) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856913489) (lf 8560181070686570725444) (lf 62129856913489) (lf 62129856913489)) (lf 3473791))) (node (node (node (lf 7158066364012550996100) (lf 1135009369000722437) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 125352782102606) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 6936768486617095995412) (lf 132505178579145) (lf 132505178579145)) (lf 9445872513900345131228)) (node (node (lf 918813498284261508) (lf 1135039056553410672) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407757334) (lf 1022413882368851988) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 811043) (lf 990893079265738784) (lf 811043) (lf 811043)) (lf 3391789)) (node (node (lf 5973155865) (lf 837768492777685044) (lf 5973155865) (lf 5973155865)) (node (lf 4228341815) (lf 846773493613166640) (lf 4228341815) (lf 4228341815)) (node (lf 909387) (lf 1153030368069730352) (lf 909387) (lf 909387)) (lf 3391845)) (node (node (lf 1026913085091496068) (lf 918836584605384762) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286981) (lf 1022438076188426328) (lf 5973286981) (lf 5973286981)) (lf 132506789224625) (lf 125353251864620))) (node (node (node (lf 1368199) (lf 112159112544332) (lf 1368199) (lf 1368199)) (node (lf 3691421747) (lf 125352782102618) (lf 3691421747) (lf 3691421747)) (node (lf 5973254165) (lf 891795194289324054) (lf 5973254165) (lf 5973254165)) (lf 3416479)) (node (node (lf 9731956877) (lf 100061598367788) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 1022407285701640218) (lf 1515577) (lf 1515577)) (node (lf 9003074085041039229092) (lf 1153012775078117412) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391803)) (node (node (lf 12550627475) (lf 1135006070466002996) (lf 12550627475) (lf 12550627475)) (node (lf 4094107681) (lf 1022420481854636088) (lf 4094107681) (lf 4094107681)) (node (lf 1663147) (lf 7969849224932702535736) (lf 1663147) (lf 1663147)) (lf 3285391)) (node (node (lf 2751782949) (lf 1135009369000951866) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 7231916387398939181068) (lf 1663051) (lf 1663051)) (lf 2007267) (lf 837768495797583924))) (node (node (node (lf 1384581) (lf 126452897726550) (lf 1384581) (lf 1384581)) (node (lf 31339638579237) (lf 1022395190134030348) (lf 31339638579237) (lf 31339638579237)) (node (lf 729113) (lf 1153030366324899862) (lf 729113) (lf 729113)) (lf 3162383)) (node (node (lf 14161191059) (lf 112158642372652) (lf 14161191059) (lf 14161191059)) (node (lf 101717040758936) (lf 124807723647008) (lf 101717040758936) (lf 101717040758936)) (node (lf 9076870068535266394278) (lf 8560081975002093977638) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3293509)) (node (node (lf 120958896783500) (lf 837769591484006454) (lf 120958896783500) (lf 120958896783500)) (node (lf 1613893) (lf 891816086956720188) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 1153025970828460092) (lf 16980484325) (lf 16980484325)) (lf 3449251)) (node (node (lf 15637749925) (lf 112156226469964) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 1153006176531857422) (lf 51132727140365) (lf 51132727140365)) (lf 974903) (lf 1135006071070359604)))) (node (node (node (node (lf 1204357) (lf 1135007170716205110) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 1080976069211586636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 43435743043599) (lf 1153040261392826382) (lf 43435743043599) (lf 43435743043599)) (lf 2072827)) (node (node (lf 13624254603) (lf 1135032459483644004) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759972) (lf 1022413881966198798) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2105565) (lf 1153049058291286042) (lf 2105565) (lf 2105565)) (lf 3277089)) (node (node (lf 12282159251) (lf 126452293746732) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860085) (lf 846767996055027750) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506789388457) (lf 7674692308155511570480) (lf 132506789388457) (lf 132506789388457)) (lf 3408215)) (node (node (lf 1351717) (lf 100064014549046) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1022438074846249028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13577312605488510795824) (lf 1153042464039993412) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 138547525812229))) (node (node (node (lf 565253) (lf 102263507894330) (lf 565253) (lf 565253)) (node (lf 401425) (lf 131948912263254) (lf 401425) (lf 401425)) (node (lf 1080978823225868432) (lf 8560081965106489327636) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 9335178535360133824700)) (node (node (lf 79174434898054) (lf 138547391611004) (lf 79174434898054) (lf 79174434898054)) (node (lf 101717107859607) (lf 1022438071625023508) (lf 101717107859607) (lf 101717107859607)) (node (lf 1859747) (lf 891817184522125344) (lf 1859747) (lf 1859747)) (lf 3359023)) (node (node (lf 12416393365) (lf 9297996781644673400884) (lf 12416393365) (lf 12416393365)) (node (lf 8523341879) (lf 855780692867924016) (lf 8523341879) (lf 8523341879)) (node (lf 614443) (lf 8117540266714912718896) (lf 614443) (lf 614443)) (lf 3539301)) (node (node (lf 1368103) (lf 9298077849736501100602) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 140752723869788) (lf 7047159881) (lf 7047159881)) (lf 8892402629997261095088) (lf 131948911886343))) (node (node (node (lf 335889) (lf 9060433998) (lf 335889) (lf 335889)) (node (lf 3959840803) (lf 131949851967578) (lf 3959840803) (lf 3959840803)) (node (lf 1531272257321074708) (lf 7969786155846221561878) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3383707)) (node (node (lf 14026940557) (lf 918836583665713196) (lf 14026940557) (lf 14026940557)) (node (lf 3825655849) (lf 1022420479841370138) (lf 3825655849) (lf 3825655849)) (node (lf 1892455) (lf 8560081973902582349860) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 12684845205) (lf 1026919677798596660) (lf 12684845205) (lf 12684845205)) (node (lf 1441185969646010400) (lf 1022431476971077688) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8389533805) (lf 7969876246530466807864) (lf 8389533805) (lf 8389533805)) (lf 3457393)) (node (node (lf 3288670245) (lf 1135009369000984634) (lf 3288670245) (lf 3288670245)) (node (lf 6107553867) (lf 1153022669072302092) (lf 6107553867) (lf 6107553867)) (lf 2023603) (lf 98965106901044))) (node (node (node (lf 1646737) (lf 138547525812310) (lf 1646737) (lf 1646737)) (node (lf 31339638464533) (lf 1022408384273760268) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388745191374922) (lf 1153042460952985622) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3195157)) (node (node (lf 12013756563) (lf 138546787237932) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 124809334456352) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1908841) (lf 1153022670817132582) (lf 1908841) (lf 1908841)) (lf 3293511)) (node (node (lf 1269911) (lf 9297996782744185028662) (lf 1269911) (lf 1269911)) (node (lf 97926681079912863791333380) (lf 1022435875286089788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584211047) (lf 1153035866433257532) (lf 7584211047) (lf 7584211047)) (lf 3219847)) (node (node (lf 1400875) (lf 1026932871938097228) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 936826793187606542) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7986798679) (lf 98964502642695)))) (node (node (node (node (lf 1335431) (lf 102263641718842) (lf 1335431) (lf 1335431)) (node (lf 4228259855) (lf 138546787303502) (lf 4228259855) (lf 4228259855)) (node (lf 12322920480632667160590) (lf 6493947549655459119124) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1711436586065690684)) (node (node (lf 1155085) (lf 125353386295396) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 1022425976594284558) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832836817) (lf 936845484885409824) (lf 14832836817) (lf 14832836817)) (lf 3227941)) (node (node (lf 2214797335) (lf 6863008549512073887796) (lf 2214797335) (lf 2214797335)) (node (lf 8389107757) (lf 1022425978204897318) (lf 8389107757) (lf 8389107757)) (node (lf 1049465172316979368) (lf 1153024870511509552) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391835)) (node (node (lf 55528894308389) (lf 9298185933928534933558) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035937878814244998) (lf 1022438074980466758) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141303419363505) (lf 1153049061244076102) (lf 141303419363505) (lf 141303419363505)) (lf 100064484048940))) (node (node (node (lf 1613957) (lf 112155958018055) (lf 1613957) (lf 1613957)) (node (lf 62125695672337) (lf 1135032458745249878) (lf 62125695672337) (lf 62125695672337)) (node (lf 14161559698) (lf 7969822183543728963604) (lf 14161559698) (lf 14161559698)) (lf 1720444884832075838)) (node (node (lf 3288473615) (lf 918833285130780716) (lf 3288473615) (lf 3288473615)) (node (lf 105015642742935) (lf 1022413882503069718) (lf 105015642742935) (lf 105015642742935)) (node (lf 13134568226422340206628) (lf 972886377069330464) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3375413)) (node (node (lf 1269787) (lf 8412634130898297126964) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 1022435874480783408) (lf 8523341879) (lf 8523341879)) (node (lf 1941707) (lf 1153042462697816112) (lf 1941707) (lf 1941707)) (lf 3309929)) (node (node (lf 127005875314855) (lf 1035930175722340410) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012103) (lf 1152999579327774732) (lf 15638012103) (lf 15638012103)) (lf 974947) (lf 138546786959367))) (node (node (node (lf 79791760605869320014184452) (lf 131950455947342) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550840499) (lf 9298240002412830916708) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 7674674279463350894614) (lf 48934106488855) (lf 48934106488855)) (lf 3260681)) (node (node (lf 1812111379) (lf 1135009369000722476) (lf 1812111379) (lf 1812111379)) (node (lf 466985) (lf 124805575901216) (lf 466985) (lf 466985)) (node (lf 108203214782563297027211302) (lf 8560118002699601379364) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440961)) (node (node (lf 14832607387) (lf 8486529193584326639668) (lf 14832607387) (lf 14832607387)) (node (lf 1597507) (lf 1044959920468590648) (lf 1597507) (lf 1597507)) (node (lf 7315693645) (lf 8117504242315940200504) (lf 7315693645) (lf 7315693645)) (lf 3391859)) (node (node (lf 7046832169) (lf 9298185936127558189114) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921925) (lf 1153035863212032012) (lf 44535388921925) (lf 44535388921925)) (lf 9224480056518695862450) (lf 98965106933812))) (node (node (node (lf 7379454317793767374980) (lf 131950321729626) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101716973740197) (lf 846753702403866636) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696388194831515674) (lf 7969786158045244817434) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326229)) (node (node (lf 10182836929063844724740) (lf 131948912230444) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124557991190806554) (lf 1022413883442593828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7047274537) (lf 1153035864956862502) (lf 7047274537) (lf 7047274537)) (lf 3457359)) (node (node (lf 12819030159) (lf 8412634131997808754742) (lf 12819030159) (lf 12819030159)) (node (lf 918844288368394372) (lf 1044959920737026108) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523735143) (lf 1153049060572987452) (lf 8523735143) (lf 8523735143)) (lf 3441021)) (node (node (lf 12550758563) (lf 112158642454604) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323589) (lf 1153012773601722382) (lf 130306155323589) (lf 130306155323589)) (lf 7986815065) (lf 100064618528822))))))
set_option maxRecDepth 524288 in
private def p25161 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1630c8304861318641844dc78c1e371a268c4b109a1135625884d48c6f185c31b46358c2e18d2318c6170c6118be30b862e984b183c6124cb7807a32da392c04f0e492f1e1068209178d191e32380129d0f0e9c7434ecb80be03fc33b865a923308e41188918873f0e7c25a836b0bbd02762a58549013a3872764c2c503060b22763cced1a020a9462a4ec5996a35241a98d1e9d8705c40b68093015d13762bf84dc86d30da41ce4ec18ac2068410b4c258c26184452c436d877a0f0c1b64c2382760b9a5f1cc2517c610546114cb780ce007c0d84bf5996e2fd420a8cb89d7f013402782cc8f0f12ac2c185f90f0d3af60fe86cd867a1b323c3c1bb09b91b362c3860f0f0d195e32b86cc9d77157430fc60f0c3d1ace3ac86b29d7300e401f843108213ade1eb8db49d6b36c41ab4eb38d1a0512310c60f0c41370e0fe8dc29d6306dc11782269d5f162c2da4ead8462068466c4df3887a11e23c3c61f1be61e1a37fc7590dfd3aae3c2865506a938b63078e2d0c3d3a9e0d08ea69d4706847514ea9807600f412f832305393a9e2b084a90636093c16884bf0e6709ec362c7330eb21b12752c1fb062237fa751c4a90ac208c40fc831b097e085c398876f0d613a8635f827a9d1f08c47474e9f849e0b441554e9d8a8e16e2371c6e30b961b943b24dd79bae172a35bc7890d6d3a6e0d08b049d33073c5924e7d9cfa017a74bc05f1cfa02a274ac06b00de0902749c58b09dd3a466ea86da9d1f07e41134e8d8eb21cca324c0430c913a2e2bf84da8cbb1d9c32e805e9d131c240c486d90d313a1e2148e6d9cda017a738c05f1ce2068a742c55d09520a6c14c8197061a12fc30f8e838e621dbc3bf4e81826601fa340c7750d010a9e153875f8efa1d7c2e54e7b831239ec34246778eee19da73fc05f014639f6739865a9bd3037408646659bd21992365c76f0d951d863b787610b951b063be86c08cdf1dd43374e7b8ece1a5273cc333066e25da35dc5f708c21aec26d4e778906286273ac7031ce71ddc332431786320c5c3cd4e718d3a196a737c05f085639b632e87670e0939ae0f882408d3f1d9c34f4e699136227c03f4e679b620d52732c13b00fd398e6da85290c3909ae13582691c451c663b787189cc3036403f46d78dca1b5a39ec7590e79397e11882288f0f1e1c366863b8c2218ec2e182f69cbb1c142144e5b8f121e1c31c4e599baa1de26ffc615065e37fa38dc4ab0e35395e2f8857f0c7139561c984da8a37146c729c1f105e1394618f8e4f84620d62726c3c500fd392e0a286910d1b1dd43464e498d2e197e32f805e9c8f161c70d4e45887a118a721c4e90a3d195e32b86ac8ef715e431c47498e9214e2327c64f0ef5390621185969c7f10c42064e0d8c26158c7064e3d8c36191271dc14d1c611c763c4871c8c7f184431f4e398b0a18fa183c619060d38de3078565063e08c431183591c6b1dec3be86dc9c6717d431e43038c32098c1814e318c32098c1a08304848f07cc1204243848e01d41214e2f8b0e18442fa833f0c7538b67018e2b8c2217c42bf863a89bf12ac26f47438cae1d0c29c47458a72089c3a2877d0d7138a629c87790f121d0a392c4b3096e0712329c6530e49389e308861d1b971de432b871d0f0e372a712c77d0e3d388e1ed83d9005d388631c8dd39ba61c7a70fc23d0b291cee39d878c9c3b12d425b802e9c37184419c863e9c3317cc31c46fb8eb21bea70bc48b0ae618d270ac5951c271dec3be87528c93192433780b49c2336bc3a84e0f8876120c23b4e0d8f0e195c3bc84870c39382e2bc8e098c2218ea703c4b10bc215bc2674e058466165a701cdf30f0d190630886408e771dbc39d4e0183fa089a175c2eb0a711c6e1c984de8d771cf43ac871a8c8307e419c86408ca314e439187590e911906320878f0ca21aec118822686070d041814dff84a60bda6fec43908c118e630886389bf704ec1784df98e3a37ce3c48778845718443208df3045537de3ac86ba9beb18440fe833d045a19046f9c6bb0eb21e3a6f8c0e9020d070e02781c28cbf1d3c32f4def86c60e721fdc03f012e0fec057429f807a078c0c781b0852b0a542e8829e9bdb013c0f281c29bd719dc6f4c7770d25379e07780ed0bbd30ce12f8302858f09741634c31986610046184de5807604dc03f4ddf89d20efc6ef4de3831e06bc0d685e5053137860c781ae9bbf013c0e3802d073d1a763bb869c9bbb078c027818f038d001e00780070002017c1ca86590de71dd43794ddb8c2e15bc2f086309bb30f2403f46259bb218943bc86570d9a1d7417b85350b953766293852b0b960bdc6ebc7610ede1b4237ec6fd0a72194c3a54dd58f121b326e9c64f0f153746308833d0b0e07f431f8dc505f5370625485611b81373e38e843b06ea195c3858452899b12c42664307860a0c1c2e885410c6d37360cb822f042d372e308858507ae18e42e084768cab19543714dc986f600ba6e3c5650642187a6e2c78b0d9f1df43674dc384a20bda6e0c1a1098136fe308871d0e3e195c32787790f16187429286389b7b18442c381f90c7636ee29c878b05d71df43a242e985d601e41744db98ac6187a6dbc2dd0c1536d6309843b090a11da6d9c2310b0e0ce41aa863b1b631b6c6d7c7890f0d36b62b2831f0c45146e03980790495146628c807d0a35) (q (ReplayFast.packedGroup 6 0x6c2149c1ef0052379c1498fa3898e06c27d0c4c90a453e7e351866a9f3b13241c14f9b87fa0dfa005c00b01493e660d38f95837a1a9434d467d8d4619f2338c0830ce119a613b80ff0cf619a435080a5001a069a338c0b51f2a19c27cbc4c507053e5673980a48c7736bc6ea863a9f271b7436d86cf1b5e18ea7c8c5dd0ba60b227c7c6151f1a1d24369878f0c753e362df85c71f1738246e282f69c2b385430e4f8983da06ba7c3c24f05a209ea7c2c18b034e06f425c84d70a3d393601f8e4c9f0713241c34f81926e0c444654f7f86360c3c46f4f7d812202ba7bdc70d0ed53de639886089eef14947044dd79bae1d627bac5ef0bda26527b9c6bd0ed13dc612986249edf3a0c25e4f6d8b860bda7b5c07304813da6070810a9ecf02fc05e8c9e9ecb04dc14282f09ec7022405a4bf1819603045f84c2b806600dc01a8c2a9ec30ecc5d54f5f826e0a727aec2a105dd2e765ce8b2109b22ec27adc6a30cb53d6609982ee9eaf159430f4f558be238ac39d874e9ea707f41144f5180f60bba6f7c3b91bdd3d3e398878c9e9b062c0d14f4b863e0c4c18e88bc9e9303fc33b86829e8f15041844f338abe3cca7a2c251061e0be221fc36b087d3d0e1e983f69e831e443c1863f0a4a187279fc5e91e593cf61e585229e77068425f4f39849e1d8279bc5870c7d3cd60d0827a9e47158c7914479887611e2799c37509813cc61918c32860b0c8c1824f2f85b2182a796c61d1c0618f2795c5e509993c862b28f209e5302440174f2788d2118a78cc2531e313c9623484529e4715944754f218642188a2fcc4ab0bf21d82182c25f060936b62c48dac9e3f13dc2774f1d8e62182a78dc65d0ce53c6612789348b971b1c2e54f1789ee133a78ac23106a93c4e12f82989dd710e47754f11864a18da787c31103f60bea786c43908a539b673684269e17194c3c8863c9e1317a46df4f078f16193c30e4f058aba187277ec43b1df93c0e2b2831f0c3d3bf62428dbf8eda36fc23b878b1df93c0629286389dff36bc23b8efd8a5e18e2383c3750abe10e422987110e163a3438384bd08c23bee27b838909d93be66ae845f18c91ca6394850e9def380c30f4ef58e261e0a779c36307353bc621e84691dcd3bbe1e584ec9987123c3174cc19986330420a8bf89ddb389423b4eeb88d21182774c56f0bc218ba38ac7630c0e1c543b4437d8ae20df42664ee786ea37a2772c64f0ed53b8e27c86089dc30c8c1844edf88c21c643904cc583aa197264dcc9b09b2331276ec4f91b87157c6e14de9890637a43974edb8f163b66712872e9daf37e43114ed58aca188a769c48d094d3b461ba8d968edb3894327876c9d2f043c745c6810c993a1e25e84530e261cd2742c5630c39398e2b184871cc637e430e4e63887a39562438e3387a611da707c1f30a3937d621d8df387ae11da6f4c4530e1e1c826f1c7790e3a36d26e1c375097936ce2ae86229b5b07e43a4478989f2181a3bec4690c0d1cbe1e9872e8eef0124743477580623a5a3b7c60f1d09189630786248d7712ac35d476d8c1e398a115c58704551d9e01e8de28ecb18446d947638bee3952320c5870c811d762c38df489bb12ac26e47598c2a370a3abc0451bd11d3e2558e8a8e9b18446f9474b8c1e36b239cc6111c651cbe3098e0e85f7185417d44bd895212f207fc03301fd136e25584da834b00d40d241a7806a069a0d1c03503450dde01b8376814f00c405340a38062028a052c031014902a601880a8821f0114087410d808a0432088c0450221042e022810a816b010c05a41bd808e06f21cbc049072d0e660248398872b01241ca463d8c2218f2357c77d0d5d1c363be870c8e571df439746bd8f121af238ac7890e711c1e3c4871480271d3c00946ed8e9e1bb2350c74f0d4119a63a786688deb1d3c38346eb8ece1baa342c7670d0919e63b386788dcb1d9c37a46c78dca1b1a35ac6e50d691c4e39587128e931d643a447418eb21d5a398c76f0ed91b0e3b786c28e1f1dbc38746f18ede1cc236cc6d90de11cfe36c87408e131b6438446f98db21be2394c7290e7d1aa639486a88d471ca4351425b8eee096a325c7770c951ba63bb86e88c8f1dd432346a58eea1a922e5c7650b951d1e3b185ca8d7b1d742e545398e9a14e2331c74b0a7119863a3853884b71af412d405f8cc6017a32dc66100bd196632d805e8c9b196402f40138c9a004a325c64b00251c7e3c5877d0e3e11fa71cc6111c710bde30a82f685ff185417f42f98c2a0be217ec61505f91876307861c8c47183c3114db98c1e36e223dc61308f511fe309847e88ef184c23b44798c2611e223ec61308f912fe25484be898312a4260436980a20da21b6c4b506d93a4e2598e929d7315b475c4ecf83c6070a6f8c03b1be137be0288dee9c2f185c70b4ecd8b0a3862619c619186537860f18de09bbf07a46ef41c5809e07120e3c04f038d072e02781ca874301441d0439d80a20e721cdc0510735072602781c8835f00f40d7430b8c320c2a319c6170c6502de02580b689eb12cc27a4119809a0462057c039015d041e01d8106899f12c426744d38962134a279c4b309e513c625984f089df12cc27744ed896613b20d6c03d035906d601e81b4836300f40d841b3807a06ca1c0c03f07010dfe01f837e870b00fc1c24383807e0e0a1c3c03f070d) (ReplayFast.packedGroup 6 0x2cd40e981d903c233b46698d1d0582131a84fc1cd214e3404099909f05cd429e0e6802903a63f2e0e18cec898f131c7e550a5839a03a484f8295005203cc14c90a38bca06ba84fd0a31a3a427c0e68b31166a429415b85fd19da42740e78cd2a14b04cc0e682eea14707340ea81e119da34047acc2b71eb1427e0e68029213e34740ea81e119da410c680509f81d230bc0e68b31166a427c7e585e50a3e0f2c1e28d192143113c689509f81d203cc0e685cd053204cc15d82eea13b03d40148fcb04fe3e8a84dc1c719d94266227837f1a25425e1b183b906fd425606383ed0149424e04280a4a123047c73d810ca11f07d403f508d878601fa845c083017602d2844c1cd05420b5c680908782760bba842c3bd0735420e0fa82f0a103074c0e78d010512334a7d7c0491f5d41fe00b801d00fd0a2e00a801b00fd09fe145827f0bbd41f6202837e812f07d428f4095812a025c2a85015819603045f94f9d878a3e720f1c1e3202941ee20a80b4a0f301d403e80af004e0dfa83bc30f06621d6231dc33303f618ea83ac5f5066e0b447338e08a0e70d9c1c24e779cee2962838c45f02190fe606b83f9012e02ba10dc0df04ee03fa053c20b014d085610a852b04353e861e28fa0898f131c14f506f808e0eac26c865b0d5206f2836c07900fa0e0c0158106a0d7047c0708e7b021541a60e7818b034d419e0fa81ed099d4196039807708e13bce1dc8ef29bb303646ec5063806e0ebc32f506187823e6a82fd05906922da2565c45f159541761a583451661416e82d8b3106a62d3a82dc34f06a22caa82cc34f068a2d4a82bc0991c394156026804f1f212a8605e8aa0a0a736bc31e45918b222bca828c48f0c6d413e1f680c7015109d613a812701fd413608e80dd0215412e2e985dd059a3afc08b809ca07b12cc28084f906ea283a74cc4b10966257c27d8960973340f45cc83ad17552bf657e8e99161d412613c8f4ca08f16b428c5045825a049455a5043856e071a820c0c3207f02140514f5f85d23d7c1774afd83b6075457e503d876a0ec45c94e71831639c2543c0c301962a1a81dc28920352a560238043152940e604880b6964b40e45a281d1164940e60ef81d516250bf63a486d305f940de03a807305e140d603d807d05e13f362aa8fcca067030c04280a30ccb19940c45031896212cc0fa851f00f60bc280dc4b1096e406a817c4bb15dd40b608f810ca0572ee4814cbb30c0a2d8a813c2dd127d3a1e2af83751d0d40965cd844f1765408e25884b5070540865878ab904ee2d7a80fcb5f06a62d1280ecaf716ba0d4c5a1501b83da06c280ccafb16c60d4c5a44fc583ca0712721c5e10c6d0af62bc863e832b01145f6804717fe01246098195057a0adc6068fc509d6305c72183bf2031390e2f2804717fe01246098e4320313f160248c131f8a13ac60b4fc59be22f940248c13089e30441dc8fc4a033181460d4fc5832a01246098aa9098a3f1460d4e4383d2390a554c36307050af60238bff0092304c6ef8c1b1552305c15e807b00fa18141778c0c857b2aa460b80491826011c5ff8ddf1836406408c8133057940660ca802b01d22f947e285e50706113c6084fc5808e2ffc7e282bc955301242758c12832b0124609819509d704d41b5c3bd08e106560ca8bf8857b18146064195808e2ffc0248c1315522a9c0ca836b09d63f2c21f85de832b011c5ff9019057a065480d8f591819406e1a98ded180d40660f281e7180e0d4c606486b8d2619dc07f436b982e011c5ff804918262aa45538def18220dac6ee8ddf17f6134c60d84bb08d221aa1b5c2c1057a177c1b583a0a02f079c0e34df1826237c280ac18f0359404e26a81ef09993c762d485a10aa11ce619b873905b23c743c650118bea382272dce5b0ed1403e23f86530f223b322e5cef70c7116f60d085ca8b7716f429d85baa01b15b421885b28ec712ac3b1500b8c3a37e46f950099e06384c70f50079dca181a65cc24f0bf61af264fcc9f19720d1c65547158af612ac27d8714a00b193c30f50038a02181a7edc56105ba06847ed500183d609027ffc2611bce0a727fece090a620bda7fdc6c30e621d8413e84450c153fe611e82169c3f156c70f4ff78a22162c2d94ff58c0a114a7f9c7430d591d1e3a487469fe33d3c70445cb9f0e093c2e54fef9d1a1c8a7f6c1ef03693fae1e283869fd3093c35e4fe78af20ccc7c746bb87261aea7f2c2d9065e3a94748ce9106a93f8e0fd82f69fc317f42ef4fcd8af217a42808fcd1c113f467e8878e8e571cac3a94fdf9ef21e327eec5011fb712fc7eb86089fb3140425e4fd78e561daa7eacdaf1c113f4e35a875a9fa31d042ca4fcf82120b1a7e6ce110b253f2e07a80f30bbd3f0e7e1864c882314ec2a2840a8813104429f84089d13032c74484249f9309a40ff83089f8f1a540c44fc58266079c15b82ec9f871a0408544c38062031c32643ff89860ffc1c044e589ca0e727e0c5410a9e10327dfc289020d3ef61e5851f09aa14842b4851e9f77128424f85b89f73179426a4fb78df21a2a7dac33906620cd44bc4fb380fa3d427d8c53b0a8a1032324c0890c9138562ab8e149f5f0eac32e4fad80fa09227d5c557063a187a165c5e30c6d0b0e16585d705853ea60fa8f3c9f4f04a406e845f021d3e96010807e9efb033c7be41918322))) (q (ReplayFast.packedGroup 6 0x3b460180bd000a345c04380e918aa047c022826101b60eec1e383c11a2a3464689907120c61a1a076c0051a2e021c06980291a2603e468c80ed1796058c2258d1a81db021c0748c55193a047c06180ed031103e600e8017027203be1e3807e81db00a46898037010e03a462a8c9d023e011413086950d2e197483183a31a3204e483f4029800a345c04383c1020241fa002cc9d010e03a462a80ef01da098406d802b01960a342618bcb07fa00dc6898005019e00a468c80f9212100a600e801702724232002c3fd000a139468e802b010e03b4077828d193a032c0748c55023e03ac63e80db0052300c7cb8d151666105433986e50d0a0e5c133810a9f2f0ff401b8d1307723e6a763c3bd00fd0ff6130808701d2315464e802b01da03bc14683fc966b032c4354b33811241ea272c02b010e03b4077828d193a032c0748c55023e011413080db1666193434084e51a2a41c468c813905812cce0158037006a344c7ce8cd289cb0efc7cd428d87460ed41d38d1d051a3452261c03107fb032c08f8b32851b2cc459a83ad1a263e5c27285de84cf0a847ff408787fa130c0438d1d051a34641338c2f193a428401982611d8e0ee468a8faf1f8d3b1e2268d1b01e231f401590991d8e0f745e580852137199405243fd8986060460180bd19390aee227844d1a26346c1dc90971d8e0ff415d8bca89870a3468c8c2f214231540438d1d051a34641338c2f193a0edc853909b008a130c84e50a7a1360114019826101b60f0468b80cb0c9a197c340867b021e03fc168826d206a3402261c44d1a360edc01982610056426476383dd07fa2f2c68b80c309863ebc37986670e0a0294215800f09f60e6284ec44d1a360edc84d80450066098406d802b1a2a0ee484b8ec707fa2f2c68b80c30c0a130c32f8d010d0219ec08780ff054209b4174509b8056117c68a83b9073542263028d00a1030ff468d507d878210041bf4fff89ae136484d428d851a3f8668a83bd1f3700ac1cd4b33808a21ae32f86698d2e0622146c267010e3474617803304c219a468b83c7051a315409a907f01723ebc34a886a851b30bc3348d17078e099c06d801d002e00a459980b9051a01fc085813b0d06340433b80ff04da09dc0d68cd2966730bc0438d1d07560124133803304c22cca334c0871a3a32741338c2f006609840658faf0d2a327406586689667193434080db02160a840248261010e34741d58267185e00cc32f867b01b603fc13682d118463402435cc9d0cd3099c0c444c587ba0dfa133cc2f024a3272043c0871a320f2c133847085af1a440c442678276126c7624087810e30bc01580f68423008c05740f988be3bcc68a40f7889e11346898d1b078a41f2043cbcb10d6099c6698c2f0066098406d802b16662cbc5988b3505ae3464094844f089a11146898d1b078a0e0c1bf84c507ba0ff468b80c70766197c32c865d0eea19ec73987050422081c07f80a504e202140438c7d01f203dc2ef85e70e8e10ac2bd842485af099c6698c2f00560f2c16b8d1b08a2344c1c1837f09720f741e5826719a630bc13080db1f36315408e82c10276327468080c30cd10b5e1e582d718aa3e6e09a847085af047401980db193a030c16b80ff04da09dc6f38d0085af01141e58261005619d433d86810cbe11c416b8d15074a0e9c6898f9b1a2d3b1e2279099080a344a435c02b0092011c68a84cb19d91d9e349818885af04ec06d810902160a846ef8ec68577031c68b428d8542042400e8017005202e403f813b03863b1a133cc2f04ce34641468d1308a2124c68d4293893616e2146c02b1f3909fe2fe851e84cf00ac853426184fe34040f08d1d03b2334c0e98ced039a2cc459a826101de0a4c2e6826684c309fc68081d319da073401481c5005609fc68081d919a6078468e8f9d1a2630bc130844f1a31098613f8d0103b2334c0f08d1d03a633b401481cd04c2139c7d182bb18aa015c5988b35193a0a342ef80f918fa0b5c835428d8576315402b80f718fa4224835426184fe34040ec8cd303a633b40e682610ecd099e01481c3038a099c7f0427f84fe07340158fff04c221ac1468c2f213a0a747ce9080a13b0a34617886b1ffe09fc0e6802b0bca427c840cd13089e421c68c428d90d63ffc130827f039a00a45988b3501de0a3484085df19da139c0e34fff84fe0ba27e5c4e9038d21ae13f81cd005234740ea8fca857321ac0c4427f805609fc66981cf03b633b468e82b9099713a42654de78276420a15cc27f19a6076c68e84c71a2a346406d82bb18aa0a8402d845f021e1a0c739827f19a6073c67682b903b634741338fff213a015c0158b31166a0f141c1837f098a0f746f385df185e03e463e844d1a3610148498bca9fff09fc66981cf19da0ae40ed8d1d00562cc459a8fff0bca0a34617844f1a26427e1e2838284ff00ac13f82b919da075468e84c71a32427c1448c2f214f113c7ce8d12a13f073401481b109924276689844f185e04dc84144cb877e0e7213fcb351662099c84e85df039a09fc6fd8d19005207340d884cb1a26427c852c44f185d427e0e6813705e1427615082bb18aa016c0e680db005203bc617810b0d0619dc0d6826d01fd131e09d82c1879611c215dc1cd16622cd484f82c11a020adc15d8ced03aa073c68e909d19a50b0684f90a51662) (q (ReplayFast.packedGroup 6 0x11346164f738bde3dcc85450f58aaa14047ec872b0b2913067f784c099a7334c32250eb94c6286483990eaa1e7151420350dd85a23e1c86e8354a19b1cdc35a8ec086cb0d941c24cd3a19a090c66950f183e20bba877c3c30705334e0a68cd2a1d70dd42418d2aa1d30b648548355217f19543b94cd3864e123c875848f064e334c85f831b12d6258c11e8e3121d143b61b78406a1d30ba4865892b1a1642a43b88e8d09363f64836c44b1a11334e1938fc9036642fc836896b14c2068486d8cd2a0db123c7e4823d000a346c87489630fea1fe42808d1d12ba120c4a3849d0ae6388c203816d20da0f1429150e9847a0b746808e3105d142fe48988cd0952243471888d521d217bc12790bea1d7097c2f180f781ee0c22874c913123642a446a50e78afa1652360c2dd2152093c3b586c104f937262b884cd1b92133a5a0c1a9005d194624183d30e5e2d0432850b5a16a430c1bf50e585ba251a871c2dd12b943862f684690c15437e27b8197099d437636086dca1b708c411c891aa1b304e408350d78a024342777c47106d63bba86ac4210811434e0f9824aa19f433c1a383491941434627d8a5c9ac7358c620844f1ab1433e684834b195943368638644a1970b7416c892a9ef73dec30350c9866a265a863c327218b123c13345218a42133a809d0130a421332861d0b500fa0f140d684cea183156c10c50bf8ed642f6309843b0ebd42ee16e8928a173053485950b7866a26aa6e4c1a91b9142d626a9013035942ce13183410615404619b90109ddb386421e8eed0f153e6e2458f9a9d63162c2db8eb11d2542c624e85b6a15f13dc2ca50ad84723f42855c55d097d42a6280907a8d3707f425f84bd0c12181c16f82e1075e068c34d869d0d4a196411b8359017a3d4c1128583037941ee2f7907aa14f00f4037803b00da0bbc14a4f5f9ebe0a5a852c10302d93f7e2808fdf05790bf630a82fc9fa315e42aa82bd0a023f4283ac579063608f483a4ec1863608c40fc8ec09bff0c4c0fe8ebb1cb237fa3c3c4f90f0d4286189861f0ef2375419985f51bfe14c477b4ff39fe6086284ec5610a0242447eb8f3aa1333d3c15e4321864207e41198dc71d823f8e35a87849def3bdc704468f84a20c547f1401380261a3c0a3509185aa17bc3044f85839e3e126ddc6111b753c1e2ab8f069c8700fc721506f83aa41ba39cc5e90e710e7e028839ea0c30c3c8304003876e000a372c5570dc918ee188863aa11b038484845cb8bd2172a838c11f03113ef60fa8fbc9f1b14b47c64de9887637a2808c57920210e061e083808437049c10d4b3381822cca053c0c5014d417e0919070a093073c8244ee3859e417a338c0bb0ce11db6242876c89c717ac77143ff87920ffa1dfc3bf09c530be1948c2e84c30c941304fa383de3e8a7d0c1ef1f41308e0fa8c229f9707a47e54f4d839e3d327ecc5551fb13efe09b8fbe8ec716043b14ff78ad23fda1cdc3bb073542260f581ae9ecf03047b34bf1819a2fc2791c5571e4513762f884dc8eaf04743ab474f8be21d3a0cac04303292aa61dc8aa8a073033c81c4ecf8786408a1b4c3bb06d1063e0c78ece9bc300f46f04dbb895636ec7155081861e08e48304f079e0e404283dc2d90c1141861988e9120ed0df628a837c9fff14942958f8a9fcb17f427a4e6583e239927f0c1eb03593f1e3af86c905553ebe1598dec80530dfc01483829f4b0f1c2384f9b8ae618da7cbc045024619727c1c18b03493c361e28f829c8710c421a8fa506fd000e0f0812f0cb900060008003028d0e0601f80d7080201fc01083809bb3034c05b44c381ae130a68bc1f31bb1091606c81f30b5e0912271c4e30739345620090968ecf1a743b34ced805a06ba64ec36320c131f62b183d3090e0fd262ac31d05ba3aec7728ee298670c447f24c2f89220b2a0a8c1511807053c70e4bcb89123c3238ac3d107e91b9611e8f0309cb384c2cb43fd8afa08a215dc96d135627ac146c3410609099e2b78e4284c330cc2f180f78a8218da07ac7930c7d03ce2fb84690e29008e6d78ecc800b001407a8d1d03d233b402382671a2a139468c80f307fa008c62a80e9185e00cc0788c7d00fa098401582bb01ee426432c8bcb07ba03e6739909281eb001407a8d19051a03e468980f51a32099c68a80f307fa008c62a80e9185e00cc0788c7d000a01f4130802b19a60aec84c844d07ba346c2028bcb2126199c33c865d0436011c68081e719d913ae2b484ce851b07b484440f981ea34640118c5501d2429207ac2671fc103ce015802318aa03d4079828d1a2e03a461784e501f23462272c02309d63152133c00500f201f427283a904cd139602483fd004631540748c2f0066098464e84e510d632740658d170946347a272c02318aa03c4074816c8987100405743fd804631540748c2f000a01e403e812904cd008e002807d00f2008c133c4711a31008e011800500fa00ac22f839b1a2904061f780ed810603b207cc00500fa00ac227844d2132420468940ed81760292011c023193900a62b884ce804700a4601800500ea008c05b4087806e0eb432f4029817a036c8484005810e001468c813901f211c2002c0f9000a3e6c68a4005993a03b460180bd000a345c04380e918aa047c022826101b641c41d486870cbe418c0188d131796035c01440f9993a) (ReplayFast.packedGroup 6 0xbea306c4391e491666225860c8b270dd47ec42b38b1a1914247858d0c8a189c159451b83f60c3427b84cf032e0a0c10b8d0b0d621ab43878dd519b61724651834905ed122e1988d6306aa170c7bc86de87c33ee41b785928567112413285990b1a1914194825d0bc60acc14b81970c6e154c13386150b1a090c245851b062207ec59782170d5a1ad43ad86c1141a15f42cb83e10e851b0628087368567178c31b853b04ce1634121848b0a360c441598d1d1fd63ea4689844b1a310ace27b90d70bfa13bc19882b31a21122e24583111a3516662c686450b32189e2b98c2e8b331634322848f047a16343228329091723bc1338913091623e22c9c4cf053613dc07e86268a373e6c477848312190b362f6877c84cb1634322819b11c208f42c9830d0c5218ac31686c112720b742cc89e104ca0b341218d0a859b146c83382f1027634dc23489d084cb066c47086c11272164c16e858d0c8a18b43158629047a11246a382650486238449c830d0b3227842ad858d059a1ccc0cb81e317823e8468684fb13ca17f427785751f6207e421082171fa6165a5e0c4091a06129483642cd82c230b2132c58d0892066c470823d0b261b0449c82dd061a16644f08d470c8a18ac314855b107620d441c82a1206a40dc28d90671bca0bc408d813302762f0439981e3035a09941668fa117a2308461a8c37018611b4286886a97a3113462b8ca11a724134061850b0a1a3a2a166c58d099a404c68485fd0eb60b3432a832d06a91cce26784f70e661d5436187310c1a182422685c304f92f06186855b1782307426a84cd032e34247e9821497832f442268bc0983b0dbc0ad840118fe11a42268c311842307460f80cb211931fe62b8ca118fe34c4065906a9a8f066c6a34c2d893630b26a3c9b909062762684c4f70e671ccc2ca4cdb899a34f41b78ff48e6f156c25f87370de21ad43aa82170a621652399c57b13891cae35982188d83163432283290b25189e7bd84568b27066c470858d0c8a164c49c82dd06363dac2ccc55b034214047ee84bf0b861cca2c9c19b0b1a19142f18f9b1372123c13389e1138a122e2bd85010aaa0dd42118fd90e56164a224c19b089225e424590cb1e71122e2c686450652122a260c4c10819122e46a823d062216642458f9b04ce178c4d090cb05d224ac0d085011a8e3fb466d459983f6123c4c2855b04ce268428083751fb21cdc37886b50eaa43042cc83ef1af63fac6b844498b1a191416c8f7308920c34314862b0c4e3c9c84088cc8c4f066c4708939047a0cd486e81971e3d11267b982e905b21634322819b1d3e189c2f08fd71e4e2334489830f1a121b042248d449faf238449c909d13c13dce2c686450336178c1948e9e9e3f0b64874835513c21b7c26787311e3d3a7e7cd8f731e4e43144778e9f12253dce7cd89b91d3e3dae86289e09e7342044954f1f89ee41ea748cdf70e82089c2ca81b71e3d358e0fe82391d220bda393c46908a90bfe30a87210e4e1d8436b853505fd30fe24190f6987b30fc61e8d629e4f08f46194e9f86ea42a47eb8fd89a1312a430a82531ee50f8e1f18596965b3ee459684ce99a71cc483d4c018bda3c9a216c42d07052cb61e2837e8e1b140470f468986ea43d2260c3cf08f90aee24184c08337334c32182bb12da247418d823105ba16340a68b2d0b4e16b45e48e530336309452c843b0d1207fc7f08c01066a26ac1318a4b0bda11a430587710ed61acc3868ec114c61344267836f0b9a114c22b82c5090203f40f2816b190303541204c0185ba2d461aa86df0e531cc48708a4a8dc717bc79c4689a1660c2c4d5824d066a17bc1aa8b510dc5066e18d823105ba0cb41a08c0113561b7c2f7824f21ba1b0c36587310c16182413e82ad0342066c74f846908da1d5c0dd87290d112cb60a68cd30c860aec4b6891d063608c416e8b2d1902292c234849b1a1132063218a5905d242cc2a085470402125c6408137210642c2640c2e9054240dc7b58c8102d6328c05784310b6e34cc84180cb026641ac62c4f6b8902120c0b58a19086216dc84181331bdb40e40c34b2d92da0b741a08c0113560ba436f86db0bde093c5948b2d0d861cc4305827d088a1af2682c4f70a22441a600c32d06820d5416c89aa979301e47b542bba202097c1368cd30c8622ec45b82f30646053418283091f9215042a3854f04022f242d685b11802040c0178341057637b416c8d05091a101c1b1837b09e2298c53484f9037633d2682cd01092e05ba680c0d5015d300614a829903d6428a5e4ccd30c86097c0a6891d04620c8c18482010a9e151c2a08fc9060a22ec45b8a59220209b417982bb05b234048848103005e2f242468431080e341c1b181851a0a28d420a8c009793190c50c84831a16128c0b185b71a0e2f241f6820f1a063c346685109892e05b2883c6090bd629a2880d101220b0534182510388d2292a880ccd30682355a87fc5670e91355e191825f21f6053418485410a8e08047358d5702da05bc08280af05de10c40fa85b69aaf43ec251848d0b6e02bc0fa8169020a0bba61fcd63089a11446ab4c3d987a112c61f4e418af6390287ec3d705d543ee03a807305dd43e627d8594a1770b6485d4a658a9e0c2252fca5f09f22992260c375098243de21d90f69fbb15547ee50f787a611f2616cd0b1a12)))) (q (q (ReplayFast.packedGroup 6 0x1e1436587310e3a19541ab835501922b445038985128e17bc87083e1049e14cc156908d08f52b4600290cb0c421e1432a835505d22b44616c23111a92b4600286210f0a19541ab835501921dfc39886cb0c1e30b44ae85ef21c20f8412782ad16b62d34846815f15a130b600286210f0a19541ab83550ef21c743bf87310d961c3c21d8c3f056603242f790e10c12182c84683b703be11bc1578189008e3922371c0c916b61cc487086e3211a0ae46318df11881308645c831d12ba251c132c56304c92d4684b84cc906b001445c8b51107220d44dc89790ac60b642f7861d0efe1e14398865520f6182c1db846f11c20c7c60fc35706aa03240ef886a96a3001445c86b50c421dfc3c287310caa2d444c2884d10a20b642f7907b06ae0d5430583b70192077c60ec46f10d52d4600286b111721ad431087850caa1de438e877f0e620c8c1368563029a1ccc6ab81f716a2266c40d88d50876028461f4b5196a2128c2a3854105b241ec1aa8bd189ee08bc2db4b5185b2351235ac00516a21ad25e0cdf91e092d46002831f1172158c30e87790e3a1cbc48648b989121214503442d885a103a45acdd50eed1df609690328eef14d42e382f68ecf0ed4435475b866a261239bc335133511ee242847a87170e2c052473384be3b82396c31d0dc30c7c46646d383f23fe235bc4f706de1332324c0c1084a192438046b5863e23ba358ce3d00091abe21086e48ce30c7c48646518aca02822d3c5890e91028631087850caa1dfc38787810d663944118835504320b7c170837d0142169a0d5cf63025606aa221c60708863f62300c57721f11756170837c8b4f062415c869708aa418c22c459f8bde3dc22ccc2d921c1163e24284788af708c44644449846224221f0c5ef049e3fea1b5c13906d50e2e73a842486fb0214061909a86db3d2408542b981be049415c43659bd60622159c033006e1162147c57109a1099630e81e38ef2070638e872e83570ed478d41a98af616520cdc37509520f4c24185591d1a1bec3a48dc30b1e0fd2002c1c1000a15cc0cd81e304ca30bc33882dd08924182002c19b03c6099435a81c1091a001209ec33103fa0bea089c115027900a62b08e8d0d6614e410c836f013e1022002c2b30336078c13281c10c8a24741b2856d0862185452c80050b3e16b40d48113027e00a435981ab14c617942678197042a027c14741ab9d1a12a42cc8539079e43b2014c771005106a621d891d186626ac12e81fd066215b42188615035204fc5a882cf0c0a18040d58a6306da0df427c86ad0a5e29a435b85fd1d6106ae2f283e103560904056828f82de0a3c0b5437d923a10c4531836d0952158435687430b1228d20d4c43b186626ac12e81fd066222ec45b82fb0da61b446ea86b30e1e1b6c1aa82cf0c0a18041b685e507c213340cb81a906de085422b809f01fa10340b581491c450db6531856109f20864534809f0bfa13b45548408800b296461989ab03fa0cc42188615000a0df41b68d331a4a328c065906b030631621b6c143028213dc198847506da0b7c170802909ee07f419888b5117218543b8876b0ee637dc39e86cf0caa0bdc1ac85c70b86095c2cc8a630a2229a42c184db1ea602f40c486910d2a191c1c5865c8b3315846d68a3486db13dc1aa836d0dc21b7c5318e8d0e62166429c437d89ee044e0fe833105f61b443988029859a292a002c56d117622dc2db85450aea162c7d8840714d228d404f84ab07ae001453185611fe5001605580ad04ba17941be837b005237240d481ab0206001483f81c502b60a0c08982c90baa03ea29cc56109790d960cd81e304ca0c4448e41c1892e066c0f182650a7207041b286710a370b7483043658c86246c1888c331352097450b85e30c2e0ca4133863714c214f41ba824314c2344c8398feb0bbe34742fe86ae8383066c0f18265038219c416e853920c107060cd81e304ca14e4399864506ca169c2cf85ad0b6229641988a19123a159c0fd83110c2a10ec24181c114c6179426784cd032e0dbc10b86b10e1e440c22941c19432120c2b388b506ea070416f82e10a3612f46ca8da319921cb484b80cb0e3a366c6fa87768a370dd43028de886cb0d9452c436d86aa42fc68243658336078c1328a19123a159c0fd83110a72191430a84831a360d9453185690bca146c69e851114d2160c32843659432120c25c837521d634ac1b28385070e0db48818d368383296450c855f06ea12a424183d3038229a42c184e30e6219820e0c5fd1d2613b40e090971b023ebc6ac47338336078c13289ab18662472394c4ab0b021d2235ac67105ba41dc39486d08d5f13e4533468989063d0a338c96d0c8625aa29cc2b30893190c86d42b384622472132c9eb0c8627a20f1c58d0c8a123c15982650472078c2c68645091615cc1ee895d119a156c188857d03fa0cc430a84491c3e1d4c3a886cf0d5e1adc17b821907fa171c87e8670889323342ad861509ee14044b185e1099e065c10b86ad0d6a37544a882f707ae171c29c41e384720acc13284490b1a19140f1848b85ba42020f1c9470afa1a244b18267061a15bc2f089470ab215f40fe8331119a078c245859505be0b843a9875b0d9e1abc32a82f70432085c1ac825701421d9c0d341e389ee13ec26784cd12d2078c84b86c18bfa13ca23ec47d0a6e) (q (ReplayFast.packedGroup 6 0x346e2448e849a330d3c66386051999344631d86ac9a130b742f48c2c9993159c6644d05a19e353a260c5d509811dde367877705d5336e01e803b053933262c283d11f1d0f5671a83d499670ce431e4ca38afe36ea650cedb0c79322e3c18e848e8b12ac2c181bb0e89321e710872e94f710ec16c85e90c2242f47e3876b036e29ec83d4c7f9ffe4282572c43915c9318e1938e3a98b3156c7024c57a0a61da2572cae510371854367881a8e9b3c2c3a64c378ef236bc15e4c358bfa3a4a618c5011fb2112c3034c2f9faa1de2616c31b0ec930866e98df2983b0ccc2f4861105ba094418785351ff6300e368878d1ff914d629a8f8c980335e46b9844f18892f462b2831f1ded2d6e1e290229683052407d4b2d83ca0902572c76b21c12b4603b8fac93a315cc4e84a7b89ee3a4a510c7310599274624883270c6920e6056824088c710e42f6846290371ddc3af472d8a2216da231c7310e3211a487082cf1f9e118a1eac31f0c05004e1ea8012870f0f041c3436d81ba04741b6472b84624182393c2950e2b1da437ec5ef1fd11b8e11c90e68d630f0c1c3469b8dfa1c52328c2390afa165a2eac03f007a1352260cb4116590a562f78f2e84cb10ec773425b863e002a050c4390e4d014e21c8c0080171594781823103f21cac3c0400584b6014c002800b04ca02843bc42659e062432050c1fd06620f741898dd5027a24342b28f0304621e043c286b30caa086472885d506a9014e002800b04b6014c24283130c420bcc30d848d09820cac645848508761942029c00500161ac412d856d086209b41ee82650aca07ec18984850c421e1432a87791baa1e04359843b066204f41188e5101420864029837c84cb09b43718313090a18843bf87310e1e10ec13289130bca0a5427b84cd06de114c2348902852b0b34481426586260cc424286210ef237540fe82f704ae170c09e87c5087609943bf870f05661e1432a87310f0237dc746855d0d3613dc27c89170b1617f414a46e3890a10ec13283130c421de46ea871d0662206c46a847d0aca028212dc00500160c4c45c86210ef2375412d86e320ee2572371c00504b6281c00588b904da158c44383130c421de46ea833103fa04f417b85c9014224322cfc5fd0589096e12d80050b3e002a328c3130c421de46ea907706261fdc466833103fa19422cfc313117218843bc8dd50b3e41dc4a34295852a06dc74944cf9b9a133a12dc26d000a002c18988b90c421de421d8dd504b62144477833103fa194409e467188d20b3435b8452852b13dc3c286550efe1c3c3c08df7052a16dc302822f08aa0d6411280bd0571167e189883486071c3c30784a91b860dd43b085ff08a50a563c286550efe1cc41aa8bd10c110996189832f0b3d002e0028265121a3c0c3bf8731052a001413286b10016276435a890d1e061e0435985650ce210c4246832303f208c410c809f1f820c0a35ac99b05b22434146cf030efe1cc41464603866a3c52132c265000a238478187790e3a3adc4e2426584ca002a22dc5d304c60d0485981531d7e300a132c43b000a1214358856d08621234132845b0e5a18843bf877909821c3c38e90b30a9e101c1b784531d6e11a451044c18ef21c7409f858e88b70994182c3231c750996358848d08760014242856d0862099417490cb0e5a18846a2877f0ef21cc438e8305190e116c87090c888b7121431087850caa1dfc865843b0c1e0d5c1aa82e921961b8c6164305827e056c2604265800a121435883050c421e04359848d06463ae42b68431029a1ccc13281f71f8215946ab809f196635141a98218860b123475c856d08620c7c0a682658f8e0c8c246843b090a1ccc7e4854f0402101c0b6836f01fa040c22c802f0e1e0dec3bf8f051225002e00288b9001609944a390e5063a18843bf873121c227fa132c00b000a22e42b1861d0efe09943988295a1c60a368708a3a84fb04cc7294265800a22e412dc2650009002e13e825d0542001445c828d1372281c191843b11de002c196910480170c7c11881f90aca3c0c3c086b3042e065c10c87850caa1dfc3878851109a09b43078e3706aa030c0ec82cf05c20a5c14a85e501fa283422c8455095206641d786030cba19643b086670016096a146c0050d6222e42b1861d0efe1de438787310e3a0a341968c31065a10ec61f813f060a274423482cd08a613dc568428d800a22e42b1861d0f0a19543bf870f0f021acc746827d04ba0a344ec8323121a0c7c0fc8231042e0d540cb82cf052e0a542f280fd149e370c1ba860508b50a3600288b90ac618743bc871d04fa09b421d8c3f0d6a0a3441c88e1014307e4050428d8ac618743bc871d187e04fc14646b5800a158c30e87790e3a0c3418f88e1187e04fc718427d8d6a432c17480051172183c61086210efe1de4398871d04fa281c4c289470bde0f84305853316b62d34237847b02ce2b941be8a7a84fb001445c86b5184218843bf87310d861e0437d90cb05d2183c2b18c1d110a221c4cd895d0bde41ec1f0824f1f0e182c2998ae504fa076c3ad844f01860fda60ec005106b078c310475b88da307235ac835000a22e435a8c35185e1d6a61ac32d186344144ec4c2f800a18843bc871d065a30fc09f83051f692b461b7837513c215a47954835906a432c00288b90c1e3084310877f0ef2) (ReplayFast.packedGroup 6 0x118c33a89d3890a293a33ac5e50cea11a452046758bca118c33a877f0e620a5418289a08ceb1d2c489445588761dfc3bc870f0e3a11542c78db501be03fc0478eb30ce922561898d6e91230f5c4e944638bca178c53185e30bca28b42f185e5149a17a4231832d0b0a10ec1eb8e230f16389423f813f12221e4c32a878d0e621e3c6fb8891112a174470980b31cde08c43208341133e0b6414a81b90eb60d6a737c5e30bca118c2e8832d0b0a29341eb843b0bd23a7c711878f1bee1bfc3c58e2508fe04fc70980b312221e4c32a878d0e62224444a85cd13be07f47d08fa9043a3b640ea8419076a0c447c783550ab60b847374fa98c8224427d0c5e50bc60b3451f4ed9836e0e2427b84d909e6296a709ced913be0c8c7094ed983fa397c4884e13861224440fb8e5e88c7161c2f185e50bd2173451f84690e7218e44cf84630f19008e011876893cb268415689e093c7178c4edc58d0c89081e10383f684df09bc6b849cb8e5e3fbc79942ff84720bfa4dfce130ca126ce1e4908e92670b7430441c19396278c0e089b308d217b431389331b6e1da46d789cb13ca3b344df49d38b0a3bb20e0c9cb0872278c23481c113a6120c229837513b615bc2f086711db21daa0e0c9d303821c2a7c6c23d05fd278e4f189e5139617cc77e89d29f1717cc6594f87849e1d7a7bdc63f1ef31db43c54f778c163dce3b48f719b5e32ca7b5c1e50326070a738c1cf1ce13d0e1e1803f009603447324f39831641ba6edcd3b1872113c6964b658d861cc47c390df21211c9e1a58d548dc3035412544418ada10c42db43e1855a1b841f08441064e24e2301c4d91ab911061f086e105420ba4156860309ee093c18682d90bde0c9c47087271f0e1afc3638773052a00145b28b610d7a110479c4727832e068470389e08c070c3416c82ad20f61dcc32a83270c0623821f0c0050dc20a8417482d91bb62d8439382d916c2183c186895507c21dfc78189028e4f183c16c846908724384393876b0c9e3c0c4664ddb800a1b8418682a105d225b448e824f05b217bc5b28b611ff61b7c30146e19bb6001415082e905b235243708f3b863a0c6c48e46e19bb625b415082e905b200143708d489bb70a8417482d91bb63cec4ae8483000a3ce279dcddb05420ba416c80051e76243418d8d489e77120c79cc48f1ad5376e2f78f3b000a3ce46ed8a0d0952281c4778613087616f618d85bc9e77251c79cc0051c2d322e3298c8a9cfb10f46f9452d9cfa4102267c5690a5a14442674e418ada3902797c6430b690f661e9874886f30f641bc4d578962355a795c33921591cb62b4872c9e4f17cc71144df8be2137a22dc54b08b53c962b08f3a9e3f011c7e14ee7886210342048fb107b2427c8064e7588622f242dd4e41886216e26d1c421081930ce77282cc85f301ec17c481b8652206a572c48f1dd1206e2478ebe8dbb012402284648da315bc2ea46c98a22134234dc3d10d350be60398436855b1b2411882f9055a0aac48646c985f20ab41558c3312190be615582d905420c4c188891d1b460be2299c1fd05ed0bfe2ac8e4085f30c4448642ad88760cbc16c85ef04a61854572881b0d921b74156835706aa032484682ff05f21b443b0853308fd368e002830d091e385c31985e305d235ac6a48483061e0c4445f4b8b8ad6190c19dc48f0c690aae2f78da30f1a1b2c19d82530bde0b6415581b70f161b3c7528ee70e6239d460e907b09ee123c1338b8b0b9a178c4628f1f09f23a4c4634b8b9dce39d43c68731091e099c3c586cf1d4a0cec2f7825305e60a847cd86330c862e2c25490a9217a24225c5c8e9120a42f4241834317153c7e46490a911893c2e2b586430c693bee187827a9dcf3b9c63fc31318fd3b9e3c586cf0f1a1cc416c8ea521c22402396c58b0e5934ce3b587690c9e36bc6994ee18952157c30a858703fa1d2275fc5e30c65300e3988c029d6315b421883cb078643cc8064e9f9db63822610cc211c452d462c58b508dab1b5c3c986d50ca610f4704852f08fd31fe2f78c7e9ceb0c342f782530d6d39262c2894c9c4716147044c7f84a60cec63f4e2181d6436270cc58b09e1381605583db08190dee2b88e2306f600ba6f5c38908c937a62c985011b930b344ff4d81826204621bdc37b080d13062b485e50981149e21d85269af700746e44d3789523602617c2f71cb2188a296c58b1a6d149e24285268363041c03c81b08a4f35ec293852d185e1872692c58b1a4937362ab861c9b930194083442f83e237921bcc42f06f2101a6ddc04d0096061a5a8c5690a222d426d1c33f0c792d465a884f09b3704cc08c4d378ad234da6cac5791e0d34760fd83191a3a396417b4d8187a243fa0e4c1e9039135ee307875f0ec21e2c3bf8d329ae317a43bd4d638af238626accdc50579355e2598519177119c621c86709a8f162c69ec5fd1a49110e23484390e1e1cc422184568d6f0cf42c381fd1f15110e35b82cc84df14042aa85e90f1e1e342218e8d0e6212fc137860885970ca416544438a0212a42f486110f1e1e34746873108861d8269cc5e3065218c269bc5110b691d0e2c483d10e85169e1eb85a6899b15a42664d339eee187226fc57f09bd1b3618c81fb0aca1b32698c33d0c7934962f6846908721c6439884611df60b3268ec3191ead14860d690c30a41))) (q (q (ReplayFast.packedGroup 6 0x20e477346758606178c143822b0216370c22b856d0ba215747828ebb097a1204186836f080e0534532450393d6269c4ec4465821641ea181c22b08ca0c0c1438675132e042c51d89a719a61dfa232c2870cea0c0c085822b1492157423285030f01119623286758bc608ac1818a4a88af115c50c4303850e178c115810b059a1dac32783030aaa1dc4281c7410dc51196150822b050e3c1475d831304490c0e53589a714ad0b1e08582871b861cd438983750456178c234843917961194743410b850e140c163870704560c0c08581e383c6346a181c50909f2141c1368a13115222941ba843b0906157468d86750f021dfc74686fb0e1e0c0c63e868908b2114c07380c702523b2a163c28709f208ac52985030e0e042c11582c71455153e2a784068e0f0a1c281855d0c1e140411584a90e0e295c4d3878114660f5c6d6891a93cf34b425d8cd88e0f1c1c11584f70b16001480647078a060a1c27c822b14a610ec2428bc11be628c22e4c5ed1dd5170e4f582ad1355140e2e685e3050e08ac27c8a690a0229ac2c5800509ee403450c8465149611a42f6870689df0344596446589062962163c2870eba08ac2ae89d31475089624289d9060a266a085c22b13ce26e4156884d10a2178c50c82870b9a115c3c0877f0ef21e146fb87190e62375432a82c7065a0c4c0fe850305ee285c2e485c304b2162c4ff8469059a438427b85070a120b8427784ed036e0e24232810b0d0e197c11b8359017a0892163c2870456178c50c845713ce26e415689850b9a0b1a22bc9a7140d0b1e4ff84390bda11a43c0877f1d1a1c643988de9059a438450b84f7059e162c2768457058d279e11585e3143244141158341130a0b641ea88ee8d9717a436549af9d0a07023a7c4f90e9d261e4c382ab13751d76234875c934f121478249a393ae0aac4cc475d86ea346c77a8bca8d97426480145939d06346a22bc1091bd50dc62f48e58855f0cfc6ca422b8bd208ac6594255862626ea115c28704561e2c32782550bd23bf415783051a623c0c46c42af9e06233a12ac22b0bd23bf419b87391e6e11a43c5864f1e0623ea115c2870bc60dc419b82d90e723cdc234878d0e62138c521828706e20cdc79b878d0e6241ec28484f70f26195436585930e7211a4237846d0bd20b647ef84a90bc61734523887310ea28e42c58e93088229ec0db822f04aa0abc1ad822b205a02f4745437186e217a414385e319661e343988457134613e4166899488af17a4659878d0bc60dc41438f2b134e173476c43718c220a1c2f189e706663cdc3c7837108d228e450f83d7135d0dc62e6828713ce0ccc79b878d0bd21cc42c3870f0f1e37dc13685d10c0e182c2838509059e0b841b881b71d910dc6199875d1c02010c11b834d1ba21adc07380890b92095c1b88033006e115a1b8c65f0cb219ec325837101fe115a4f3c2870bc6279c18281c109f2395c3c68731059a273a4f3c30506723cdc3c682870bc6173479589e71a4a273a770c9c30556263276ccd2513293a1615589a294231c7477f49af89523b4c4804593935e3b6414385e30b26260c4cc8ef11329164e18289af050e178c2c989b713ae3bc44e74593935e17a414385e30b9a0ccc31e878d0e62164c7428a1109f20b344fe4e858bc626bc2e68287066617a42c98f2b142a18f43c68d2513f9164e2f4863d0f1e3a343c685931dba328452a8e851a4a328451c4e859422328452849af935e3b642f48efd1d0a0c144be4e858bd20a1c2ae8e84935f0a1c698855d0bd23bf44d78e8589123a12698c5e91a613b6676c85e90bc60cdc39c8469147232844fe4ed9850e17a477e855d1db2122419b8f2c9db30cdc79b878b0c9e3c0c4734ed38ac236b2742c3391e5939be1e88ee09a630c4c75d87791b5e34c272ccf710ef114c619985309c6f380c31f42078a6e081a6dac4851b6a194c7a045318c7e18f42988f6c8d370dd434d4e2383fa169a709ceb7090a3b5a6fcc4311da5362628f85ba88b310ec1ba848308b130be35486a31f0929362f98e08945f037408e8f4893cb17cc77e49e384660ff24e9c43b090a402a4dfc9bf1d0922562448dc31d06188a3a1c48d1af9140e11c857d0c1e15542548313066207f475d87810ef21e146fb87410e92375432a8e011ea61944371813d06aa0d640ea80c10826140c7b1812b1e350f561ea8f0288c70c4c09e8e590c3d0a1e23187791b5e391c143447d86263742231c5e508c60a1c2f48efd1e062412143c5e5050e268423182d908fa283468d877f0e624384520447d8bca0a1c00289e508c6293c2428323091a35f418f8912850f0a1c2f2834113c2118c18981fd0bca0a1c196860f08fa158c2448d1b185e1de42e38743145d11f623185e5050e0cb4527831303fa09b421d84850c421e043bc87850d661c746ea865508fa0bdc0a18257122615940058e370462085c061835503b2069c7cf80a48ceb30fc6fc8d1a850f19d42f282870b16298444a89e113a608e419882431a51274e2f289e314c1225614385471e610a1e88285e513ca27844e984630b9a0b1c1438331000a22524e9c5e5148211a44f089e50cea173408a80051dde0cc46c4467588c619d42f4858706722f442f28efd120919d62f284630cea278418981fd14ba12ac4e986210f02293c3078a2f122615942d346758bca) (ReplayFast.packedGroup 6 0x3d942f1851f14f60f1420587c7123a27ac50c8311113b2a045b683ed16e51f1e2a4853d081612c425987c7160a2a045b68b7307da23bc1058b31208e2e0a3e3c313063e23822f1ca8d161e2dfc107891d0626238222dc00b01de116c24d84b30b9e178c7de8bb88bc712c425983c3012e2ee222dc5e308b51cce1e2851e8bc712c425a9023070a1234698445b800a0c568128aba844b002c077901b20620cac18a8f4b16fd01d600580ef08b601dc25884b3206e025c54680750a960894399407580ea12c425b81af161e083c1918b7e88b7002c0778a6708b639ac1188543096214f42598b4503ea147c1e484ef800a16e21ddca7515c6082c56f42258f8e1f0c0a8400b89de08946d680ef14ce177425885cf0b560a6c1dd809f0016233425880ef044a13bc6d685dd0b9e299c2d5829b0776027c00584b10966244c48b891d0bd63152005c30d0bc6002c7518a628bc7002c4b643bb844a17742e78a6701de13bc2d5829b1b5a0cac22d83bb0bc62b8c1a483411781116e3e1845a8b5736b42a4853d02ca058480e85ab123a24342438e3f11dd16ae80e90190a9214f41dd85e3168a29e42d5840d167a0fbc45c8a188bc70d4c2f18ade89df03bc53384ef113a2be42d68afa913b22741a78b5f0b5a2d8a277cdeb044a41542e985dd0b9e229419584550536055c0818161013a13bc0bf82c4914b152c85990550ba617741808151058a01ac596489d96fe16b45c143158962247418a896c91333d2c48e831113d507160f481c487772cac580820b14f90c564f58dc50629089607784b1096e2f2c383901f15f1066625984b5073904c625984b71f8903be27b8a671c4e0eec27b80ef000a40aa077c4b101de12cc1dd8a5d09fe13f46f985d30bba119c0988913063e1c9411284b3096229742c1822f113a226448982410aca3c0c0fc80b91c361e0417082dd0d6637dc32d82171d1e1a8c8344131845e12cc2588a5d0bd6227444c85d30bba079448982c50aca0c7c781800b03f2160c19687810efe0a1c3598df70e62030c10b8e8f0c1636dc83482e11eb503be1dd8df30542174c2ee84b30aba38ac11784f9114a22a4283850917962994186861f0f021e14359865501de079471482c5001607e419682171c460d6425d81990c0a0b84061865b0d5206f458e8ecf164103be2598a6709ee0eec71a8e2b20aa37ac5e585430a7a00142d98dbf2052036409880ee94cb177425884b30b9e0a5c53282dd063a2d3a715ce2b14cd38d627c88a69c5713dc713c53d0a86389a714c4f9122d0eee27b853d14ce150c1dd8e27800a16d21ddc0050776299c27b853d0a8616cc5e58b1109762e6c5d2c3c120450eee53384f70a7a150c00285b303e212c425984b714ba0e7c5d284d9038a2c9a1cfc5d30bba176425985cf07760e7a70dc4b1113608bc4898f03063e1e1432a83550662386a711ceab1d75386e22d89e09c0305441844df3896212cc53184f914d137ae25984b71f8a3e426f4d02f15bd0c5618a8b049b8b298c0d0891c998714f42e78cc294cf299c0028dc49ba32c445a4820b151d37265888b6304ee2aea28ec4b1096601dc03a851c8aef15dc8044dc59aae140425884b321a136fe2ee85cf053612c42598bb916222d8c55d827714c936b682d8aeb15ce0d345714bcb896212dc844459195f216445714a679b5a00142588a6109662f2c5334dad896212cc28c4d318a9212c429e84b50782334e20683848a5b2bbc5418ad9018604942964c3381e2415a5e5c4f917712f065a98b3906a62bb253dc3c90e3529964b184f912d129262a085470b69054e10081532165290e2ab8e2689bf395c39d84de8f1317ac3c44a318b0a386a3a5c06500d211c22dfc1f90aca0ce42c38611090e0f4c3a587810ef21d246d785bf0c79284e0fc8e5e90bb217c42e802e8427084c051499786a20d2c6b748b5854a06f244ac0511d8d20e606a80d91f811a3e199868e8caf41dc32b8ec08dab17cc36a44dd9c561cec26e478789ee1d8a2c9c5f70b251dc61948ebe8ec31a3c3a2cdc51e4d1cd621d87608c4b185430f87810ef222d471145c7895215747148eba8b8b17142df85c70c491c6e25984b10a3d198e2ab861e87a312a42af83d10cc51c1e0f781ae84d309a40ff830a8ceb42f43c545e583f208c43a245e3841629d22c9c5810e35163e3158f170b29140e21e85f31b7d1196049802e88af07ec18882f688ab042c01e803b05350c0e0a68732858f011c738429189f21d8a143cf031c6a3942115c4a91da5089619682c48217178c115810b044a28641638a4a844b08ac08585e30606001422b89ab0ada17942e885cd091a37e47738eb1015a11c403c8e75027604d428f82c90b162cb4720410b84560014143855d08ae042c1158291090a089418984550c3d0a46085822b050e0a447828455986628ea148c30308ca0a1c148826d091a37e4758846708e2046c22a89a685230c0c2328431050e157413683130c3e12346658da51afa1de406582910e3a163c15c8c4a88cb119422b822b0a060c144c245038216164c1434465821608ac14384650a06164e2c98dc28a070c4c4dc4465850e1574085822b112a187c3bf87311b91115e1568303021608ac14385e50bc611943b8876b1d1a1cf43278dc308ae10c42818675000a1e1c534858b201a3904289856d091a)) (q (ReplayFast.packedGroup 6 0x2bbc0968011172e00245598b930196083456c809302aa2a7454180ef0cca03b2106caef1726032c5ca812d096612d40c486910cde0e845c88b33153a0604561845f211900465778011025a2e542508b9a802300245598aef02c62a0c0ac8ad902ca2db400890328333019c034871a812f012c79440938096160a008c20f041a16aa004c009012e2d540ee81d90b55002628e809716aa049c0048ac301ba024c07f872b0021024e04b8b55096212dc136852c802301145c9809716aa049c01984b3096a19ec32f83a3074e0e72004c51d1726025c5aa8127006601342d681990cf618c40048a9d00861964739869d01262c1c13b821b01fe2b6406d8011034606cc54180ed041e03bc4d28b6c836712dc25a803908c9024e28e8b930c6200cc2d6809716aa049c0048a9d0086196473981990cf6013407e85dd096e12d42e7803d036609b414c80ff01b6037c0178ad901262a0c52e80ec83672f2c59d84b1053e087458e4009833219ec026809716aa049c25884b700122c1c01e8c3315b2037c07f826d036500260cc867b0b622cec28e8b930c6216b4026809716aa049c0198277043603fc56c8009002230cc32c80390d3a2a0c10581a28b63025c5aa8bcb160e086c0b98ad883331474395851d172616b404b8b55024e00cc32f8047163a066403e8724833300cc28e8b930b5a025c5aa81270cbe01240cc45ad87460e9c0cc451d812e2d5428e8aee8a5b09dc0d98b068a3b0d4c5cd8b3b0b62090a04bcb9b012e12942518b95089a2e5a04bc0fd0bb6177425b84b511522c7453e8b3b15de0d2c5c3821d153a012c54b80970072024428e802e812f2a5c4548b1d14fa2cec0e88047012e00cc54185ad0a592a5e53e8b3b11522c74577834b170e08740bc8a9c8b5b12c425b820b0b5929f657788a9163a1cac0238097006604945e58b07039e21aa25ec0df097929ee2a4853d02ce101c7be4a5d81de26960af8b9692f303447354969896212dc0d748a983ce1c9204bc3a3012d1cae3188b92873b0e745c84097896212cc04b8b988e0f16c4124463181962bba2dac0cb031116b67c48b068b572c1c5e58b3a8aef011c0ea8658833306645c844bd824a03fa180c20f1e99052e0a58e1c837702f40648a9680eb41647718b4e8017002c19a80748017002c40c881d00ea0cb42a585dd1f6a054418540758b6a06ec03a8301203101d60dd800b00ea206440e853d0b9e0c34318872b13550c060dd8b830376002c258807513422f2c5c78b1111520d0a0ddc00b096201d44d085ad135612f427b81bb061a3aec3c08e8d2156065c25989a50b6a17742e788d5060215dc79289a9125616ac14d45ad897a01d400588d5037613dc25989a5096226842f58fdb14b90c062d68300837712f40058075103a12c44d085b50bba12dc2e788d50e0e0a5c49581bb1d3512f600584b300ea269425889a109f2002c03a84b113422e3425e89ab11aa25a44bc8b0f03422976194892a92f312c425b81b3064a0d0a4b4c5b516be002c03a881d0bba173c5bf81bb069a29f414b44bd801601d425889a10aba25a41868ebb0f023a3485584bd032e25e400584b1134216d42ee85cf20421dbc495497986de002c2a4853d02ca05845da8a8d081e0fc44c248a9864622a24b4c00b00ea206440e8b7f0e570c4c3958978915323540d0892a838f12cc25b81e5038d1ae622a87f48b0700ec25b84b5013203ac017451d82fe03ea180c51d21a506ee0dd87f5119a0c44395893883770c6c18787c30e56238203ac00b096612dc0e5807506862c6c0dd8a7b06022da41888916860312cc25b800b039601d41a18b1b037616d45a982d112d20c041948a68860312cc00584b7039601d41a18b1b096206ec52e8dff14f501d655d8301179601d40dd84b3096229742ee854b061216d41918969122e0b440d08b0080eb17742a5830106120c3455d822f096612dc00581cb0b6a12c458a82d1064e0c8c466896912c625b40fc8583044e01d435c4301896612dc00581cb0b6a22a458a8b1b06022c641a78ae09153002c25988a90376229c0a84abb957612cc0dd85b50a962c4c59582d1060625a2589c4b3037608c448b4abb896612dc00581cb162612cc25b800b039616d458a835315c129f65e58b4494f706ec0e04a6594ca2bc22dac5b500163ecc8114a6794ce0edc1da8ba694cf3d845d84a6595c2136457c473387ba0e122f1c4b3096e405a2dac00514ca1ccc2f1800b0a8614f42da90f1026e0c52532c7330bc6002c2a1853d0276299c09d85430a7a2992533d0f10b69299687884a50b6d22a640e81bb11551cce25b84b11f1222a429e85cf20a2191439948a98e661914005832905d122965dc8b9b09762c42399c7330966002c25b81f1038e178c2588bb917362c4459384bb14ba06ec4d047c79bd22be2399c5e309622ee45cd8b11169212ec11c8a608e57152c2ee8e008bc712cc00581f509623d4428f445b930a0ab44dc400b8016299c321845a89df0f2c171445b9986002a171c1f30e35089616e872a81df2a0c1f78b9280eb193c75d400b800a002c0778bb8801701d40058a67096212cc0fa851f14f608941e582e3208e0c540b184a685c707d453d85430a7a13ba112c4b1096607d43994075801612c425b8075044a0b8c0d7800b00ea089417180ef0a9212c429e84b308b6) (ReplayFast.packedGroup 6 0x22a619c88a9127b1de46d78f3691533c0c3d1831d0f351e8e68d862109023ae43d1483586e23c0c3da46c9807a00fc3644831906217d419b88350b0e2f443d54835866e17d4293824f0b0e2f443cd48318bea31fc19b880d0b0e2f443d0480d82163aa2402c48510691f2621d8c208f6f1ef41dc87ae8e670b3c711472b866e08f4733901089ab00f401f857109a91c96733863e8b2b15e42ca471b807200f401f8cd5179e34ac107862d1a251c1e2bc8e1e8da315a426846b9807a00fc402880d0ad213447dc84f70b56182222ac2cf08a919f601c803d007e33745ea820b1a0519b66e3861f06321f32332c0451d2d18c619b82d906a9178e2ab86228b630fb407645ad85ea429a2d5c2d905ba1f222c8c55713a5160e3fa825d0d7114b616e8c3c8a3b0e4c6fe44a3904a0ee44184465900a0ee4409445584ba1152212c3751b810ee62f086d0873f0ca417ac10b04ba336a0e3c485062606ee70480fb9c061882077c0c1010d015604880551579025e2f48d330c110156077809100120dbc2a4854b0bba14f42e7805502aa058c0b08acd15ee18dc575830901f62bcc20380c107d22a4404b8103037626dc17a818515d906ee575831d090a24f207dc091093a2bea02ac0ef0122002402a815d07722aaa02ac39f01de00e40488055017200241b785db0bba12c425b80fb012e2aac54880dd018202fc5798ae3078e42240dd81c715be1f1c570842502ce2bac13c80ff0cfa41a2212c091155600241dcc45115ed0e7e0488af5073e2aaa04bc039096e12d404b439f889e0022077c0ef077212641cf43b981de02440bc83b908ca2bd42128abc88cb00241b785490a7a103c2518afa884b03140488009096212cc5718af1037604c422f8a6513f20dd451e43b981de0e7e063809115e505e625984b5074103be53a809180b2002406180bd01de02445438a6f037604c45468a77073e2a141b084d902f229c40bd8a7301c20ee41cc8fb720590ee61cf8a8508be126454441798122030c05e818114dd02460658091001205e41b78a7b16e606141a28b88812302f4048849901de06ec05c83b903e21c1c55343b995462a943028a9884ab062c02b86a90d4606f416a9068838f013c0e38e651bd506ee1e48254812302440dd439586c20e520ddc0b9016d03be06481bb01de0ee402580390122387421281851671109682e842502c22aba212c1090bb6177407e8b408773060455f439d874e197a005c3ab0cbd00260048ecf00150e1625884b7164a422457e40f981f21962005c00b001212c425a848d0709086e0fa8e4c836707840ed8b5720762c2a0a5c4b10966140427d888a8017002425884b5213e00245d2800a81df03240618a7880f704b408f8ac680ef01240238b1e80eb06cc5cf400b80160024253902300f601dc077853d0a8601d429e82f10596191203ace6b0b6d002e00480ef12d201d400540ef80fa408a005c00b02f2086c533800902962a9454c8a9303c200d4435804901de2a7a0a5c00b0296086e096812b16b1052e0a5800b02f2299c0048549096214f425a839d04360554669439d8086002c00484b303121a4434b866f1bde0e7432f803516162ccc584439d839a1c9457e421b80862b745698acf03c200d4435417981962a820a5c009204601f400584b7096206bc3928afd029605e454a904514ce2cd45d3860516ad052e0198035155901d603a8181029505e65d88bb5089a2ae20a5c04b001200fc29e821b1c0a38742ee85db0a3901d6004800b0a9212c429e84b5070a10340b0818500e902665d88acb1741024e2598e9909f214044b2400b8296002425884b51522427c5d28af9073a2b7c0ed8035009600fc25984b715e60ed404c8ecf15ea002c5718591084a0334049869f1f2e2af40748e1d01220eec0bc81e7208505e65708f4d04da37c2049c0cd0e0a12c425a87330855002e7678af515f2002c3028ae680170264025813101a2024c2a585dd096607c46f283b914ca06140058aed06160ccc0e0409995f22bcc1da8aab0a5a29d406384650132049c0948ae71e862bd204cc39d15be04c4570804715f2076c01a803f096212d432c8e7301322b343999092813304c4570804b096e12d404c8c33005e2af406d8f1f055205e4576446595e614b453a80c715562be41da839d15be076c01a804b007e150c29e85910b6e0eec3db846518662af408e84b1096a1ccc3ba44658f6e29d45558acd207e199c32e812908c914b602584b5096e00fc048802f0bb617740c0851d829203ea232cecf15e91096573860515f10e7657c839d15ce3b3c3028af4873b12c425b8f8885c707d46f241518a8612c429e84b30a320b8c2dc414b801205440a5438b975610545d04151896637bc57884150715052e00484b102a22aa457841498292052a0a8c00902a20e2a12ac4b1096609521c5cba515e509562d78e0e841b0adc2f1415180120e9c0a88af716b6108406084b1096a408c1c283dd080a29d404180a50cda1c24213858d15a216420d9cbaf08be2b220a8c3a7001208345668151018229d404183ef07150546240803f0a7a173c0ad863702a221840a481b282a312140ad8aeb10ae054412a421b896212d41c2420d896212d439983a701821094380866f166503be2588aa880230a943ff40098012126c5cd4009801212745cd4009972a))))) (q (q (q (ReplayFast.packedGroup 6 0x382c3c6873105b21bc687088fc85f707f419e82fa8c67284438545038a0623f225fc6f10e6212fc30485ef832e0b3c14b42d585aa17bc30545d18c6618d42e88f4687c715e40fd823d06660c4431d86251f1e1d441f144cd8a221332393c031018a197a38dc5590e820f8c3a4471581c2051a372c25d052d1b5e0f582968c4b07ec2bc823d1a2243022e2c33106261892289c6170b1615ac2a844e7820a0a3a04ac095015d06fe0df85131869089e2738ddc835717140fe860f0aae15f411c86230f021de43c28df70e821d246ea865507fa089c32886e3027a0d641aa80c1082607540d543d98c260f62369c40101560dea368cce919ca136466746b7890a1adc77a8dcc85cf07b417346cd886a129a0ddc313066606ea2c1c4230b051b2619b8c208d731d8c39d8ecc8d6f10ec1594149a09209e4350867b0821005600a81488d5f005444a437b802a0dea33ec0151cc919b600a8d168cd700548254663802a3b0a04ec015013909ae00a826a805f0054017407f802a01fa316c23111c917565ec820b19c1171e38a90908b5b38dc33145ab802a0f1c73045a7880241e22c1c563137d0e76024839c8ae3184c39a400d83ae0032295c0c320e1135630785c6858f00d416342078a56081a077c04301dd0aee2af82ba882304742084395874a0e521bcc56d06f1134e0858f12852f042c14b429d82160a7214cc10b053113460858fa2898315b477344a382161dba245c2511df511ee30985a688cb156c7fc419b8c26066a22ac5e91fbd10ce2198e42885b40f4004439b86c60e6a208c0dd01fd103e1b3909e873b032c1ce4409996a0d246a443e5864e099a1edc051009601345f38415189d0ee60d68e06873f15bc1654347825a04ac305429b8e5e3fbc6e1428f82160a6a0d2c5131d5d029e00a89b2801b082c053800d034903e601880f8821b062c83484f903790236061909280e30eb41da8d8e80df156c369406d849e0b5479a406b80d632f41a38cb080d70d4c393403f8246043201eccab17e61054654403b802a01347404019890a3b5c23d4017804e0f6c2168e04802b006401d810b002e00f401f806b07ba1f0c118808d1136005426988b109ee15f4804406b802e00ec085806d00d601bc038884f09aa39a404682310f85023600b808d106e0cc400c8313007609b414787330b050a3e00c808d002e20dc6ff8818811b203401d40198032005c45b403b80d601bc01d8249011a005c036839f0f6a08c4147439f80d601bc01d8249011a005c0368239051f0bc4147432185ba3c5217ac5ed0c0d0a3e16e80051a1d00ee046801700da01ac037807105e20b7401d84f705ea39a414787c28077006400b88b7063a0b74190889b0d9200ea190c019002e22dc18e82dd1d761dfc39886090bda21e201dc017003222dc01d803f114e17ac30480050ed6356c621864f08a2188217ac03d007e1b42147c03d0462068474a8cd081eb347c5e9820f19b1006600b80051d2a01bc036881b05e20ee400c87e30f5e0b741188d0e8033006440d808d802e1fd200cce950032005c3e14019807a3ab200bc08d002e006414780f48033005c00c808d0f6a342417a87e8802f02341dc80171e560c8425187af1a120bd43f143219e5602341dc80170556122c232839f0fc50bd619285ac81eb17a404683b90032223441587e909520cf4128863d0f1642f443f408d802e00644568239002e1ef42f48017003222b42c38f2b1a1232cc44987ef0f1e042c3a0803d007e17542698553215d00e612886b68033006400b823101ea17a465987930caa00e43f785ad061a18c43b28455102500e607a83b900720a3c3f140398bd232cc3c6873101ea006474a823100da01bc01c830d062216b43e682f1011a318c2d5408d807a19f466884bb0c1100e619c8587003217a4659878f1bee284c25485611b7a02342b581f90462089c3c986550d6603d474a803b007200fc31883590432085c05e82f51a2616b41f287d1092205c217ac03d007e01bc03882f51a5a279c1f28d41014a30bc33542f5879e00e401f862d081e0bd41f383e50e350bd619487d0851f0ca42d640f59a12006600c80170f7a16b42b587b70f3617a474a82dd19661e3439884e30c121ec427b858b1e5d018636b80f48033005c3de833906521e6c18685e919661e2c3678759064e1e8200bc411002e006419182f48033006435c857900c208cc20484811c2a13dc2608321051e21f44f28868851f00f401f828e89831f6c4f287d4881300e401f86af081101863d589e50f4d005e20886b90aae130403080170f41130620880190d72155c2bc803d007e1b3411980610f9a19b41908781104a1d042b890af09a1104635c84110f3e08e426044118d7208cc0fc80190aae15e401c803f09820ce4781831f0dca2f4471687810842179c40584111d21130600c86b90aae15e401c803f1c5e0cfc3c78d950e82120486a859680330ce43fd87a30d72155c2bc85e9057a3bdc3c5830d098200623fdc8010d711e8e35c87a30ff6200661b8d1a8f471ae42bc8f070912121442144c18d72193c7d5431786263af2030c6b90aae15e417a830d0b95006617a87d0802f0c5c75e401580c2005c00a801909811b262b486c88d7320d441887a3067217a431e878d0f161cc432786b9134e20023d1c8a905ea0c341b88f030f45) (q (ReplayFast.packedGroup 6 0x75400547c9a196248c3e4876c8127355c6e480928453213c05d8bc4800f065432f80070d0e1d5a0e1c5870451001e6378c6b17da001c63941a5834a070a0e5c5411d3907262dc85bb0b1607220d2c1a5039510361d983b51ac9071627481c4824f049c0958868824f32bc0938c2684d73f04206826b0615248609689208e3f1c7c4e2457b847215ea4dfc585137d229e4538df4932f0b742f488a88a6736c44cb451d8672265c6d8863c867b17dc28e4061867a01842994633874e39b2050c633014126fe2f48c868a2f10f428b49b399661e4c32a833911520d644cb823905ba2322491c2dd05b2248a4c8ca3b1c5e26424d2c23103f2085a4d1c4310ada10324cbc3391c9d25c676a85e3121111fe23f8dd31c71229e32987911461210e2ad823303f20862317c56b0c8618ba409cfe70b2e027c1e78da28d3712a434d47db84ba0a3a389c7db14bd18360fe833110850f461ba83d10e2618323dec3930b91185630a82511bad1c7e156898e81f703ec51841ab866206aa2a2c3b50c9114fe75d861f0aca071a17dc33d1ab20bea28bc3d70e3d145645385b8881310246b741df8a7e15142d940b5902602d466f81d71a1902ee42780bb17f102d60ef80b4881700241b7840a8a0f145c28a807e86e7141c1b987bc8c6b15ac31a496984ba0a624b2cd05219e32ec1a98d22928315042a385b681ff04a407f40259a0200947f04345932e347c1a28d289243048c0978c4c922704ac08f8c60922336a463b845f1b39243e070905e920b10f41eb900e91fb326c65f48e98242314a272c56509c9236e2f48e5b0c11234627c8940918b041c33145a5869e0d1462b860a8b3b16742d288b781ae0252458c53f0a8a16e2456c99b055a2762454c3391d6a32ca453c58b111a36220a8c5430a7a05442d9489b8bd20ccc1288c031b6d225609d8e528b9716142e5489393462962446c3cb078e16ea3b6c2d905ba2482003c3a5082a001a297cdb50eda14bc3c5863e90ff019c03182408d9317d43644673890a19ca3d5c3310a6519ce6e5862089cb15740e343958aae13942f1429f8de60e6205ac1db03c21eac14f8cd0800f065432e80070c9a19cc37980b5072a304243ec50506ed16b6070902c815715e42d640178156005a3d8c0c50f611ef62ae87bc8d8b120c36243e38ab20f8a087c11d021d204e0ee88128f6f03243db45138966144a3e1c1cf1f0515f62be8e908b1f17842c7410d83aa043207cc0c301f1179619a85e48eb3173c3ac42a39a52316c1518d0e80d701ac3e1471581121c5243cc8e1055a23522cace0b1c221652434c125188115562aa855b038d01be0cb806e905714040e34281857209b414047f5905633f200cc3d300310a0604281890d221fd41954191850207bc0c8484f817a030c5df482b854a31ba3fac2f31d651f363e6882a8423206c1088106869b0d343fa484384720ff241bcc2906a6310a41ac5730819152629e8549080d20660748d8080e301c440c886a80fb01f403c84709063140427d8a0885fb07ec17e481987620eac6c647e3993e1f8c1a9834b1a991f6e27d850114b51f1e0d68191103119a63ed834b06a6354a1ddc7c70776071a192c00914f22cc45a2832515fd153e2a0854e810f032c022811f010e19a2038c0cb03121a5434b865d073a01c23e6c0c90f9920ae3db87cc904b032c05e8c0a8f6f03343db4819896e177a409c1d903c2335a406c69d034d202e02781e500fd200606380cb17891f4606587d08ff7049c092811d18991d26025874885170a2c05747f5994a347c1a78d0e8fdf1fbc6d383ab1b311fbe1da83a71b3d1fa63f487ef018e03045dd47ef978602ec5fb47e98186032c05e8bbc8fc7341c1a48d208fb734341a48d268fab012c067807e8fa302f460a47cd9ece2fc460244c38782130a3e1cd0f194a0d2469444c381ae130a3decf6f1d750d361178ec506a20d3465847b7817e2fda3dac133056e04623d8c20b0151043e06e810e89870a2c261400b8092002a078c0f102310cfe19e833f12e10cbe4ec832f1335102e29e854908151ebe08582810bbd1eae3d587af03be074467a47af8f5633ac0ea8d0c8f57074c0f081dd19dd1e9e15a8d9a8f471e8c3d38be107d22f723d3c3ed07de365a3d1cd9317be0fc46d247a1980e1054697472b97ca105462445d583b2077466c40f581ea2f1c2ea46bb85b21caa2c0c5810d751e7e21e8edf1cf916be069804b0276029a21bc0d90b5e0f2421b479b899237823b7c73112651d8e0858f108eb314f4317474981a201fa39dc4c91fd91bc62bc8e488587013402782c283d3013c0f4807e8d8b373c61f45278be63a7a281cf350d8a3702192c20f0976071e0e388db029a071c46d89130a06244429388d1091e0c9c2e8864305b2243c808878d0e621bc207bc10b04be0c9407b45278a4e071c1a088da838f244c2f48587038e3074462862711d2321c48241c7922617a44888527065a244c2c381c712091cd62f489328e6715ac3218d388a4f149c4888503920a244c24285028a4f244c39988e90c4e23142938c1d0e691cce29389130bd22414399891306661cd663188da8e67328448945278e66244448988d10e6a231412783370bea149c48247338e66243c4688735118a0b44489833705d2190c6aa4735a20a244c15588da8e67244c46885f5066e) (ReplayFast.packedGroup 6 0x8344cc90b9068238c40fb83511472059c12183390be62cdc5e68cb30e361e3a106ca5520221e3c3a082ff145106ee038848f091a06ec5358a15148e161c19c8526837701c4247848d0902090c48c820d077627f419c88910375083600291031a7506ee2bc8eed0a6e083203bc5f5066e3282038c07700e2295c2468a031a361de46d78f8b146d01c603b8481055e01c418b8dcd0efe1c3c0dd85c10be60acc1e641bb8af206ea18bcdcd0ef236bc7c589c680e32764442888700e10abe1578077091a12040a68e31062e0c344b887791b5e0e547c589f4872b38c418689710ef236bc1d08579072a108c7c58a1a855f01dc2468481062e0f1c157897c878f346c3bc8daf0af20ce45268990862f281c2c18a2a80ef12341e38077081611242b189e5062e2732205c9e9142e0c4c4024077878e1234240840b00ee279435b883f00e226b203bc07708170f1c246848103c6102a1eac34710d50f1e1e3848d09020534718830d1e460f5421d842d0c461de438e8e33089327944fd442d900a285a1eac3c7091a0534718830d09020f5452185e30ef236bc6b1807713d90f561e3848d029a38c4186842c878f0f1c24684490bd2116c4c082d907aa23aa22dce591a3511264d482d907aa246a216c557100a384c4f943c7891a12041e3442983c6116a1e3c3c71b9a1dfc39881e3130a16644ff440b90a2213403889b8880b1cc42cc43fd8646134a1e6c86500e10f1e1b88dcc87771cbc19c86530f220af21d0c23908910e2e23489ac870b399c15e435184722952004c0090f5d0c9600488b6862b00242ce409580120252162c0091e390a7e0048550852700242ef42838aca158c477420d8472161c21d863f0f1e1e2c6fb87411c4a0ff423c84770a521b8c2a2865084130ce45e841b3944a3fdc51141ab8a82151c2d941a58dea10a20ccce03146105e62f582df09fe18220a8c981055626d20a5c9af14d104c62f4860880c3161c03040bb9ed6069204cc09f0175024e187889a81230c44312407b825a244a03bc4871c1a1dec1e985c1191611da03ac4050da501c618981aa80ab12ec4454015853e1932004c01500aa126404980090962173c03a8077086201c424483750c5e225a03bc07503320a0c0a583c680eb0664028804f009a024c2598bb516462e7c03a89e680ab00540cc85430a7a01542d9849b012600241b7854900a201344208075026201c602881991082013c259884908d22e7202ac015012600241b785490132013402a819900a2013c020803700ee01ec04883e9070a2bcc562811f00e101ee0258051012600241b7854903322eac55283e9071620f200ac093002a1d6424e801501261d6424d80930012005425984b10b9e18bc28c853d0c6e01ec1dd809300120dbc2a480910263112c106407b812600241b78549096612c428c8ba9176a0c5404883ed02c22a2a00ac07b09320052048c4b3096220c450584f9141d01ee04885430a7a005424d85b300f6024c004836f0a92102c6ab4091802a150c258853d096613bc149851880f7005403bc09309362eda00ac151093a05e40048209085a00241b78151064a163410483a106a20f3429e85430b6e01dc40c81310ba6177400a8183058a060433580d5085d01de03b8a1100f60f1c0488009006e0dbc0c480710d2e06cc37a84a187d210aa1a8c009096212cc8238351085b112c57a43518012112c59f835106a62ddc04e8b5887432294104420d87d22e9a104c151093a12cc25a83a101262bdc5d7812d00120ebc0488151064a00dc2a1853d173e0c5421688191be20a841368209176a16dc5e58131161a3ce459142098122024c25884b3208e2d0c1a98b5d013a40ec1068b7b161a2c8c10482c6885b024c0488ac900ea423400a8ada881712c42598713085a12242428a00878f00241ddc44b17610c963228150862b024c0048baf089e2ada0a8c00914ba024c5db4099809a01440cc809881271234049819900a201340348497092612540a88099850621040a5809885070664028804d096212cc438888f114213e404c410381b20f1c33e409d83ea3d92049c4950126102c2a1809d09420024258853d0966040c27785b317722eb4547842d07da297a081c0930a860274250853d1f76176c80c84b309620a0a049c163013a12842a1853d02ce040c25884b72112177414e84ef0b6622540494103813a12840b385da813b0c9418a815902ca2274247809d0bba2f2c14b854a813b04dc729810312f20272192c31502ca22742dc8325207636b2192c53d0a8616dc004836f09620c941dd83510f8d16e629e8543096212cc28c84970b710a0e28c82830bb122760b18315892e00241b783148f8f102c004836f096212cc44e87c716fe297e4188a0a94bb112c5d948a594ba00223e3c009160a12ec5bf45db94be2bea2ecc00906de12c44524077826201da141c5d30bb6176425885cf03da0a0c3e34a5f96920d445c14a5d8896114455a4841801212c4420837510d927e61428d7a8a97152c2ee83091be228f403d89f8947b3d2c7bf8f8093f300241b78aeb113a2a041be8ad680f701ec4fc4a1180120eb41d78ba6941307bc14b49f995ea048c55e49e789b221ba452c8a51ba2071a319c4150c6506962a08193034927166ec8186924318146d548e99242244c4748cac90d317a47f8860a8017))) (q (q (ReplayFast.packedGroup 6 0x1df42dd837d0a3203d2052cc070006320c05e848d187204940c486910cde3d8c24a8d350f42425c2498dda8007000462d815f02ea0d12000c0010006003e24a8d348007000c000816317a6000c65280cb023e062434886930d0239cc0079095014a34b41ee90971a5e00040ac84931906243c69d400f800202140ac8c828007329406580010902047c5a58b47187203740018bd303121a4434986970d0239cc33b86e90dea40b4826841108720a842fd824f1f0e1af43a9870b00ee119c22983ad07da021c84a904f1d1210ac007855b10fa06a2001c0010006124c69d4003994a0004001815d1905000e23380cb211a117c6ed8ef31a5d000669f8ca5000212640a28d3b1a5a000c10940018002129a0a2cd3f0932112c69d4001994a047c69f8d350b6a1a4434986811ce619dc0008c8302f6301c0808bd302aa056c61c8d1f01ba1044826827504da09e41508d0f19b204ec1734001994a34fc69a80cb027e41ac0008473028a079c60341458196423483585fb01c2047c2da86910d1a19bc2338b4b168e2ccc0448461028a1c5c129875e83cf0a8408481851a520a8c154813b19e2079c1774001994a047c24c8d350b6a1a443468c83019641ac34b804502121c540008c0709de197c0e682a1030a421c1514213889a30e2001cd3f00062f4c200839b1a5e117c046848909060e1c7748a38800734fc0968b4b168e027c06180030312320c348869302f6055c33786811ce6301c68f808301da422c10980a30b1207e41ee83e701ea3bcc7868d2f1a82417c2ff80e301ca1d1a001cd3f025a030c0c4844b1a5a1a443408031089a0df461c83dd0006316c070905f0975000e26980e9025a062434a81831a5206040ca8c0710d6088c67887b51a1e000c2ea8f0d1a8114661ee83ed1e1a34b2277c3a7075a34bc7798d2c89a70ebc1d48d2d09770e6c69744b787c224aa25ac1f9046615f2106c565041912ce2448ed089630354800448b81961d9a23cc0e10112051223bcbff054a2fb2170c34705c20d5a1c7c38f09fa3d52231c5651eae3f8c10b4449a00e3c0a21fc3e308910f460b2828e8717156c11e83098d661d041e8425b817a032c20d403988c6023412d83390072123c1f2838b04c60c221c5c97f08d21b2a184c039091e0f9404685f304b60ce470587930caa1e3c3a086b308ca08f438384f7106217f4184810b07160c6c1aa8ec1204d0c2619386170c6e14ec2a08309029e13b421f829288cb3cac0e34463811a17cc12d83391c161016202878c871722fc49f85010e0d096e01c8339011a096c24783271e15096e2f9863d0f1a1cc412d894305ba438212dc48f00df053407b403984b601bc01c8733071600e41948339011a17cc31e878d0f161b3c24782cb073e154c50588eb062207ec17b824d097d0e2e01c8339011a1ccc2f988eb0c7a1e343c586cf1d4a260424782cb073e14ec50584f91a7a283a037c25b00de00e419c808d0872123c1cf882b0be6382c3c986550f161b3c3c687190f1e1d043598311047a11241aa86050db901be04685f30672382c510878c80730ce40468039071601bc4a144498af2156c18881fb012208f4787846506aa165c1ac81d9076a10b609580f880df17cc705878d0e621e3c359848f059a13dc280893f04ce381c186806f117d0e2e01c8339011a123c321862f1dd2173449f8f3707161e344688a2087173cdc692878c850f0db42214039811a0c3c2f9803884b702342f98cb30f1a1cc412d82871259096e19c825a850f0e2c6db425b891e042c1cf862f071626c436589b4811b27fc19c808d13fa123c4ff825b0c8627ec2bc82bd0f1e1d04143893b073e239438689f6850f02344fe825b0c8627ec4ff82bd0f1a1cc4361848f0bd20b74499845509ee27dc70383e5032e122c4d6425b84b624ec4ff8d0911c9096e046881b13f9023612d861b0119096e4ff828712f60c1412d428793fe0cdc2fa88e50b0e2f4212dc93b11ca0dc46e3408d935a27f404689f70aba0c4c75e89fe811b26b4316808d0a3624ea046c9fd097226b4189833103fa09b44728f030aca096c14387810ef21e14231808d0d66375432a8667042e1eac1aa869f03b2095c0d344298f0a19543c086b3042e17bc1aa4423927e0f8c4b1440b85ba21a21e8c465032e163a1e3c947141a3b0447743bb87261e7a1cac10b1ebd02ee5e4908921e20a5a03bc48f072a01dc52c848d14320f4c4d58c2500e212041dd810b0b860c0c002891d03ee02ec2b38a350bca16245348b5114c60f4452543bb891e0e5403b83e1135501de1ca848f090201dc4cc88a7131901de1ca848d091e12041dd840b087617d41e39105065a308403b89f088170eec1ca8497091e1204174843b0bea161c19b8c210f92253c1278e0916c219d21e3c6c91dc10eee1ca848f066e0b642c3886908d228e21cac395000a0eec038848d09020f1c141840b13a6263a205c2830852097c19183030a82151c30e877f0e6241ec27b8a490b660f3606c8e6b0dae09021e3c43b091a120414183e12016263a1ddc6b5072b0d44240848d067206ec79f43518bd23bf218bc31f11b10bfe21d8f088567162434d420d863e384a0ddc5650ac6239a038c48d091e01c410681bb14b2275c52a8a0507c6242a157c9fd112227c2106c071091e3094246814d0376296452a8a050af2) (ReplayFast.packedGroup 6 0x12c03382490f2e21843f882f102f20b7449982131b6e00f427e812310d6096c1eb88828493135c00f80670c861fb416e84e30492223a079c1a900c2001472b878d0e621e3c3a085f109f603cc49987070f3903ce72b878f0e82125c139886101e621da139c39f0aaa08e430042498ade178429041a9835201840028e5703cf1e2c3278f030f4906a6030800503523de472b41a990ce0e4c72b878d0e321722030c06103520014028804f10b605dc70c84f70ffa38bc7a7907a8353018442d88631c7a007400d801f004221742f4849700a2013c6b8878d0e6206a443085730c4e1f4c49984f70a021b0427988590ffa1734133830d16c906a66b8878f0e82125c00f806710c220f42ac86e309ee140442c839f077101860d480611156125c518878b0c9e079c12488a3049b3c0c3d94249803e019c32188a10a02222c2b785e1073e14820f3ca310f1a1cc42f481e70c0d018624d849700a2013c12484f700c2190c0bb858b0a2213d42eb824d0bce00142c28a3111b61e343c582dd05b2193c40487cb1d76157418684be849b22ec40b858505b2236a030c49709360924032806300a2013c03380690c8a148c1cf83e505e2092c0308fe504e50186025806300ce125c24d8645049201a4291824b0f9a099c1868065073e0bc41f284f700a2013c026857509c209cc15082c3059205f4126806105ba00f446d906b21b631ea030c7f900c21f3a139cfb506861f8c13982dd05b21f2a139c051009609ca124c06500c60144027804b00ce1b0427984f11c320bbc12485cd0a76191431b83271f6a0d0c3f1896517ea19a430282739a961054604420f841e22ca0d4c49b00a2013c0d4827302ee38642c584f709ea179c00285850c721e3438c873120f6014c3ff427383ce05fa109c06500a2012c026806704da0b741788c5f18ba10545f441e788d221ba0d4c1a903cd083e45d85911111079e3228871092e00142f48a310f1e1e34746873103ce0e7c1f287d7183a20820f3c04d00ce01a443685231862140463a41a9893611a40bfc051009601346388beb082a31b20bbc051009e162c7f241758b1a018c033823902e905c60b78e2102e105ce12190db0001059606b80ae82b70f4414b4149864e0cea0a2c5790ab608f40fd863b062202443a88812824308f4087c243000102a60fc838a813315e4199843f1c3d00662b18018801313242078008809303a408c400b8016303c04c8c0d009227e45f24049809a2fb404c8c0d00ca019c02482a106da09b4178404981323034032806705dd002e5fc801f00ce002c139800b009a2fb408f80511826013c5ff806500ce00d40e78049182202a46bd8be5028a19ec261839d182902a60278bff001601345f68bbf041e05240bb4049809e2ffc0e78035009a2fb408f8051182606541d28049177e213c10787750cb205241f88e7317ca3064820815917dd01260248be5001635ea024c04f17fe073c01a804d17da047c0288c1300ca018c0338069028a19ec145839d01523052005c06500c6019c034804917ca002c42787d10986043c14540a9880602a2087c403182202a62288c18801709b40268bed00922f94208867b0dda00cc08f80511826013c5ff806500c6008403380690016306c0548bfb021e3e746088361024212e41bb815b07ba305414583ed177d048600f8067035d043e0288c1300420e940d440a984da01345f6804917ca104433d86a10066047c0288c13009e2ffc0328067032a073c0c58301034e0e7432f8bbf097230541d2838118210126136804d17da047c04c8c0d00a2304c0278bff004201a41448bfb021e01245df820f06020b1c34f83a50cce304426280a88093043c0278bff013230341448bfb039e00d40268bed023e01446098021032a048460a907d009104861d3886a80930124608410f819221fc0004099809e01345f6847702fe079c04c810f17c902661098bbf006205fc0288c1300ca0084033806917f2026409083ab074a0e9c60d8c11182a0dfc7ce909f07ba2fec25c843302e504860bf804f009a2ffc5f6812102ca03841a78bef02ae303a109c16104262fe20f3c01f00ce09b40f38273835a2fea109c34f181d079e0bf804d17da09dc1398be5181e05840ab8bf9109e42345f741a99f3a30420bfc04d17da0144609845f0e96305a0bbcd7b17c905ce0278bff009a2fb4031806708ee05cc5f28d7b04da41a434f86670f6205d6124800082e709dc087ca2f021d05960e982a50cc9056e2278451182e127c60c414584f2104207ac047198903be7db85ac81bf0a94052c11f1ed101260248037074a21aa007c12d076e21aa001c3390e6d00060018ca50256343c0008c5b024a30e407487a71be20a141a240038002316c00181771905000e0078d3b0932000c652800f1a7634fc0008c5b1a6a032c2da86930d2e1ba437a80a5030606046948c070f4242147798223005a0d7c6968cf107d203bc1d68377038a10ac2828d40814b329469a85b50d2219bc065800118b63d8c0c08c06801f000462d800f187220640c181811a52301c1118cf1056e01aa007c003089a34fa001cca5091e000462d800302e6320c0078c39024a037c052816717a6030c14040a58002316c001817f0689003e0008c5b000605fc0b283448007000c64180a5001e058c0b2849308422f4c69d8071025a)) (q (ReplayFast.packedGroup 6 0x1634079c239021d02a618680a881830be425340a7865212fa04bc31903f6118a045c11f1cf6044203fc58d0241002e005810280eb002c13540698016141a032c00b085d018e005807480c3002c10d4055801616aa026c00b014d012e00582e28083002c1bd403d801619f2017c00b0cd900860058e4c803f002c6f2401d801600ba00dc07f00170154005801b10ee0084025804d030e219c19688550b0a3dea005c02100c63b343c5864f1c4a002c24c849d092a00f400d801d00c2121468d8844803b006c010800b0862007400f88ae803b002c24e81748037002c24a849d003610c4020401b80aa002c032801d0036206c083816502d5018e0058495093a008442b89e510c2206c031806880cf15cc0a24055827e00840a6805500ce022c199847d11060304430408b9046241440f4055829a002c24e8055090204fc010881b1dd2022c19c809710ae208c3ef87610f59025e36a8097103e030628b8f26812f3d14787879c8117219c41088550fae1ea443683d70b0a094418784a90ac20bf2034c81f183a1f4a033c82108fa21da031c06500c60074193881b13a2231202ac13f0042019c0a688571046219c199874500a9019e0058495093a05f40a6802100ce00841998d8a80cf207c448882080ab3c3c3d640518be61d32010c021093a002a027ccf9054a3522010c00b00ca0074010806700d2013c247881b1dd21fe4083838305e23e94296404f8016126424a88bb009e214c244803d10f5013e0058431041e218a01ec051009a2442005c03d001601060ba806300ce092c3dc82310001007e4f28880802308cc000400b80aa002c19c88628017015443180550022163401e80510042012c034800b1b0e36141d3801f188e048c1ee80f306fe360a00fc01f04da004401e8d8700a236141d3804b001603040268c6900aa163420881a50cf5007e008803d1b0e01446c2804b001603040278cfb009a31a404580550b1a010400f80671af6311c019811d012e18cc0e781ad19c5025e0288d85074e012c00580c10b1a39740268c69023a00cc0278cfb0082197407a81d30912025a091c0c1084e1c04381866f1ce63d8c0768c8f02aa2f6a079c3e907da362c0b18bda81170154008858d007a0194028804f00820074010804b009a01a400588610ad634e40798107196e0e0c615812318d2361c67d8d85188e338c6c180c1074e037408e818b039e0d8402f86590c66192c37c83df06ea0fac04583971946227a091c86106720cd4198881d18c620ea02ac011007a05dc025800b00a2088c6c384151b09004602a81231176004443141778096002c028804f19fa105467f412380aa05f4025803d10c6014466087d10f32183c027804d10f617b44448e63087a214c6fc846702462e8c6378cfd1922118483582a70e2d048e025803d0fa2002c0278041009a10541c68c7319fe324c08f906b021b06e4435406190961cbc4414055865a00f4030856b1a7200443e98f370f16389402a8635064e307440f4055892220f43978856802300f42b58d3901e601a40108383003a0194083804b0016014400884150e563644228848f1b390046008805481e734e400f80211dd2178424890b480ab00840348383196e364c02a8ce68023012c005806500a2019c034817705da11c403d80111b4101560288d990096002c027806700d2147c6d381a900a9018601e804b00160cb4027804d00ce01a40308e390f1e1e343c5873d0e6203cc0868123112e079c20a8c7319fe0a9440b81770a3e05fc45141e780a2013c02687f50e9e205c0bb88a2824717a432785850c2200f4025800b065a0144027804d00ce01a409181e709ee147c3038177002210545d187f510121574102401180a2013c0268d9918e633fc22f801083cf1614308804b001601440278e19111612a42ae82051b3233fc20b81e6840b012c0058051009e10542098cfd03cf088417541238e7a184401e804b00160144027806700d2135c28f817f024606a46cc84130a7e0144027801f00ce13940d781c70e52081436841a9882a136467f412382463d520bfc4f90e9e048e20a8da6821b0cb471c878b0c9e1e3439885850096002c028807b065a0194028804f0bd2043446d84f70b76386411790f10e4a3c0c18987b309c60d04413410d80a2013c44b860909c613dc70c88a281e70cb471c878f0e7a043401e8ff7114603cc3c38876821b00f47fb832d1c721e2c327824d065a00f4025800b00c6019c079824109ee000410e84dc81e7018c03382410b7501ee6b084151ab90186196886103ce3cda01ec1a901e601ec1098061000a395c3c68719092e007c033803d059e0b64086864306520e7c40781af0dc904363de887680f72184321885e807b01840028e570f1a1cc42f8860900c2001472b826d035203cc124878f0e7a126c0328051009e0104025806709ee13fc27e803d05de0a84139817f11fa01ec091836d0cb6197c5f186a90d461a1c14481110726164c0868c9882ff0104435811f025a05fa139c061000a395c3c986550f1e1bfc2bf804f009609cc06580bd083a13645fe427380961edc3f482a104da01441ad832d00f60db45f181551b7501ee02683db18a100f602880410096013401e807b104a21aa124c7970c861e52109c0f3035201840028e570f1a1cc43c786ff0afe17c403280510082) (ReplayFast.packedGroup 6 0xf45b8802f165e00ec5a6835315d101360ac8ad4807700f45b884ad0952002c01d83770272013424f80d716f20fc453f403d895212b4005803b007a0dda021cb71007b0fb41f48a7f02c62de201dc3ad074a2dc45b78ae9027200bc597803b153616bc06d403b827200bc02a8b2e80171bbc37386d90d5219fc00583a300ba0ebc1d683b1074a2dd45b88b7d16de00ec597803d1562010c0698a9b00ab087458b84cb005a071201ec6810079010e0108ac1095e12ac09c804b03d22d3445a8b16807b0084560904d08220a8413682d118462d3201dc00b07622df41d68b71075e2dd40178139004b2ac4228849f16f1002e57486e70d020084560803d16ea0094558813900760324065805b00862cbc5b88b1715aa002c06f8b4c8077009455880370db200f45ba802115820114024805f039a00ec59781dd03ae2d3458182891bf500ee0108ac1008a012436c803700be073401e8b75004a2ac409c8ae90dce1a04374805516e200ec54d874907962df42bb81db162e2c0c0bd818f15aa0a84052403b807a2dd40128ab102721bac33386e70de600dc02b8b6f007603542d88a7e80af12b42558056804b2ba401e8b750dd21a4c012806080af10541cb402595d21b6433f86ef0d46008456080570192030c0658b2f14fe2dc4005841108a22d341368b790342100c0128b0280c300848388ac0807b00f42278ab08087030c0aa8a7e807b00dc373803d15aa2ba4374869300422b040aa852b14fd00f60108ac1008a12bc25680e10c8e02040448085153629fc06780b680771b6437780211582011402484ab09520ef435781cd00be0334597880b007a07ac58b8b4d04aa2c0a010c03b16d6010c5ba8021089e2064558404395d200ec5b580370042012409a80f115aa060454d8043017a02240304119894a2e0200ac4ad09560ea400a40e986c60efc1ff8fcb09d2064c1b4829e81b70d4c5a6403b8076008440c8b7500422ac4226807716f103463cd8b1680c312bc256811901b6191c16b403b826a0f0c238402182ea2c5c0cf8133056a2d9c0cd8b6b007607340ea81d116fa2cbc01080d104462a6a01dc0e9156200cc0cd8b6b033e05d458b804702ee2dd41508049095e12ac0de86a900c207b40d18b2f00762dc41d9817f0cb500ee1e080d90075068e0cf82b516ce0d2c5744061854212bc2558175162e06f4353869d03362dac0cf813302ee2dd42548b030f8601841d983b716e22df401781f5165e130c1058a7e801b1a7473984a91a2a425c53f83dd0019018615084af095605d458b81bd0d4e1a742548b030f86067c15880e9053a1aac39f86a9156200cc0cd8b6b0266011c024865b017201845be850f047e09f459740e9833e05d458b82a1095e12ac25480e91be23efc1368b03039e3e620cdc19f02ea2c5c0d18ab101d2066c0e78fbf1605068e0bb844f16e9067e0bb8b75033e2ac40d1844f16d5068e5a68175162e074c15084af095606f4353869d033e2ac40d08b0312d205dc5ba86050e762df20d0c4af095209dc0d3419f82ee2dd45a68175162e074c3028b7d14da066c5b58df100130f14372800903de132413f419b854212bc2558175162e06f4352804702ee2dd40248037075e19342258b7902c62ba40c6c0c314fd062e3028b7c82ff032c5744177826a05dc0bf8b17056e2d340f082c116f905fe0bb81d303aa2d342638b7c82ef2ba415084af095605d458b81bd0d4a1a4409a80490b6a3e945b8417595d20afc5b382b706922d3202dc0cb01922dc459781e500a9012625784ab00b62ba4092812b023e2ac45a68ac100920a8415b8df1162e3e540ba404995d2047c56081251562046c0244175895e12a41368289034e2c0a0b2c4f709d50516435812d023e3912094c33303f60c446644123863a24cc7728db88243258c774896c818f278477489ea802f00640638123002e0014218848d0ada101c05688b1048e077a00bc4b9018e006409180ad06de0fec09086430862123470b84a721de00b4186856d0292027c00b843b0952184c0948951119a24e41eb856103f616241188ff28253190c70b830d095204a447082030a260cc430a85eb122d0486090848512da2474094d0cd1b810486090896d12a208344664121800a10ec090845308ce37e2091c019091a031c25c800509810486388870f1d1a1dfc6e08f3b1b662472063c00502e5006609080c7003223bc32b89b88033048400c81a113950066063848306ea157c1e9814502421f043e281231132006448e4123818e23840a284830c26157c27b850109f2246c48b858b024623e421081fd0565031e063812914320c9c1f08e3b130904a647781210972121479087810d660f1a063c145024205943e087c5018e24741938129027e123c00285d0825312a461f82bb0d8a1c84387845904e217fc2b840c789060dd42af83d3063a006631180190f021dfc74686fb0e1e3ccc1fb8c7d0252067c04283b5018e39fa0b2c121219a10920a2c29b02423a8c47741218242251a094c43b09060dd422c812908a504862af848306ea0f4c3f987f709521cbc14d826513961c8c390865309ee076c1db86fb0e1e1e0c1fa868908b2108406381290cb21a7409083d9033615d44b58123134e25b2091c0050ad616ca090c18d040e068a03fc07f038d04462498076820f26c460e893e8207)))) (q (q (ReplayFast.packedGroup 6 0x255c280895880b320ac48440578bee0eea02ac33705b221a2026c2dd12b5012e0e380171219011615588ce8087264c021899d02222684025856b0c860112025c99f13422624766878b0c9e0132022c77102922494234809312e5010e4d0804b0086267c0228779009b3c0c0e340438c4e25fc2478042809724942bc8803100e071c2aa804505ba17a418d823d0db61d443b4860b0c12165c1ae83b30a1a0d1c59a40459b5e35c2021c1c707c625cc0a680f71a122492017c04b008a223412f80430b7600bc2638298808b012c12f804520ca0902025c03500870c0c026849d14920f242a38541060a0d3487d804b008610c43314043879218640a6804321f6012c0b484030129013e0d78394809b097c1e6401d84020072024c1f5141101160f886d68087053412f8297069a12c4018816e807f295c00b8a60807b23cc5158d09129100ee16e8950806f05340b740198032283201ac4a7006300d4018848f092e124c0388a59091a286439787210e62125424080371fee29a42f5803b12da440c6db403b8ad2286439787210e621c3c0858671149500de52c8a631de2292a01ac031006a12340f189f30506274a01ac031092601c42468495092e28ec5038a2b08d21d7468d8a4f0efe3fdc38c833d14a500c624684950926125c01a803100e2120401b808d1436066468d40378be600dc4f7846901f6169466340379a361de46d78ecd1cae1d740d94031806a04441508493091e125424b8a390be60ce4659878d0e6200c416690e109ee3462018c5f30c7a00c4234878d02ce057c6d08cc70e32200464a906b00a500d601a848f091a1204157872f0ca61e447234035891a078c4f2808c805b0cac51e80088017150400540078066001a015ca63002e2962012c56d080d00866b589211b51007e73c85c2801300240128cb4801300ac6bc802118ce007c62280dd00662e140048445005a35d41d480350cf21a147cb80ff1f4e093c2e386fd05b6076c7504035803e31140108c67023a1a540c48cb4805b007c0158c011af200b46224031805635e40108c6708be35d400f8c45180200b62268743212d00ae0108c67003e311408e8b85001232d4012802b03121a4434986810cee1d5c82684110872093c1698cb91a921afc263827b03b635fa015ccb5004a0084633801f188a0474019804510d600ac24c8d76805732d4012802118ce007c622811d074e0ed46ba8d7f03121a44340802d2099007e0108c67196a00ac6bc801f191a0094846906b08be0a846ba81111afa129c1cd844b1ae5007e0ac8cb5004a00ac6bc802118ce047c5c280091afa129c0bd8c0f03121a4434986f30cde1a04739815517b203b4041908b07ba0fc41f983e70b12028c6b981f90782425c1bf86611aea0d7c00f845f20be022c1cc80e501c617e2015c02b1ae60f0c017c13908e100ae24c8d77092635f41f483ad196a009409c802118ce047c01781891d12021c3498697039a1ba437a836b094235d41b0841506ee303c282802a805f12646bb84931afa32d40128bd902de0084633811f03121a4c739810102f6303a016c2a10042319c2638ddf009d00ae3ea83cb1afd009606180bd17b240e460740218042060c6b78181181e087c1118d1f19f207c47ac40218306102200fc3a9075e35d41b18d72802b120c2448a50801b07bc2648ced1f39002e2a380948013010c5ba8021158200dc0048ab101ba00fc34086910d1601242268ae916f2062402c803c8013010c01d800b16d600845608b75006e003453f800916f232745b783a9004a1be4574868b0b5a0132006c0370076002c5b58021158234540aa8b6f15d22b541d480ef00490026240809f001a2c0c00a8481013e0034581801f00162dac0108ac114da12bc2558b4d005618145be8f9d099200b41b38363032206c42688b6f052600241d48025044e1bdc58b86a9116900ae0058b6b00563e740c5401f80162dac00a8b4d03c2074c0688b7c802b3efc075816e801b002c5b5803b078200340eb81d9165e2d3406c8064801b0084560800d16fa0edc3028b4d002a1a5c2958ae8802b007c0058b6b00760f040108ac1008a012432f872701720194597400d801a2d345748037003e00ec0058b6b00422b04022804914da030c00a808b16de0a8415280e9162d003601b801f00162dac01d83c100422b040228049026e012c0178ae901722cbc00a818916de0034349401f80162dac01d8033156200d4581803114fe01545ba80d708020f042d38f0d003e2df43028b4c80ab035c1e081390b4e006a01dc03b16ea010e24d8b80807700ec574403d80162dac0108ac10df200945b7848d212d00de0058b6b00422b0422f803680772dc406583b300162dac0108ac10092062434886f3004a00de7798b6e804b12b4255845f0731002e0058b7508962de42278ab100422b040ac8ad515d201dc1508163031a41aa005c00b16e200ec012400b801612b425483ad06ee00ec558845116f20fb453f803702ba2b5201bc03b15622ba40658037169a008456082b920d60b4c043403795d212b4254800b075a0ddc1f68a7f00762ac42288b79006e032c09d802115820114024815d15aa00f433b84bd04da062434886950d02197405281cd05420bb201ec0450d06196405281cd1eb900ee00584ad095200ec5be83b106ee0464021403b8272) (q (ReplayFast.packedGroup 6 0x4660038814820f001c4084101800e25da07fc007133103ee003899481ef001c43a40f3800e21ca078c007138503be0038a1e81d7001c4a740e9800e273a073c007126d0396003883281c7001c41740df800e275a06ec0071355036e0038a4a81af001c4f540d5800e29a2069c007146903460038a18819f001c48e40c7800e1efa061c0070f7503060038a28817b001c52c40b9800e0caa05bc007125102d6003896c815f001c4a940a9800e256a053c0071195029600389668147001c4c14099800e2512049c007136d024600388ec811f001c485408b800e2402043c00711ed020600388de80ff001c48a407d800e28b2038c007147d01be00389de80db001c52d406591aa0ce42c388cf000e23547bd88d280bb001c4ed401f800e007a016c0070059012e00388790e3e170c10688ac807f161c032401d84d200741854039867e0cba013c1391f49004e6328cb120d63222008cd6b1ac20fbc5eb400f9ace35ac2268c42800f001c5c5800f1c2e123c009806d094e05c4832866301020842003c48f0022004c036805d001e0c34253803f0d62419403e8039036a37ec3d181611efa012c0578c2b1e7a1b840138195016a1f34000806b210a20dc0c187ef0ff6001c43585f31365012e6408086807f003c009848f094e01b4008906500fa37ec01f824100d500fe253807d20ca119c2f4832d1e6e1e343988db70c0e13dc01f824b0af6000201fceb1003339d423840178bd23282008c06d00ba012c2478013001e129c832807d002e00fc1258010802f123c009800f094e01f4832805d0482021a009c06f00da123c009805d001e186c00c80170096031c112812080330064218801300ba01c403f89b1137e26f203fc05d00260064218848f070e01fa038c06d003210c402e808b038e30740388106811701741c3848f002601fe007803909063b4200cc06d001e0174009848f0032385c186808b007e01fc49a8d0911b9022e00780f280ff0ccc60e86f1129a258446483d70ac207ec7c74019870e0064241807f1b2d00662108019011626d460e894280ff0dd403f803f01222582045c019020e023c0454091983a2772047c3331f9a041a045c26f1259021e2b58514808b011446c40859ab60fc45eb408397ae35ac1f88d5a810304e40604071926204a44a54013802601bc4ec805d149e003c40d895d0cae2432009c01300df003c2478327029a1742009c06d002616144dd8c1d1291004e007881b00de0ccc2f48e090f161b3c02e8c1d12ae230c3ee87d9062207ec2b08f0f05ee3e3c4a4825704b2023c009406f80da24bc68488d880db003c40d405d801e2b9202cc24307420002007c00500ba190c24b800f00b22374036806f119101b62f4800f00ba190c659878d0e620b7487088fe80b3190c007805d092e01641998c1d1192042c7cd88eb04ce071c2f485871c121e3c73788f480bb125c02c8267001e119202cc32900ba18ac314830d001e190c036805906660af43c78df70f1a17a479582fb0c1a26cc0e380bd0572110c460405986660162036cc1d11910176007864300ba0c9c46e405d861a0c9c00788bd0672016616e82390709003e0078327092e003c0378497001e0164196814d060d0166321805900ba34242f489270fd615ec3f382d900bf32cc2c386410f1e1e343c98055037237dc3988655142641ec1ad80bd076e0f52007c05900be01742f486110c86125c4ba82d900e212a4007806d05d224d478c85bd0636140c2238d4480db003c02f864300ba01640858f9b02a225d419b85e919422752007c05f0c86017402c897500e2125c31582cb061a0cdc16c882d105224d4753806d0a121b0c36386df0ee618c41ab82d50476003a038c05f0c86017402c897505b217a424b89dd04ce0c343b2405980be0174321849700e20b6480886bb066e11543c6830d0e62099c02c90e11391016616c8337047a40443c9865506b615e43c7874118b2032c2ad85e90b2a142c35d830d20ea020418182431bee156c11e82e900b2342c59481f913c60534241847b0c9231ea040c2d9066e40443c9865506b617a42ca850d04ce11542bc85410ec61f843f2875b00a901c619c823d00be017424b82bd1fa21e4c02186550ade099c186835505ba431c165891e80bf017424b82ad066607ec0388579047a0af47e8878f0086017c133407186660ab4179805d0bd2190c2c38e090f161b3c34789270c4e0544094898a80bb161c19c805d00cf07f4032c3110bd238243c586cf05ee095c78780e70d1e1e3c6fb8f930c761da417086ad0a6a08c47a987650a3a022416f80bd03121a44349866f0d1a1a747b18147025211ec1be8561034e085202ecc630c8601742f484971a1232cc49a878f0b0e07e430889c1073e189c4ee8d371369018616e88da80bb125c02e82670af20ce415e80a90f1d01762ad85e900c2097402e85010e0e029c3aa405d80ba0184085855b047a15e42f48611092e019403382bd0b2a1e3c3c5879309f61acc3a086cf0caa3164210807101220c440fd87770132027c1e78835108d01c6359855b092e26c40e08f9b0bfa0c3425a8843013e3ec2033c3330c4e26c2032c33907c60af43c787411f1a26f202ec061092e0172030c49718c63cac684893100ce108a02fc55b061a0c2202ec34104c1016e733863c80b30c3413380590636) (ReplayFast.packedGroup 6 0x8ac03780e9050e014a027c02b00ce01261eb847e8083005c04f830500ba0c8c12f816502c612047028303025e07fc02080bb009e01240ce409f890601a2043c09d00a30ce4015401780a2027488280d7002d01461968017813a00ac21d85e91842005c04f808702da04fc02880ee810f0c8c033c02b0b0e021c03380f0813f027401585e9087603f405080ee802f1234034809d002e00aa04ec09f013a00a204fc00504da013404f40999c5e14c404c409f80ba161c00c85bf0672159404f87810c3d027e02e8069091a07e42b282310d6637dc4d282191d1e284c04f80ed0346199c1e7869f09aa41a204ec5e9012301742c38209003101f602e801880e305bc04e816a80db01b403886b900f900ae015815101ba00141f0805780ba00ba015c0db00ba0014055809108ce02f421d80d300ae12340bf8471022a04e406784f70b0203540bb85fd0055033e02e818a81570174002818f00af05742f680bd00d203ec132811d01a6017402b879f01aa0e240b3817702ad00ae055802a80cb019404040b786720552055c25d0fb6378416440a384da00b204cca3112dd024624d805d0276131c8328fa51cd604da032c2ad00c902360a8815907ae057a034c08d00d20342046c069140e12140348a0700d2024404687790e3a39f44f94091809a1882034c0990f16193c04880f900d1026665985f30119024619c80ab00d3024404c8069007f0ccc0fd803e813302dc05183050132342404840b7811a101471740b5829238ec05b80b51c5e1e34398804d0b32017a05ac04d016a0c6c06740b7809a019418d80b68357098c2cf41478bda051a022c045019d03de2f686071dca03da0d4c489090605620bcc8c70a72257a0a7c0b90cc503261209065006902ae02680aa8137026c6ec40c5818a03245e2410382da20646f6405d80ba040a0a3cf7321c1033607c87791b5e053a05fc38f0f2619543c687310f1e1bfc2f4817905c2051c1c8864b0cb2096c1ac80cd017e106a0a3c7930caa1e3c39e86ff09b6137c20c841f091608741ac4097828e432c491804d0ce61db200cc019012d03e607c8096804b009404b402f805e025a0d3c1ab012d06966a380968347268c04b41a18396025a0cfc1c9012d06764a08096833722c404b4199862a025a0cbc1bf012d065626680968327292404b41918882025a0c7cdf9012d06363968096831739d404b418186f2025a0bfceb1012d05ee162809682ef144404b41758b52025a0b9c5a3012d05c62d0809682d3166c04b41678b16025a0b2c56d012d058e218809682b710d404b41378b76025a097c323025d03ee45c81628017153400540f7809a187a06cc0d90481025e07b80fb012e013430f87791b5e04dc51b8097009a384c50e4137812e27947668a2681f7025c2b280f7067214bc48440f7812e013407b85290052378c08740f794ae28cc4e9809681e70d94208405f811608c407d833505b204dc07b80f300be036a06bc3310672035a0abc5fd09d9053e723800481f33c0c00c40599ee6181a022c00502e600660228005003101161b88045009a043a022c5e919661e34398804511f611a42cc8db700ca0c1446140458bd232cc3c6804511f623cc38c84691a8e0cf4483401981f2013400c8059029e238c73188f0829f013407c80190ce6016647981bb0b95006607c8031009a37e42338eb10bd20164398860709ee006207cc031009a00a447c89031cc623bc2188df908ce053c272853f0efe1cc407c829500c903e607c85c511c1053e2188ff7122e121402b40f9a17203e441c81ca827b1c7475b404d863e04f4026814f00ca059c2c3805508d223ea0a7c04d061a38ea09ec351063a0c7c4668351009a0014017817282670cd4032412f829e4292026c313063e04bc47082ff009904be24288d8823f14cc723410f890a188207cc1cb048e06aa017c323005d025e08f810e81273c0c18f82311d5501a64dc85e9012626e403486390f16193c78188d680d3161c4dc40598bd21dfc3c68f010c3d00a6002816713b200a44cd8253007202f468e890c80532434118813d14a604cc4ae825d00b2059c4ec813312ba042c05e8f030bd6025c3bf81970e6200a416784e30c1205945274029817a3c0c3bf873102f2059c4ec81fb0aca0c4c3c086b304323a3404b81970bd6002402c813312ba042c443815b051e04140ab802909d6293c27c8edd09c61e241b98ccd192e04bc07c4029817a3c0c3bf87310f02000402c84f70052181c52784670d9a01a209ec1690bfa01642c5816713b207ec05e8565062604cc4ae810b110e00047ab80970f021de43c286b31baa195410c84cf149e067401484ed15520dcc198813d1ca212cc2168e2280533a340b389d903f602f418984f7048a370c0148a0682d3059c4ec81fb017a1594099895d04ba0c4c2408ed50f021e143598655042e065c0ad82cf06620d520b3c16702660c144ae4167800604cc4ae832304be243411880bd063e159418181f708523d5a099c133121901660028058826702f416e828c821f04cc087404d86260c5a003c0070099058e0038e768057001c0154015800e00520afc0071dc1052e003814a82bb001c8814159800e224a0aac007216d054600385c28293001c51e4147800e42ea09bc0071ee904ce00389188243001c612411f800e191208ec00714c5))) (q (q (ReplayFast.packedGroup 6 0x440c780691b721de46d78e4700020174002800b0022063c03485630052274c4a8401180ba0334005400f80360062005c00700020174002802b0bd2063c034800981d602a42c28c86800b000c08282e50225000e02e80090056000c0028017005e063c00f815900d2057c76d8e38801301740018005009a002400580190aca005c017818f00d2121c2e589868017001400b805d0012013401786210ef236bc6ea80988013017400b802f0095001600084b70bd2024402440038002119c00184b7012e17a47bb4003893600c409c813b07fa12640018005003e121401c4005827204ec1fe84990006119c0d4804b00d2033c27b85e900b618f2001c001027204d408d8c4b1b4a332c63b80cb01e500061368009005a017400580030012000400281a72171001602e826d000a2f247298619000600040b1815b02e205d406c8069165a0c940cb82dd010a00546b68cf71bde180a005c05d0012000c0008193217100260048005090a001a004c007005201f46e387791b5e002479b400580ba0014001800104da002c85c81a7032612645e48e5300620082005c0a3000b002c19c80048017001c13680430c421e1432a800b06420112005c00704da010c49e862080130ce401440038222003c0088003029a040c01b40038222003c008800904da025c1748001061a002c0018133016e15940138069003a05842428d5f1ad2188c6578127076a1de409e8e88804f002c05b8003061a2012005c011001e0444004826d012e0ba40008d51001601746a68d53076a35440348165003a02b40b08c3b194e00cc09280cb08561c1407a844d19e6353c596849b033d007602e8165029a01d2008c00f04da025c1748fb50292011a007c32d02220024136809705d200041a1814d03060614007805d07ba0bcc008849b019e004e0bf8470802323a40088cab190a317c6058825031203840448e4a802301744749015081a10ac38087090d1a1a642da8bf318f211e4626400f84da025c0078011000d003e088826d012e0ba40078d6a8023024c03e40098012127c03b4009801209b404b82e9093a05340be8fb51aa9002624e805d001205ac008816300d209b404b82e9103212641148083191232c46328d67211a0e6c77c400f80d2002e24480488013004c005803f04da025c174849900120584007400b8686002a009c00b068601740b18619033100460c2800b80ba058c0ad826d05d21274009881902d6002c0a783f90c320042009c05d04da0ba40c3849d02c63df40b780b90c32026c6ec8201002305ec0354001800213dc008802b01de16140304011809a13dc00882dd003a0012008c04d000213dc1368031002201546f382dd003a35ac2428a3a8023013400084f700d2158c30f877f0ef21cc438e81230e6a170472a8a3a8003014c027826d0022125402e826d009e00b402980110c32056c0b98169012a009c21b8001018a053409084f702d601c46f88035012e2d846b3801318ca11742e34035829a0d040a989c4804f053424f802702d5004601a8de7002207cc064401180ba00b403481a12172025c0888d611ad600441f48f7d1ab63034779807b090600f2029c04f09ee01540298467005617cc02c405b8f1a1cc43034053809e0154233805280ab01740c7405389ee01f46e3877f0e620bd2027c4f7000e013c00380450bda371c3b7877e809f17cc04840478172350a020c36d18ed00fe02e830d005e02d200ec13111b61dac29290048037001c1b88f02800f005c015804f007e001c03485e9003602a405383d30ace42e41a08043067207dc3208765194606dc16781ab0149006e01582dd0036051c045401b9a1200aa003c02b002e17a400d80a9011e001c616401b805617a4027803f0672005c85c804303ee161c659878f0f1a37dc38c8731003602c40e1822d142608dc11a8047014e030c0458db7132e11ac0a2401b80ba00ac2f48cb30f1a1cc438c878f0e7a3a340b1848d21723f04056854f06de07fc2a380430682053413181870212045408b801d00c6060400d8197008213dc0c8822f00b60b743028e45015d010601585e9126605e403680af052203aa01fc017007e039c02982dd005617a407280e30672161c4cb8cb3081604b43c687930e621954020873480a7005c0a4403f802e014c015803f014d014e60e802a809f005c024c02b06723cdc3c98655012e010c1aa8237046a1e3438c85870bd2017c4548765014e023c06380c3028a11ac2054043861a02d2020c3b7183d005e04e8017011e010c182809d002e0102021c02b007e037a020c02b01fe161c02a846900bd005e02e809d005609b40908017010e027c1ee81630082013c0af808d08760194024804301c6039408085e905b21ce4236846f005638e43c986550f1e37dc2c282310c82284c059810d06b5010e02e802b1c721e4c32a878b0d9e1e3c37f86b30b0a3a940a1814103f60c4422b8119020e1ddc12b8561017e010c0a5818d045e1c941ac825b00fd013e0208087013a014c21d804e80a7010404e8017010e027c090805d08ea0a840b283dd0056042c136858700ce18fc3c7878d0f16014c35986ff0d9e07f4037831108ae1ddc12b8561023e00ac2f4825b0eca01fe1a9812b06fa062410a869303b22032037c05d0e32022c0d285c9072601fa029c02b0c7e1e3438c878f0102) (ReplayFast.packedGroup 3 0x174002813b000604e400a87db091a002c00380cf02c600340128bc903350056000800b000e033c27b802b015e03ac01182cc801701740028139026a119c00182a100e601e400a80170032006c2f4844909ee002a00dc0150006001412e82a100ba00642b2813b09ce042c09c846701f21dfc398801b09ee0034251860701ee29042f581951489006e02e8017027204d403980790017062c03484890016090409b4015800201340028467002a00a44aa85ed021e1dfc3bc87310e3a182c75b803a802b017400284670bd2004403480190036112427b80ce802317a422d400b8002129424f80411895001602e800b009a)) (q (ReplayFast.packedGroup 2 0x4401440018002001401480070152000c02b801700d10016002800700060032002c00503c601a2002c05d019a000e02e8003091a004c02a4003800a04e409d800907fa000c034800b0056005400bc0c101be04a404740158016000c006c069005617a40288ca0801300040018069001600ac2f480088007) (ReplayFast.packedGroup 0 0x2e8005005200040038069001e000a003c0050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25161 : (runProg 6 (evenMask 217) (s25161,get4 s25161 0) p25161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h42 h60 h64 h78 h79 h86 h87 h96 h106 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u112 (R u111 (R u79 Z2431 79) 111) 112)
  have u107 := (R u112 (R u111 (R u79 Z2434 79) 111) 112)
  have u103 := (R u112 (R u111 (R u79 Z2436 79) 111) 112)
  have u127 := (R u112 (R u111 (R u79 Z2437 79) 111) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have good : Claims4 f s25161 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4338 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1069 117),(R Z5681 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,Z6971,Z1963,Z1963⟩,(R u60 Z3061 60)⟩,⟨⟨Z175,(R Z4636 u109 109),Z175,Z175⟩,⟨Z1322,Z5990,Z1322,Z1322⟩,⟨Z2348,Z7339,Z2348,Z2348⟩,Z3422⟩,⟨⟨(R u78 Z467 78),(R (R Z5163 u86 86) u107 107),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1476,Z6358,Z1476,Z1476⟩,⟨(R u60 Z2677 60),Z7633,(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3689⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z5450,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1761,(R Z6565 u64 64),Z1761,Z1761⟩,⟨(R u53 Z2818 53),Z7772,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4388 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1141 23),(R (R (R Z5724 u103 103) u107 107) u127 127),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨Z2030,(R Z7070 u80 80),Z2030,Z2030⟩,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z244,Z4696,Z244,Z244⟩,⟨Z1341,Z6078,Z1341,Z1341⟩,⟨(R u112 Z2492 112),(R Z7429 u80 80),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3493⟩,⟨⟨(R u4 Z554 4),(R Z5316 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1518,Z6430,Z1518,Z1518⟩,⟨(R Z2717 u124 124),Z7654,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3737⟩,⟨⟨Z882,(R Z5498 u127 127),Z882,Z882⟩,⟨(R (R Z1817 u103 103) u107 107),Z6646,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2895,(R Z7836 u64 64),Z2895,Z2895⟩,(R Z4134 u86 86)⟩⟩,⟨⟨⟨Z88,(R Z4480 u107 107),Z88,Z88⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R Z5806 u107 107) u127 127),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R u42 Z2137 42),Z7124,(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u4 Z341 4),(R (R Z5079 u86 86) u107 107),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1387,Z6193,Z1387,Z1387⟩,⟨(R Z2585 u58 58),(R (R Z7473 u64 64) u80 80),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3564⟩,⟨⟨Z618,Z5358,Z618,Z618⟩,⟨(R u79 Z1591 79),Z6477,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u117 Z2741 117),(R Z7687 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3800⟩,⟨⟨Z958,(R Z5538 u103 103),Z958,Z958⟩,⟨(R u68 Z1857 68),Z6736,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2921 57),(R (R Z4185 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4548 u103 103),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u121 Z1271 121),(R Z5859 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u47 47),Z7243,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3357⟩,⟨⟨(R u1 Z398 1),(R (R Z5114 u86 86) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z6298 u80 80),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2644,(R Z7530 u64 64),Z2644,Z2644⟩,Z3617⟩,⟨⟨(R u78 Z695 78),Z5404,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u1 Z1663 1),(R Z6529 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2760 53),(R Z7722 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3837⟩,⟨⟨(R u4 Z990 4),(R Z5576 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1926,(R Z6880 u64 64),Z1926,Z1926⟩,(R u121 Z2977 121),Z4289⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4348,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1087,Z5693,Z1087,Z1087⟩,⟨Z1972,Z6983,Z1972,Z1972⟩,(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩,⟨⟨(R u1 Z186 1),(R (R Z4648 u109 109) u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1328,Z6010,Z1328,Z1328⟩,⟨(R u42 Z2365 42),(R Z7352 u64 64),(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3428⟩,⟨⟨Z493,(R (R Z5168 u86 86) u109 109),Z493,Z493⟩,⟨Z1498,Z6374,Z1498,Z1498⟩,⟨(R u60 Z2681 60),Z7638,(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3696⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5458 u103 103),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1765,Z6578,Z1765,Z1765⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z7790 u64 64),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4405,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1153 23),(R (R Z5730 u103 103) u109 109),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2055 u48 48),(R (R Z7081 u64 64) u80 80),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3197⟩,⟨⟨(R Z254 u14 14),(R Z4707 u127 127),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1358,(R Z6100 u64 64),Z1358,Z1358⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7437 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3505⟩,⟨⟨(R u4 Z561 4),Z5325,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u78 Z1545 78),Z6449,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u53 Z2724 53),(R Z7659 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3756⟩,⟨⟨Z899,(R Z5505 u127 127),Z899,Z899⟩,⟨(R u4 Z1827 4),Z6658,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2901,(R Z7845 u64 64),Z2901,Z2901⟩,(R (R Z4156 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4496,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5813 u107 107) u127 127),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u42 Z2143 42),(R Z7157 u64 64),(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3318⟩,⟨⟨(R u4 Z351 4),(R Z5084 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1391,Z6218,Z1391,Z1391⟩,⟨Z2602,(R Z7484 u80 80),Z2602,Z2602⟩,Z3574⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z5365 u103 103) u109 109),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 Z1612 32),(R Z6490 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2747 117),(R Z7696 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3806⟩,⟨⟨(R Z968 u87 87),(R Z5553 u107 107),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1863 68),Z6818,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2928 57),Z4254⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4598 u107 107),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1279 121),(R Z5868 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z7264 u64 64),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,Z3376⟩,⟨⟨(R u65 Z415 65),(R Z5132 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6309 u80 80),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2649,(R Z7566 u64 64),Z2649,Z2649⟩,Z3633⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z5411 u127 127),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u65 Z1698 65),Z6534,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2780 117),Z7728,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3858⟩,⟨⟨(R u68 Z1006 68),(R Z5583 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1935,Z6906,Z1935,Z1935⟩,(R u60 (R u57 Z3000 57) 60),Z4298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4361,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1095,Z5700,Z1095,Z1095⟩,⟨Z1976,(R Z7015 u64 64),Z1976,Z1976⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z202 65),Z4685,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1333,(R Z6042 u80 80),Z1333,Z1333⟩,⟨(R u78 Z2394 78),(R Z7382 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3469⟩,⟨⟨(R Z518 u15 15),(R Z5181 u86 86),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1502 32),(R Z6398 u64 64),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2693,Z7643,Z2693,Z2693⟩,Z3712⟩,⟨⟨(R u65 Z845 65),(R (R Z5473 u107 107) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1777,Z6602,Z1777,Z1777⟩,⟨Z2878,(R Z7802 u64 64),Z2878,Z2878⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4414,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R (R Z5746 u103 103) u127 127),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R u112 Z2070 112),Z7110,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3206⟩,⟨⟨Z281,(R Z4718 u127 127),Z281,Z281⟩,⟨Z1370,Z6129,Z1370,Z1370⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7443 u64 64) u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3530⟩,⟨⟨(R u68 Z574 68),Z5334,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z6454,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u53 Z2729 53),Z7673,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3778⟩,⟨⟨Z914,Z5526,Z914,Z914⟩,⟨(R u4 Z1834 4),Z6682,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2905,(R Z4170 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4511 u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1242 57),(R Z5830 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2154 42),(R Z7196 u80 80),(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3335⟩,⟨⟨(R u68 Z366 68),(R Z5096 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1395 32),Z6249,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2609,Z7501,Z2609,Z2609⟩,Z3593⟩,⟨⟨(R u78 Z633 78),(R (R Z5372 u103 103) u127 127),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1620 32),Z6497,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u117 Z2752 117),Z7701,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3826⟩,⟨⟨(R u4 Z976 4),(R (R Z5558 u107 107) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z6824,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2934 121),Z4266⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4608 u107 107),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1296,Z5962,Z1296,Z1296⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z7278,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,Z3384⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5139 u86 86) u103 103) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6322 u80 80),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2662,(R Z7577 u64 64),Z2662,Z2662⟩,Z3641⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z5423 u109 109),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u42 Z1720 42),Z6545,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u117 Z2785 117),Z7744,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3862⟩,⟨⟨(R u68 Z1013 68),(R Z5661 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,(R Z6934 u80 80),Z1942,Z1942⟩,(R u57 Z3010 57),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4366 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1100,(R Z5707 u127 127),Z1100,Z1100⟩,⟨(R Z1998 u47 47),(R Z7033 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z212 65),(R Z4689 u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1337,Z6058,Z1337,Z1337⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z7404 u80 80),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3475⟩,⟨⟨(R Z543 u107 107),(R Z5188 u86 86),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1509,Z6410,Z1509,Z1509⟩,⟨(R Z2713 u124 124),Z7647,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3719⟩,⟨⟨Z871,(R Z5486 u109 109),Z871,Z871⟩,⟨Z1789,Z6622,Z1789,Z1789⟩,⟨(R Z2885 u64 64),(R Z7822 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z3970 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4419 u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R (R Z5794 u107 107) u109 109),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7117 u64 64),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z334,(R Z4731 u127 127),Z334,Z334⟩,⟨Z1376,Z6162,Z1376,Z1376⟩,⟨Z2560,(R Z7455 u80 80),Z2560,Z2560⟩,Z3538⟩,⟨⟨(R u68 Z587 68),(R Z5339 u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z6458,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u53 Z2736 53),Z7680,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3784⟩,⟨⟨(R u23 Z922 23),(R Z5531 u127 127),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u68 Z1848 68),(R Z6710 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2909,(R Z4176 u86 86)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4532 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1254 57),(R (R Z5837 u109 109) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u42 Z2161 42) u58 58),Z7234,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,Z3351⟩,⟨⟨(R u68 Z379 68),(R (R Z5107 u86 86) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z6262,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2623,(R Z7511 u64 64),Z2623,Z2623⟩,Z3613⟩,⟨⟨(R u78 Z685 78),(R Z5393 u109 109),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6514,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2756 53),Z7708,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3830⟩,⟨⟨(R u4 Z984 4),(R (R Z5565 u109 109) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),(R Z6847 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2939 121),(R Z4281 u109 109)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4618 u107 107) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1305,Z5982,Z1305,Z1305⟩,⟨(R Z2318 u47 47),(R Z7296 u80 80),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3415⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5147 u86 86) u103 103) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1470,(R Z6342 u80 80),Z1470,Z1470⟩,⟨(R u60 Z2668 60),(R Z7596 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3651⟩,⟨⟨(R u79 Z745 79),(R Z5430 u127 127),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1739,Z6553,Z1739,Z1739⟩,⟨(R u53 Z2808 53),(R Z7762 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3873⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),(R Z5675 u107 107),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1954,(R (R Z6945 u64 64) u80 80),Z1954,Z1954⟩,(R u57 Z3014 57),(R Z4312 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4345,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5683 u109 109),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z1965,Z6972,Z1965,Z1965⟩,(R u60 Z3062 60)⟩,⟨⟨(R u1 Z176 1),(R Z4644 u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1325,Z5998,Z1325,Z1325⟩,⟨(R u42 Z2353 42),(R Z7342 u64 64),(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3424⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5164 u86 86) u107 107) u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1495,Z6361,Z1495,Z1495⟩,⟨Z2678,Z7635,Z2678,Z2678⟩,Z3690⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z5452,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R Z1762 u106 106),(R Z6566 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7775 u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4392 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1146 23),(R (R Z5726 u103 103) u109 109),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2033,(R Z7075 u80 80),Z2033,Z2033⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z249 u14 14),Z4704,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1347,Z6082,Z1347,Z1347⟩,⟨(R u112 Z2494 112),(R Z7430 u80 80),(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3495⟩,⟨⟨(R u4 Z555 4),(R Z5319 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1532 78),Z6434,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2718 u124 124),Z7655,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3738⟩,⟨⟨Z885,Z5501,Z885,Z885⟩,⟨Z1818,(R Z6649 u64 64),Z1818,Z1818⟩,⟨Z2897,Z7838,Z2897,Z2897⟩,(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4482 u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),(R Z5809 u107 107),(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨(R u42 Z2138 42),(R Z7127 u64 64),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u112 Z3304 112)⟩,⟨⟨(R u4 Z345 4),(R (R Z5080 u86 86) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1388,Z6202,Z1388,Z1388⟩,⟨Z2598,(R (R Z7478 u64 64) u80 80),Z2598,Z2598⟩,Z3566⟩,⟨⟨Z619,Z5359,Z619,Z619⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z6478,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u117 Z2742 117),Z7688,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3801⟩,⟨⟨(R Z964 u87 87),(R Z5540 u103 103),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1859 68),(R Z6787 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2922 57),(R (R Z4186 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4552 u103 103) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1274 121),(R Z5862 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2212 u47 47),Z7244,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3359⟩,⟨⟨(R u1 Z401 1),(R (R Z5127 u86 86) u103 103),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1422,(R Z6302 u80 80),Z1422,Z1422⟩,⟨Z2645,(R Z7538 u64 64),Z2645,Z2645⟩,Z3619⟩,⟨⟨(R u78 Z696 78),(R Z5407 u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1689 65),(R Z6530 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2761 53),Z7723,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3839⟩,⟨⟨(R u68 Z999 68),Z5579,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1928,(R Z6886 u80 80),Z1928,Z1928⟩,(R u121 Z2979 121),Z4290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4350,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,Z5694,Z1088,Z1088⟩,⟨Z1973,Z6986,Z1973,Z1973⟩,(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩,⟨⟨(R u1 Z187 1),Z4676,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1329,Z6014,Z1329,Z1329⟩,⟨(R u112 Z2388 112),Z7358,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3430⟩,⟨⟨(R Z514 u15 15),(R (R Z5170 u86 86) u109 109),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1499,Z6378,Z1499,Z1499⟩,⟨(R u60 Z2683 60),Z7639,(R u60 Z2683 60),(R u60 Z2683 60)⟩,Z3707⟩,⟨⟨(R u1 Z814 1),(R Z5460 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1768,Z6585,Z1768,Z1768⟩,⟨(R u117 Z2833 117),(R Z7793 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4406,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1154 23),(R (R (R Z5731 u103 103) u109 109) u127 127),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2056 u48 48),Z7087,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3199⟩,⟨⟨(R u78 Z263 78),(R Z4708 u127 127),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1363,(R Z6110 u80 80),Z1363,Z1363⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7438 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3506⟩,⟨⟨(R u4 Z563 4),(R Z5326 u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6450,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u53 Z2725 53),Z7663,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3763⟩,⟨⟨Z905,(R Z5508 u127 127),Z905,Z905⟩,⟨(R u4 Z1828 4),Z6666,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2902,(R Z7851 u64 64),Z2902,Z2902⟩,(R (R Z4158 u86 86) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4508,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5816 u107 107) u127 127),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u42 Z2147 42),(R Z7169 u64 64),(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z3319⟩,⟨⟨(R u4 Z352 4),(R Z5086 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1392,Z6226,Z1392,Z1392⟩,⟨Z2606,(R (R Z7485 u64 64) u80 80),Z2606,Z2606⟩,Z3575⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z5367 u103 103),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1614 32),(R Z6491 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2748 117),Z7698,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3808⟩,⟨⟨(R Z969 u87 87),(R Z5554 u107 107),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1864 68),Z6819,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R u57 Z2929 57) u58 58),Z4256⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4599 u107 107),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1280 121),(R Z5871 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u60 Z2250 60),(R Z7271 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3378⟩,⟨⟨(R u65 Z418 65),(R Z5134 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z6310 u80 80),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2659,Z7567,Z2659,Z2659⟩,Z3635⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5414 u127 127),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u65 Z1700 65),Z6537,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2781 117),(R Z7729 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3859⟩,⟨⟨(R u68 Z1008 68),(R Z5586 u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1936,Z6912,Z1936,Z1936⟩,(R u60 (R u57 Z3001 57) 60),Z4299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4362,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1096,(R Z5701 u127 127),Z1096,Z1096⟩,⟨Z1981,(R Z7021 u64 64),Z1981,Z1981⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z206 65),Z4686,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1334,Z6046,Z1334,Z1334⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z7387 u64 64),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,Z3470⟩,⟨⟨Z522,(R (R Z5182 u86 86) u127 127),Z522,Z522⟩,⟨(R u32 Z1504 32),Z6402,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2699,Z7644,Z2699,Z2699⟩,Z3713⟩,⟨⟨(R u65 Z849 65),(R Z5475 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,Z6606,Z1782,Z1782⟩,⟨(R Z2880 u64 64),(R Z7807 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4415,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u23 Z1186 23),(R (R Z5749 u103 103) u127 127),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u112 Z2073 112),Z7112,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3207⟩,⟨⟨(R u23 Z291 23),(R Z4720 u127 127),(R u23 Z291 23),(R u23 Z291 23)⟩,⟨Z1372,Z6138,Z1372,Z1372⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7449 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3531⟩,⟨⟨(R u68 Z580 68),Z5335,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1557 32),Z6455,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2731 53),Z7674,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3780⟩,⟨⟨(R Z915 u86 86),Z5527,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1836 4),(R Z6686 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2906,(R Z4172 u86 86)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4512 u127 127),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u57 Z1248 57),(R (R Z5831 u109 109) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z7197 u80 80),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,Z3337⟩,⟨⟨(R u68 Z367 68),(R Z5100 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1396,Z6250,Z1396,Z1396⟩,⟨Z2610,Z7502,Z2610,Z2610⟩,Z3594⟩,⟨⟨(R u79 Z639 79),(R Z5388 u107 107),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1623 32),Z6498,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2753,Z7703,Z2753,Z2753⟩,Z3827⟩,⟨⟨(R u4 Z978 4),(R Z5561 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),(R Z6828 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2936 121),(R Z4272 u103 103)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4613 u107 107),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1299,Z5966,Z1299,Z1299⟩,⟨Z2302,(R Z7282 u64 64),Z2302,Z2302⟩,Z3385⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5140 u86 86) u103 103) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R Z6326 u80 80),Z1447,Z1447⟩,⟨Z2663,Z7579,Z2663,Z2663⟩,Z3642⟩,⟨⟨(R u79 Z742 79),Z5425,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u42 Z1726 42),Z6546,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u117 Z2787 117),(R Z7747 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3864⟩,⟨⟨(R u68 Z1015 68),(R (R Z5662 u103 103) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1944,(R Z6935 u80 80),Z1944,Z1944⟩,(R u57 Z3011 57),(R Z4309 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4367 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,(R (R (R Z5717 u103 103) u107 107) u109 109),Z1102,Z1102⟩,⟨(R Z2001 u47 47),(R Z7036 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3158⟩,⟨⟨(R u65 Z214 65),(R Z4690 u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1338,Z6061,Z1338,Z1338⟩,⟨(R u112 (R u111 Z2486 111) 112),(R Z7418 u80 80),(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,Z3488⟩,⟨⟨Z546,(R (R Z5189 u86 86) u127 127),Z546,Z546⟩,⟨(R u32 Z1511 32),Z6414,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2714 u124 124),Z7648,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3721⟩,⟨⟨Z875,(R (R Z5487 u109 109) u127 127),Z875,Z875⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z6626 u64 64),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2891,Z7828,Z2891,Z2891⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4420 u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z1196 32),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7119,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z335 4),(R Z4732 u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1377,(R Z6166 u64 64),Z1377,Z1377⟩,⟨Z2576,(R Z7456 u80 80),Z2576,Z2576⟩,Z3540⟩,⟨⟨(R u68 Z592 68),(R Z5354 u107 107),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1566,Z6462,Z1566,Z1566⟩,⟨(R u117 Z2737 117),(R Z7681 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3787⟩,⟨⟨(R u23 Z935 23),(R (R Z5534 u103 103) u109 109),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u68 Z1851 68),(R Z6716 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2910,(R Z4181 u86 86)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4536 u103 103),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1256,Z5855,Z1256,Z1256⟩,⟨(R (R u42 Z2162 42) u58 58),(R Z7237 u64 64),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,Z3352⟩,⟨⟨Z387,(R Z5109 u86 86),Z387,Z387⟩,⟨(R u60 Z1403 60),Z6278,(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2634,Z7512,Z2634,Z2634⟩,Z3614⟩,⟨⟨(R u78 Z686 78),(R Z5395 u109 109),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6517,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2757 53),(R Z7711 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3832⟩,⟨⟨(R u4 Z986 4),Z5572,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),(R Z6855 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2942 121),(R Z4282 u109 109)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4620 u107 107) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1310 u58 58),Z5985,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R Z2319 u47 47),Z7332,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3417⟩,⟨⟨Z436,(R (R (R Z5157 u86 86) u107 107) u109 109),Z436,Z436⟩,⟨Z1471,(R (R Z6346 u64 64) u80 80),Z1471,Z1471⟩,⟨(R u60 Z2671 60),(R Z7604 u64 64),(R u60 Z2671 60),(R u60 Z2671 60)⟩,Z3675⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z5445 u107 107),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1744,Z6554,Z1744,Z1744⟩,⟨(R u53 Z2809 53),Z7764,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3874⟩,⟨⟨(R u53 Z1032 53),(R Z5676 u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1957,(R Z6958 u64 64),Z1957,Z1957⟩,(R u57 Z3015 57),Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4346,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1081,(R Z5685 u109 109),Z1081,Z1081⟩,⟨Z1968,Z6976,Z1968,Z1968⟩,(R u60 Z3072 60)⟩,⟨⟨(R u1 Z180 1),(R (R Z4645 u109 109) u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1326,Z6002,Z1326,Z1326⟩,⟨(R u42 Z2354 42),Z7347,(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3425⟩,⟨⟨(R u78 Z478 78),(R (R Z5166 u86 86) u109 109),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1496,Z6362,Z1496,Z1496⟩,⟨Z2679,Z7636,Z2679,Z2679⟩,Z3691⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z5453 u127 127),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R Z1763 u106 106),(R Z6567 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2820 53),(R Z7781 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4398,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1150 23),(R (R Z5727 u103 103) u109 109),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z2052 u48 48),(R Z7076 u80 80),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R Z3183 u58 58)⟩,⟨⟨(R Z250 u14 14),(R Z4705 u127 127),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1349,Z6094,Z1349,Z1349⟩,⟨(R u112 Z2497 112),(R (R Z7433 u64 64) u80 80),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3498⟩,⟨⟨(R u4 Z557 4),Z5321,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1533,Z6442,Z1533,Z1533⟩,⟨(R u53 Z2721 53),Z7656,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3739⟩,⟨⟨Z887,(R Z5502 u127 127),Z887,Z887⟩,⟨(R u4 Z1822 4),(R Z6650 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2899,(R Z7839 u64 64),Z2899,Z2899⟩,(R (R Z4148 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4484 u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1231 u86 86) u87 87),(R (R Z5810 u107 107) u127 127),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R u42 Z2140 42),(R Z7136 u64 64),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R (R (R Z3312 u96 96) u124 124) u127 127)⟩,⟨⟨(R u4 Z346 4),(R Z5082 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1389,Z6210,Z1389,Z1389⟩,⟨Z2600,(R Z7481 u80 80),Z2600,Z2600⟩,Z3568⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5361,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1609 32),Z6486,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u117 Z2744 117),Z7693,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3803⟩,⟨⟨(R Z966 u87 87),(R (R Z5541 u103 103) u127 127),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1860 68),(R (R Z6792 u64 64) u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2926 57),(R (R Z4187 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4591 u107 107) u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1276 121),Z5864,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2213,(R Z7247 u64 64),Z2213,Z2213⟩,Z3373⟩,⟨⟨(R u1 Z402 1),(R (R Z5129 u86 86) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1423,(R Z6305 u80 80),Z1423,Z1423⟩,⟨Z2647,(R Z7551 u64 64),Z2647,Z2647⟩,Z3620⟩,⟨⟨(R u78 Z697 78),Z5408,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u65 Z1692 65),(R Z6531 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2762 53),Z7725,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3841⟩,⟨⟨(R u68 Z1002 68),(R Z5580 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,(R Z6900 u64 64),Z1931,Z1931⟩,(R u121 Z2981 121),Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4354,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1090,(R Z5697 u127 127),Z1090,Z1090⟩,⟨Z1974,(R Z6991 u64 64),Z1974,Z1974⟩,(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩,⟨⟨(R u1 Z188 1),Z4678,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1330,Z6022,Z1330,Z1330⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z7361 u64 64),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3441⟩,⟨⟨(R Z515 u15 15),(R (R (R Z5171 u86 86) u109 109) u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1500,Z6386,Z1500,Z1500⟩,⟨(R u60 Z2684 60),Z7641,(R u60 Z2684 60),(R u60 Z2684 60)⟩,Z3708⟩,⟨⟨(R u1 Z817 1),(R Z5462 u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1770,Z6594,Z1770,Z1770⟩,⟨Z2859,Z7797,Z2859,Z2859⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4407,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u23 Z1155 23),(R Z5741 u103 103),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u112 Z2067 112),Z7107,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3200⟩,⟨⟨(R u78 Z269 78),Z4714,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1364,Z6114,Z1364,Z1364⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7439 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3527⟩,⟨⟨(R u4 Z564 4),Z5328,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1553,Z6451,Z1553,Z1553⟩,⟨(R u53 Z2726 53),(R Z7666 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3775⟩,⟨⟨(R Z911 u86 86),(R Z5523 u107 107),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1831 4),(R Z6670 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2903,(R (R Z4160 u86 86) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4509 u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1235,(R Z5826 u109 109),Z1235,Z1235⟩,⟨(R u42 Z2149 42),(R Z7191 u80 80),(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3323⟩,⟨⟨(R u4 Z353 4),(R (R Z5087 u86 86) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1393,(R Z6234 u80 80),Z1393,Z1393⟩,⟨Z2607,(R (R Z7488 u64 64) u80 80),Z2607,Z2607⟩,Z3589⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5369 u103 103),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 Z1617 32),Z6493,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u117 Z2750 117),Z7699,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3809⟩,⟨⟨Z970,(R Z5555 u107 107),Z970,Z970⟩,⟨Z1865,Z6820,Z1865,Z1865⟩,(R u121 Z2930 121),Z4258⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4600 u107 107),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1288,Z5914,Z1288,Z1288⟩,⟨(R u60 (R u42 Z2256 42) 60),Z7273,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,Z3380⟩,⟨⟨(R u65 Z421 65),(R Z5136 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1444 u124 124),(R Z6314 u80 80),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2660,Z7568,Z2660,Z2660⟩,Z3637⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5417 u127 127),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1706,Z6538,Z1706,Z1706⟩,⟨(R u117 Z2782 117),(R Z7732 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3860⟩,⟨⟨(R u68 Z1010 68),(R (R Z5654 u103 103) u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,(R Z6916 u64 64),Z1937,Z1937⟩,(R u60 (R u57 Z3002 57) 60),Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4363,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1097,Z5703,Z1097,Z1097⟩,⟨Z1984,(R Z7026 u64 64),Z1984,Z1984⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z207 65),Z4687,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1335,Z6050,Z1335,Z1335⟩,⟨(R u112 (R u111 Z2482 111) 112),(R Z7391 u64 64),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,Z3471⟩,⟨⟨(R u79 Z525 79),(R Z5185 u86 86),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1505,Z6406,Z1505,Z1505⟩,⟨Z2704,Z7645,Z2704,Z2704⟩,Z3716⟩,⟨⟨(R u65 Z851 65),(R Z5479 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6610,Z1787,Z1787⟩,⟨(R Z2881 u64 64),Z7813,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3958⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4417 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R (R Z5752 u103 103) u127 127),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨(R u112 Z2076 112),Z7113,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3208⟩,⟨⟨(R Z303 u15 15),(R Z4729 u127 127),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1373,Z6150,Z1373,Z1373⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7452 u64 64) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3534⟩,⟨⟨(R u68 Z581 68),Z5336,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z6456,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u53 Z2732 53),(R Z7677 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3782⟩,⟨⟨(R Z916 u86 86),Z5528,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1837 4),Z6694,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2907,(R Z4174 u86 86)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4520 u103 103) u107 107),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u57 Z1251 57),(R Z5833 u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R u42 Z2159 42) u58 58),Z7228,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,Z3339⟩,⟨⟨(R u68 Z372 68),(R (R Z5101 u86 86) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u60 Z1398 60),Z6253,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2611,Z7504,Z2611,Z2611⟩,Z3595⟩,⟨⟨(R u78 Z683 78),(R (R Z5389 u107 107) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6502,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2754 53),(R Z7704 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3828⟩,⟨⟨(R u4 Z980 4),(R Z5562 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1883 53),Z6831,(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u121 Z2937 121),(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4615 u107 107),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1300,(R Z5970 u80 80),Z1300,Z1300⟩,⟨Z2304,Z7288,Z2304,Z2304⟩,Z3412⟩,⟨⟨(R u65 Z428 65),(R (R Z5144 u86 86) u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1450,(R Z6330 u80 80),Z1450,Z1450⟩,⟨Z2665,Z7586,Z2665,Z2665⟩,Z3645⟩,⟨⟨(R u79 Z743 79),Z5427,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u42 Z1729 42),Z6549,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2806,(R Z7753 u64 64),Z2806,Z2806⟩,Z3866⟩,⟨⟨(R u68 Z1016 68),(R (R Z5672 u107 107) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1945,(R Z6937 u80 80),Z1945,Z1945⟩,(R u57 Z3012 57),(R Z4310 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4368 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1135 23),(R (R Z5721 u103 103) u107 107),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R Z2002 u47 47),Z7041,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z225,(R Z4691 u127 127),Z225,Z225⟩,⟨Z1339,Z6070,Z1339,Z1339⟩,⟨(R u112 (R u111 Z2488 111) 112),(R Z7424 u80 80),(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,Z3489⟩,⟨⟨(R u4 Z548 4),(R (R Z5192 u86 86) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1513 32),Z6418,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2715,Z7650,Z2715,Z2715⟩,Z3733⟩,⟨⟨Z877,Z5495,Z877,Z877⟩,⟨(R Z1814 u103 103),Z6634,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2893,(R Z7829 u64 64),Z2893,Z2893⟩,(R Z4128 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4472 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1197 32),(R Z5802 u107 107),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2095 57),Z7120,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u4 Z339 4),(R Z5074 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1381,(R Z6174 u80 80),Z1381,Z1381⟩,⟨(R Z2581 u58 58),(R (R Z7460 u64 64) u80 80),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3555⟩,⟨⟨(R Z595 u80 80),(R Z5355 u109 109),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u23 Z1568 23),Z6470,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u117 Z2738 117),Z7683,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3789⟩,⟨⟨Z941,(R Z5536 u103 103),Z941,Z941⟩,⟨(R u68 Z1853 68),Z6725,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2911,(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4538 u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1265 121),(R Z5856 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2193,Z7241,Z2193,Z2193⟩,Z3353⟩,⟨⟨(R u1 Z389 1),(R Z5111 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z6286,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2635,Z7514,Z2635,Z2635⟩,Z3615⟩,⟨⟨(R u78 Z687 78),(R (R Z5396 u109 109) u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6518,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u53 Z2758 53),(R Z7717 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3833⟩,⟨⟨(R u4 Z987 4),Z5573,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,(R Z6862 u64 64),Z1924,Z1924⟩,(R u121 Z2943 121),(R Z4283 u109 109)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4626 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1311 u58 58),Z5986,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2320,Z7333,Z2320,Z2320⟩,Z3418⟩,⟨⟨Z440,(R (R Z5159 u86 86) u107 107),Z440,Z440⟩,⟨Z1472,Z6350,Z1472,Z1472⟩,⟨(R u60 Z2674 60),(R Z7617 u64 64),(R u60 Z2674 60),(R u60 Z2674 60)⟩,Z3677⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z5446 u109 109),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1750,Z6561,Z1750,Z1750⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7765 u64 64),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,Z3875⟩,⟨⟨(R u53 (R u23 Z1038 23) 53),(R Z5678 u107 107),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1961,Z6965,Z1961,Z1961⟩,(R u121 Z3040 121),(R Z4328 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4347,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1082,(R (R Z5686 u109 109) u127 127),Z1082,Z1082⟩,⟨Z1971,(R Z6981 u64 64),Z1971,Z1971⟩,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨(R u1 Z182 1),(R (R Z4647 u109 109) u127 127),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1327,Z6006,Z1327,Z1327⟩,⟨Z2356,Z7349,Z2356,Z2356⟩,Z3427⟩,⟨⟨(R Z490 u106 106),(R (R Z5167 u86 86) u109 109),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1497,Z6370,Z1497,Z1497⟩,⟨(R u60 Z2680 60),Z7637,(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3692⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R (R Z5456 u103 103) u109 109),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R Z1764 u106 106),Z6570,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7786 u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4400,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1151 23),(R (R Z5728 u103 103) u109 109),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2053,(R Z7078 u80 80),Z2053,Z2053⟩,Z3196⟩,⟨⟨Z251,(R Z4706 u127 127),Z251,Z251⟩,⟨Z1355,(R Z6098 u64 64),Z1355,Z1355⟩,⟨(R u112 (R Z2506 u80 80) 112),(R Z7435 u80 80),(R u112 (R Z2506 u80 80) 112),(R u112 (R Z2506 u80 80) 112)⟩,Z3500⟩,⟨⟨(R u4 Z560 4),Z5323,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u78 Z1536 78),(R Z6446 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u53 Z2722 53),Z7658,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3741⟩,⟨⟨Z888,Z5504,Z888,Z888⟩,⟨(R u4 Z1825 4),Z6654,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2900,(R Z7842 u64 64),Z2900,Z2900⟩,(R (R Z4154 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4491,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),(R Z5812 u107 107),(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R u42 Z2141 42),(R Z7144 u64 64),(R u42 Z2141 42),(R u42 Z2141 42)⟩,Z3317⟩,⟨⟨(R u4 Z347 4),(R Z5083 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1390,Z6214,Z1390,Z1390⟩,⟨Z2601,(R (R Z7482 u64 64) u80 80),Z2601,Z2601⟩,Z3570⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5362 u127 127),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1611 32),(R Z6489 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2745 117),Z7695,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3805⟩,⟨⟨Z967,(R (R Z5551 u107 107) u109 109),Z967,Z967⟩,⟨(R u68 Z1862 68),(R Z6805 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2927 57),(R (R Z4188 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4592 u107 107) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1277 121),(R Z5865 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R Z7256 u64 64),Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u1 Z404 1),(R (R Z5130 u86 86) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1441 u96 96),(R Z6306 u80 80),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2648,(R Z7556 u64 64),Z2648,Z2648⟩,Z3632⟩,⟨⟨(R u78 Z698 78),Z5410,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1694 65),Z6533,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2763 53),(R Z7726 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3854⟩,⟨⟨(R u68 Z1004 68),Z5582,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1933,(R Z6902 u80 80),Z1933,Z1933⟩,Z2999,Z4297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4356,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1093,Z5698,Z1093,Z1093⟩,⟨Z1975,(R Z7000 u64 64),Z1975,Z1975⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u1 Z193 1),Z4680,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1331,(R Z6026 u64 64),Z1331,Z1331⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z7369 u64 64),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3446⟩,⟨⟨Z517,(R Z5179 u86 86),Z517,Z517⟩,⟨(R u32 Z1501 32),Z6394,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2689,(R Z7642 u64 64),Z2689,Z2689⟩,Z3710⟩,⟨⟨(R u65 Z840 65),(R (R Z5463 u103 103) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,(R Z6598 u64 64),Z1771,Z1771⟩,⟨Z2865,Z7801,Z2865,Z2865⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4413,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R (R Z5742 u103 103) u127 127),Z1182,Z1182⟩,⟨Z2068,Z7108,Z2068,Z2068⟩,Z3205⟩,⟨⟨(R Z277 u86 86),Z4716,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1366,Z6122,Z1366,Z1366⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7440 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3528⟩,⟨⟨(R u4 Z566 4),(R Z5332 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1554 32),Z6453,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u53 Z2728 53),(R Z7672 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3776⟩,⟨⟨(R Z913 u86 86),(R Z5524 u109 109),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1833 4),Z6674,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2904,(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4510 u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1239 57),(R (R Z5827 u109 109) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2151 42),(R Z7195 u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3331⟩,⟨⟨(R u68 Z361 68),(R (R Z5094 u86 86) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1394,Z6238,Z1394,Z1394⟩,⟨Z2608,(R Z7500 u64 64),Z2608,Z2608⟩,Z3591⟩,⟨⟨(R u78 Z631 78),(R Z5371 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1618 32),Z6494,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u117 Z2751 117),Z7700,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3823⟩,⟨⟨(R u4 Z973 4),(R Z5557 u107 107),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z6821,Z1871,Z1871⟩,(R u121 Z2932 121),Z4260⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4604 u107 107),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1290,Z5954,Z1290,Z1290⟩,⟨(R u60 (R u42 Z2258 42) 60),(R Z7277 u64 64),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,Z3382⟩,⟨⟨(R u65 Z422 65),(R (R Z5137 u86 86) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6318 u80 80),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2661,Z7576,Z2661,Z2661⟩,Z3639⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z5420 u103 103),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1712,Z6541,Z1712,Z1712⟩,⟨(R u117 Z2784 117),(R Z7740 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3861⟩,⟨⟨(R u68 Z1012 68),(R (R Z5655 u103 103) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,(R Z6931 u64 64),Z1939,Z1939⟩,(R u60 (R u57 Z3003 57) 60),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4364,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,(R Z5704 u127 127),Z1098,Z1098⟩,⟨Z1990,(R Z7030 u64 64),Z1990,Z1990⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z208 65),Z4688,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1336,Z6054,Z1336,Z1336⟩,⟨(R u112 (R u111 Z2483 111) 112),(R Z7397 u64 64),(R u112 (R u111 Z2483 111) 112),(R u112 (R u111 Z2483 111) 112)⟩,Z3472⟩,⟨⟨(R u79 Z531 79),(R (R Z5186 u86 86) u127 127),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1507,Z6409,Z1507,Z1507⟩,⟨Z2705,Z7646,Z2705,Z2705⟩,Z3718⟩,⟨⟨Z864,(R (R Z5480 u107 107) u127 127),Z864,Z864⟩,⟨Z1788,Z6614,Z1788,Z1788⟩,⟨(R Z2883 u64 64),(R Z7814 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3966⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4418 u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R (R Z5792 u107 107) u109 109),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨(R Z2079 u103 103),Z7116,(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z3209⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z4730 u127 127),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1375,Z6154,Z1375,Z1375⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7454 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3536⟩,⟨⟨(R u68 Z586 68),Z5338,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1560 32),Z6457,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u53 Z2735 53),Z7678,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3783⟩,⟨⟨Z917,Z5530,Z917,Z917⟩,⟨(R u4 Z1838 4),(R Z6698 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2908,(R Z4175 u86 86)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4524 u103 103) u109 109),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u57 Z1253 57),(R (R Z5834 u109 109) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u42 Z2160 42) u58 58),Z7233,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3341⟩,⟨⟨(R u68 Z373 68),(R Z5103 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1399 32),Z6254,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2613,Z7510,Z2613,Z2613⟩,Z3596⟩,⟨⟨(R u78 Z684 78),(R Z5391 u109 109),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6510,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2755 53),Z7707,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3829⟩,⟨⟨(R u4 Z982 4),(R Z5564 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1885 53),(R Z6838 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2938 121),(R Z4280 u107 107)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4616 u107 107),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1302,Z5978,Z1302,Z1302⟩,⟨(R Z2316 u47 47),(R Z7289 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3413⟩,⟨⟨(R u65 Z430 65),(R (R Z5146 u86 86) u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1469,(R Z6334 u80 80),Z1469,Z1469⟩,⟨Z2666,(R Z7587 u64 64),Z2666,Z2666⟩,Z3649⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z5429,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1735,Z6550,Z1735,Z1735⟩,⟨(R u53 Z2807 53),(R Z7758 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3868⟩,⟨⟨Z1023,(R Z5674 u107 107),Z1023,Z1023⟩,⟨Z1949,(R Z6940 u80 80),Z1949,Z1949⟩,(R u57 Z3013 57),(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4380 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1137 23),(R (R Z5723 u103 103) u107 107),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R Z2003 u47 47),Z7056,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z228,(R Z4692 u127 127),Z228,Z228⟩,⟨Z1340,Z6074,Z1340,Z1340⟩,⟨(R u112 Z2491 112),(R Z7428 u80 80),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3491⟩,⟨⟨(R u4 Z551 4),Z5313,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1515 32),Z6422,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2716 u124 124),(R Z7651 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3735⟩,⟨⟨Z879,Z5497,Z879,Z879⟩,⟨(R Z1815 u107 107),Z6638,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2894,(R Z7832 u64 64),Z2894,Z2894⟩,(R Z4130 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4479 u107 107),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1198,(R Z5805 u107 107),Z1198,Z1198⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),Z7123,(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u4 Z340 4),(R Z5076 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1384,Z6186,Z1384,Z1384⟩,⟨(R Z2582 u58 58),(R Z7469 u80 80),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3563⟩,⟨⟨Z599,Z5357,Z599,Z599⟩,⟨(R u23 Z1571 23),Z6474,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u117 Z2740 117),(R Z7684 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3799⟩,⟨⟨Z952,(R Z5537 u103 103),Z952,Z952⟩,⟨(R u68 Z1854 68),(R Z6730 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2920 57),(R Z4183 u86 86)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4540 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1268 121),Z5858,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z7242,Z2198,Z2198⟩,Z3355⟩,⟨⟨(R u1 Z392 1),(R Z5113 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z6294 u80 80),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2639,Z7520,Z2639,Z2639⟩,Z3616⟩,⟨⟨(R u78 Z688 78),Z5403,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1659,Z6526,Z1659,Z1659⟩,⟨(R u53 Z2759 53),Z7719,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3835⟩,⟨⟨(R u4 Z989 4),Z5575,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1925,(R Z6873 u64 64),Z1925,Z1925⟩,(R u121 Z2945 121),(R Z4284 u109 109)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4634 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1316,Z5989,Z1316,Z1316⟩,⟨(R Z2321 u47 47),Z7338,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3420⟩,⟨⟨(R Z461 u14 14),(R (R Z5161 u86 86) u107 107),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1473,Z6354,Z1473,Z1473⟩,⟨(R u60 Z2675 60),(R Z7622 u64 64),(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3684⟩,⟨⟨(R u79 Z748 79),Z5448,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1760 u106 106),Z6562,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2817 53),(R Z7768 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3876⟩,⟨⟨(R u117 Z1067 117),(R (R Z5679 u107 107) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1962,(R Z6970 u64 64),Z1962,Z1962⟩,(R u60 Z3060 60),(R Z4336 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25161 ok25161)
