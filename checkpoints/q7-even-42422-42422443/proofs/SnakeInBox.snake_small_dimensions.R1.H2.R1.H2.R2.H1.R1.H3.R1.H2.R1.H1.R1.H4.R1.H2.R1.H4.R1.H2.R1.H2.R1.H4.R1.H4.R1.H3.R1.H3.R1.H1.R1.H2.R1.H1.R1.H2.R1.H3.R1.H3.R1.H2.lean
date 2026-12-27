import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s25700 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441021) (lf 90117) (lf 90117)) (node (lf 1035923583082487942) (lf 6862999539014284247086) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286983) (lf 17047404664) (lf 5973286983) (lf 5973286983)) (node (lf 16980517101) (lf 7010510426915794632724) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476770955) (lf 139650057412660) (lf 11476770955) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 837768494790950964) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071970524325265550) (lf 1022401787874983958) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121131061) (lf 8560145018799807512602) (lf 8121131061) (lf 8121131061))) (node (node (lf 29139004465171) (lf 14362386552) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 15033204790) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 1044959920468590648) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326217) (lf 104466221613116) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477275) (lf 13824868380) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638576148527) (lf 1135024767532761164) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273252903) (lf 6936642382528994508814) (lf 57731273252903) (lf 57731273252903)) (lf 3211591))) (node (node (node (lf 1335435) (lf 126452763508764) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 963872586516086830) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 139654083772516) (lf 15638077641) (lf 15638077641)) (node (lf 16040911023) (lf 118757188632596) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758505101) (lf 17046757430) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651726) (lf 1144030865664933940) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556881) (lf 1022435873004388378) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783959) (lf 101165807632416) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237015) (lf 17046741092) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 927853685907226682) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441764553) (lf 1022435876628267088) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227927) (lf 7969930296323065118788) (lf 3227927) (lf 3227927))) (node (node (lf 2214780943) (lf 1135009369000722460) (lf 2214780943) (lf 2214780943)) (node (lf 12685025441) (lf 15034138830) (lf 12685025441) (lf 12685025441)) (node (lf 57731273498697) (lf 84671925010446) (lf 57731273498697) (lf 57731273498697)) (lf 3211609))) (node (node (node (lf 319495) (lf 954858787574546478) (lf 319495) (lf 319495)) (node (lf 1532075) (lf 8855392014166615818286) (lf 1532075) (lf 1532075)) (node (lf 12249124497688531386380) (lf 1022407284762116108) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1085498367919390896) (lf 91269531746326) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214731789) (lf 954875280114745420) (lf 2214731789) (lf 2214731789)) (node (lf 1974449) (lf 1144052855897817140) (lf 1974449) (lf 1974449)) (node (lf 963886882651390098) (lf 138003474546720) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 208915598835820) (lf 96768029491236) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 5972893717) (lf 1135039056419192944) (lf 5972893717) (lf 5972893717)) (node (lf 11584834534455804051498) (lf 954865383637680186) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 139103053717709) (lf 990873291277369356) (lf 139103053717709) (lf 139103053717709)) (lf 3522863)) (node (node (lf 1318945) (lf 17047339036) (lf 1318945) (lf 1318945)) (node (lf 55530505150531) (lf 1135039061318140016) (lf 55530505150531) (lf 55530505150531)) (node (lf 131957033337000) (lf 7010591488410552565774) (lf 131957033337000) (lf 131957033337000)) (lf 3457381))) (node (node (node (lf 1253509) (lf 113261778346036) (lf 1253509) (lf 1253509)) (node (lf 15906152589) (lf 1135002771931463726) (lf 15906152589) (lf 15906152589)) (node (lf 8707800064226900869260) (lf 1044959917650018318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007251) (lf 7674566195271317061658) (lf 2007251) (lf 2007251))) (node (node (lf 7674638256168252850316) (lf 17047339143) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638579237) (lf 15034073142) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771141) (lf 1044959919260631078) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204511707326) (lf 14765309990) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 3959660571) (lf 123156979630108) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 139650459795514) (lf 33539064504349) (lf 33539064504349)) (node (lf 1013430876934635680) (lf 91268860657676) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359035)) (node (node (lf 1351717) (lf 126458870415388) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1144040763417215060) (lf 1630279) (lf 1630279)) (node (lf 2056431) (lf 82473304375316) (lf 2056431) (lf 2056431)) (lf 3359091)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 810743598491795502) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 15033368676) (lf 7047028805) (lf 7047028805)) (node (lf 2072813) (lf 7010591491709087449108) (lf 2072813) (lf 2072813))) (node (node (lf 13624270987) (lf 14362386486) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 918833286741590068) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513254010118275088) (lf 1022425977131155478) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7852564565) (lf 114359544709146) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801187861) (lf 17047404551) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 17047486518) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 972895731106496662) (lf 1044959920737026108) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260685) (lf 108864268189756) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 126450682740764) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 139651667755084) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 5682272792713718054926) (lf 131407277777095) (lf 131407277777095)) (lf 3375437))) (node (node (node (lf 1597603) (lf 8926461980) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 837765196256067630) (lf 12416589993) (lf 12416589993)) (node (lf 614467) (lf 9298240003512342544486) (lf 614467) (lf 614467)) (node (lf 9372026984762097385646) (lf 5903651740395191353366) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9961448974183116652550) (lf 117660227510330) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688721) (lf 139652339499060) (lf 62125695688721) (lf 62125695688721)) (node (lf 8855378520966094717072) (lf 1044959918455324698) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 66528440164409) (lf 8560145022098342395936) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 118207768879251) (lf 1080990363466727526) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813353) (lf 1144026468021010490) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622493385) (lf 1044959922616074328) (lf 123709622493385) (lf 123709622493385)) (node (lf 3490077) (lf 127556503011396) (lf 3490077) (lf 3490077))) (node (node (lf 270351) (lf 117661435002908) (lf 270351) (lf 270351)) (node (lf 104466222612640) (lf 138552828084348) (lf 104466222612640) (lf 104466222612640)) (node (lf 66528037642341) (lf 6936696425724523053070) (lf 66528037642341) (lf 66528037642341)) (lf 3342681))) (node (node (node (lf 1368199) (lf 1035923580733145134) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 1035951071275302958) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 1022425976460066828) (lf 121509793849485) (lf 121509793849485)) (node (lf 958547) (lf 7010609507207108591638) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 139651667558405) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 123157785034806) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1022408385884373028) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436585663037500) (lf 103365099356196) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10268893333) (lf 17046741112) (lf 10268893333) (lf 10268893333)) (node (lf 11584834533905444192282) (lf 1080981570796257338) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 138553499295948) (lf 82472767504396) (lf 138553499295948) (lf 138553499295948)) (lf 3195187)) (node (node (lf 15100813465) (lf 1035944469373550620) (lf 15100813465) (lf 15100813465)) (node (lf 55531042086981) (lf 139654889848956) (lf 55531042086981) (lf 55531042086981)) (node (lf 909387) (lf 8560136005003482988558) (lf 909387) (lf 909387)) (lf 3408231))) (node (node (node (lf 1384593) (lf 123157382996020) (lf 1384593) (lf 1384593)) (node (lf 1062946280492531852) (lf 918833285130797108) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 114912858300615) (lf 1022401787740766228) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023635) (lf 7010510430214329516058) (lf 2023635) (lf 2023635))) (node (node (lf 3422773267) (lf 1035944469373550597) (lf 3422773267) (lf 3422773267)) (node (lf 33538930286613) (lf 13825409078) (lf 33538930286613) (lf 33538930286613)) (node (lf 134705007206549) (lf 1022421580829409328) (lf 134705007206549) (lf 134705007206549)) (node (lf 3227907) (lf 104465416306736) (lf 3227907) (lf 3227907))) (node (node (lf 221195) (lf 95665565057052) (lf 221195) (lf 221195)) (node (lf 1423171021246464028) (lf 139650459959354) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 811043) (lf 101164465455116) (lf 811043) (lf 811043)) (lf 3506491)) (node (node (lf 10773348927599102173188) (lf 126450683117596) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 118211393167559) (lf 1144052858045300820) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859755) (lf 6936669407425293664276) (lf 1859755) (lf 1859755)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98959536390151) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 113261375045678) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 139654084690032) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 7674692292762348781588) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 126452897726518) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 1080977172347093044) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085573325) (lf 1130491477735243802) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980549813) (lf 127553684439066) (lf 16980549813) (lf 16980549813))) (node (node (lf 83418980840616371656237060) (lf 126452763508836) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857884217955877012) (lf 138546787418166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 1044959920871243838) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293455) (lf 14765490236) (lf 3293455) (lf 3293455))) (node (node (lf 10477894764999764770828) (lf 17046093852) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 139650796044462) (lf 139651667918924) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805189808295) (lf 6936651389728249266190) (lf 135805189808295) (lf 135805189808295)) (lf 3244369))) (node (node (node (lf 303109) (lf 17045880839) (lf 303109) (lf 303109)) (node (lf 3154468899) (lf 954876382377836590) (lf 3154468899) (lf 3154468899)) (node (lf 13758980235) (lf 1144052859253260390) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992464) (lf 84672461881366) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 927820697673220230) (lf 1035930177802911802) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1450159) (lf 1035926877187637300) (lf 1450159) (lf 1450159)) (node (lf 696403) (lf 1022408385615937568) (lf 696403) (lf 696403)) (node (lf 13872496543863466033208) (lf 107762877497376) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 117657878806662) (lf 126452897874022) (lf 117657878806662) (lf 117657878806662)) (node (lf 11511025036863824265240) (lf 113262180728890) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008925627905638552) (lf 15571116136) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195173) (lf 14765719640) (lf 3195173) (lf 3195173))) (node (node (lf 221207) (lf 116562057658396) (lf 221207) (lf 221207)) (node (lf 4765294659) (lf 15034073208) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642313) (lf 87970459942926) (lf 66528037642313) (lf 66528037642313)) (lf 3473755))) (node (node (node (lf 335889) (lf 95666438078510) (lf 335889) (lf 335889)) (node (lf 11476967565) (lf 1035923578652753966) (lf 11476967565) (lf 11476967565)) (node (lf 130306960662733) (lf 15234859020) (lf 130306960662733) (lf 130306960662733)) (node (lf 974899) (lf 104463671476246) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 126457662455813) (lf 11879456911) (lf 11879456911)) (node (lf 3691405347) (lf 1135009369000722486) (lf 3691405347) (lf 3691405347)) (node (lf 12544308434414017740820) (lf 1044959919126413348) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1139548161054703804) (lf 6936804525309719674918) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805780629) (lf 139654889177095) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 1035951072080609338) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709890961569) (lf 990876589812301836) (lf 123709890961569) (lf 123709890961569)) (lf 3522869)) (node (node (lf 2617548835) (lf 139652204494876) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904068) (lf 139652339761236) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 614443) (lf 8560172033800502018062) (lf 614443) (lf 614443)) (lf 3359083))) (node (node (node (lf 1646761) (lf 1035926879268028468) (lf 1646761) (lf 1646761)) (node (lf 1433647) (lf 98962757828660) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 1022418280415428628) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859795) (lf 6936804518712649908250) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 116556286296071) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 139652204494902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 1044959919931719728) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3514795) (lf 14765391920) (lf 3514795) (lf 3514795))) (node (node (lf 102264984453258) (lf 113261777682460) (lf 102264984453258) (lf 102264984453258)) (node (lf 16980091067) (lf 113263388852300) (lf 16980091067) (lf 16980091067)) (node (lf 59930430971973) (lf 8560172032700990390284) (lf 59930430971973) (lf 59930430971973)) (lf 3309885)) (node (node (lf 1368103) (lf 1080990361923141660) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 138553499238524) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023323630321834) (lf 84672327663636) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 14362386460) (lf 1597573) (lf 1597573)) (node (lf 7046897705) (lf 95665565122606) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 126451891093604) (lf 14027399365) (lf 14027399365)) (node (lf 16175194319) (lf 104463537258516) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000833945388945089052676) (lf 138547391594550) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458745999) (lf 963886880570114100) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085573265) (lf 1022420479841370138) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121147495) (lf 91270202834976) (lf 8121147495) (lf 8121147495))) (node (node (lf 810731505810817156) (lf 8926462052) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930775) (lf 139654083772470) (lf 34638441930775) (lf 34638441930775)) (node (lf 1549287205720621080) (lf 16845930564) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3277077) (lf 114361960628286) (lf 3277077) (lf 3277077))) (node (node (lf 2214813719) (lf 123157785034780) (lf 2214813719) (lf 2214813719)) (node (lf 12819308705) (lf 1035944476353019988) (lf 12819308705) (lf 12819308705)) (node (lf 9076870067985174806694) (lf 5903651735997144842254) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473749))) (node (node (node (lf 1351813) (lf 837765197128482862) (lf 1351813) (lf 1351813)) (node (lf 3959775243) (lf 113261375586350) (lf 3959775243) (lf 3959775243)) (node (lf 1679437) (lf 139654889177208) (lf 1679437) (lf 1679437)) (node (lf 132506789224625) (lf 8560009908611962896406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1140973581) (lf 139650459451397) (lf 1140973581) (lf 1140973581)) (node (lf 16174686383) (lf 1144040761269731380) (lf 16174686383) (lf 16174686383)) (node (lf 14295916739) (lf 1022425977802244128) (lf 14295916739) (lf 14295916739)) (node (lf 2072827) (lf 8560226086891635212320) (lf 2072827) (lf 2072827))) (node (node (lf 3825410071) (lf 139653412601861) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 1135020368278290490) (lf 12416622745) (lf 12416622745)) (node (lf 190221015138330) (lf 5682263784414951669772) (lf 190221015138330) (lf 190221015138330)) (lf 3162411)) (node (node (lf 4228046863) (lf 126457662455836) (lf 4228046863) (lf 4228046863)) (node (lf 13624713411) (lf 126457662603366) (lf 13624713411) (lf 13624713411)) (node (lf 131957033582760) (lf 91268994875406) (lf 131957033582760) (lf 131957033582760)) (lf 3514795))) (node (node (node (lf 1253511) (lf 139649654759470) (lf 1253511) (lf 1253511)) (node (lf 15906250917) (lf 8855473078959908634670) (lf 15906250917) (lf 15906250917)) (node (lf 121509793800333) (lf 1130491476929937422) (lf 121509793800333) (lf 121509793800333)) (node (lf 13651122103079349665842) (lf 6125039693076896153626) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14026940557) (lf 131955220865136) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 112156897542198) (lf 12148170899) (lf 12148170899)) (node (lf 121510330785941) (lf 1022421580158320678) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204310388927) (lf 990895283255083046) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14563942553) (lf 918829986595848220) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 139653010636858) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1013430876934635680) (lf 8560009903114404757516) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211577)) (node (node (lf 11476967587) (lf 14362279964) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 116556286427220) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2056429) (lf 118756785979406) (lf 2056429) (lf 2056429)) (lf 3408241))) (node (node (node (lf 1812045835) (lf 98964099989511) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 7527109350565335220276) (lf 26941189316623) (lf 26941189316623)) (node (lf 936862535504150670) (lf 1022431474555158548) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007157) (lf 7674692296060883664922) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 14362116103) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 131955757547574) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 1022421581366280248) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211529) (lf 104465953177656) (lf 3211529) (lf 3211529))) (node (node (lf 102264984453258) (lf 98964099989532) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548469) (lf 1144030867275546700) (lf 1548469) (lf 1548469)) (node (lf 107598678076773038304280612) (lf 127552744914956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195205)) (node (node (lf 88858040197222780681601030) (lf 1135039055815114780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 131955757613168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194637) (lf 8560009907512451268628) (lf 7584194637) (lf 7584194637)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 7527082325669036064814) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028807) (lf 139654889914492) (lf 7047028807) (lf 7047028807)) (node (lf 16175177933) (lf 7010555462912068419604) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624254603) (lf 139650056749063) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 9297996781644673400884) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 1130488178931875862) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 104463939911706) (lf 8389566565) (lf 8389566565))) (node (node (lf 46732801122323) (lf 14362279943) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702591025317) (lf 126458870415414) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 15235219512) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 8560172059089269456956) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 14361739292) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 139652339695692) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798918) (lf 7010429358823966933006) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227975))) (node (node (node (lf 1597579) (lf 126452897726492) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 1008908582789791790) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 138546787582052) (lf 15638143177) (lf 15638143177)) (node (lf 17114718415) (lf 1044956069761974292) (lf 17114718415) (lf 17114718415))) (node (node (lf 918813498284261508) (lf 113262180999226) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 123159665082420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579089) (lf 1130522264061280282) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577781975) (lf 7674692299359418548256) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 17046757476) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 963882482926190650) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441764505) (lf 1044959922079203408) (lf 119311441764505) (lf 119311441764505)) (node (lf 3375389) (lf 8560226106682844512324) (lf 3375389) (lf 3375389))) (node (node (lf 4228128791) (lf 139650459451420) (lf 4228128791) (lf 4228128791)) (node (lf 12416589985) (lf 14362984548) (lf 12416589985) (lf 12416589985)) (node (lf 57731273498665) (lf 6125039686479826386958) (lf 57731273498665) (lf 57731273498665)) (lf 3227993))) (node (node (node (lf 581639) (lf 117659422203950) (lf 581639) (lf 581639)) (node (lf 1400971) (lf 1144030865262280750) (lf 1400971) (lf 1400971)) (node (lf 12249124496039062568972) (lf 1022408384273760268) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1085498367650955440) (lf 96767089967126) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3288473613) (lf 117661435469900) (lf 3288473613) (lf 3288473613)) (node (lf 16174686353) (lf 918836583665713206) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 1044959918857977888) (lf 1744981) (lf 1744981)) (node (lf 1711436585663037500) (lf 7010591500505180471332) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3825475609) (lf 139654083944560) (lf 3825475609) (lf 3825475609)) (node (lf 11584834534455804051482) (lf 1144030866067587130) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1135030266232471756) (lf 8559955859918876213260) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3211569)) (node (node (lf 2214830105) (lf 117661971939356) (lf 2214830105) (lf 2214830105)) (node (lf 55531042021443) (lf 139654084542576) (lf 55531042021443) (lf 55531042021443)) (node (lf 893027) (lf 8560117990604973473806) (lf 893027) (lf 893027)) (lf 3506533))) (node (node (node (lf 1384581) (lf 954862085975212084) (lf 1384581) (lf 1384581)) (node (lf 15906349197) (lf 139649654652974) (lf 15906349197) (lf 15906349197)) (node (lf 8707854109071898132620) (lf 15234875406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007219) (lf 8560009910810986151962) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 117661972340820) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 13825245238) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307415701) (lf 15235072038) (lf 119311307415701) (lf 119311307415701)) (node (lf 1148555360443678910) (lf 127554489745446) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 237595) (lf 95664222879772) (lf 237595) (lf 237595)) (node (lf 68723570860085) (lf 1144040761672384570) (lf 68723570860085) (lf 68723570860085)) (node (lf 827491) (lf 7010555458514021908492) (lf 827491) (lf 827491)) (lf 3391803)) (node (node (lf 55528894275619) (lf 15033368604) (lf 55528894275619) (lf 55528894275619)) (node (lf 1468213065706651654) (lf 1080980466855444564) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 1958091) (lf 5903651739295679725588) (lf 1958091) (lf 1958091)) (lf 3391859)))) (node (node (node (node (lf 155659) (lf 8926461959) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 9297969756748374245422) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 17047486564) (lf 5973352521) (lf 5973352521)) (node (lf 1941709) (lf 990893083023835156) (lf 1941709) (lf 1941709))) (node (node (lf 11476885643) (lf 8926298166) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155307) (lf 8486421107193269551156) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396716465226405969936) (lf 1022435872735952918) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7852564533) (lf 118757591285786) (lf 7852564533) (lf 7852564533))) (node (node (lf 83417800140907063963435012) (lf 17047404679) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759972) (lf 126450683117622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270019068054) (lf 12617277500) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293453) (lf 114361826410556) (lf 3293453) (lf 3293453))) (node (node (lf 33537319477269) (lf 131948911968284) (lf 33537319477269) (lf 33537319477269)) (node (lf 17114325179) (lf 8855473095452583051340) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777063) (lf 5903633721598635327502) (lf 131407277777063) (lf 131407277777063)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 8053293063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 9297996778346138517550) (lf 15637815465) (lf 15637815465)) (node (lf 614411) (lf 1144046262183395430) (lf 614411) (lf 614411)) (node (lf 1974385) (lf 6936669408524805292054) (lf 1974385) (lf 1974385))) (node (node (lf 113811198713999) (lf 117660226895879) (lf 113811198713999) (lf 113811198713999)) (node (lf 1369121227842846736) (lf 1035951071677956148) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8855446076609906933904) (lf 15234973722) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 66527500640313) (lf 104464342564896) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83573018345606) (lf 126451891093509) (lf 83573018345606) (lf 83573018345606)) (node (lf 66524279136309) (lf 954876383183142970) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622493337) (lf 15235481688) (lf 123709622493337) (lf 123709622493337)) (node (lf 3522845) (lf 14765572166) (lf 3522845) (lf 3522845))) (node (node (lf 516129) (lf 112158239719452) (lf 516129) (lf 516129)) (node (lf 104466222547104) (lf 17047404750) (lf 104466222547104) (lf 104466222547104)) (node (lf 62129454227529) (lf 7010483402019495477262) (lf 62129454227529) (lf 62129454227529)) (lf 3359067))) (node (node (node (lf 1630343) (lf 1080959575597105157) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 1080987067549089838) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 1022431474018287628) (lf 121510062301381) (lf 121510062301381)) (node (lf 958515) (lf 990895282181341206) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 139651668025420) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 102261292744758) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 1022418281489170468) (lf 64327403610133) (lf 64327403610133)) (node (lf 1711436585663037500) (lf 104464611000356) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10805780631) (lf 17046634503) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 117660227403834) (lf 105016045559963) (lf 105016045559963)) (node (lf 138553297895628) (lf 5903651734897633214476) (lf 138553297895628) (lf 138553297895628)) (lf 3277107)) (node (node (lf 15100813457) (lf 1080980466318344220) (lf 15100813457) (lf 15100813457)) (node (lf 97926090784102505085681668) (lf 123159665344596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909355) (lf 103363622961166) (lf 909355) (lf 909355)) (lf 3424615))) (node (node (node (lf 1646737) (lf 98964972798004) (lf 1646737) (lf 1646737)) (node (lf 1062952877965000844) (lf 113261777698868) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 114912858300559) (lf 1022405086275698708) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023603) (lf 91269800181786) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 1035944471588290644) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 138552290541622) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1022425978875985968) (lf 134704470204565) (lf 134704470204565)) (node (lf 3260675) (lf 107763951239216) (lf 3260675) (lf 3260675))) (node (node (lf 483355) (lf 1135002771930857500) (lf 483355) (lf 483355)) (node (lf 1423205656064114716) (lf 1144052856300470330) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1892579) (lf 8560136003903971360780) (lf 1892579) (lf 1892579)) (lf 3522875)) (node (node (lf 12148056227) (lf 131948912345116) (lf 12148056227) (lf 12148056227)) (node (lf 127008023060679) (lf 15034138724) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056395) (lf 7674539170375017906196) (lf 2056395) (lf 2056395)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 9060139036) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 123156979695662) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 138553498501240) (lf 14027399367) (lf 14027399367)) (node (lf 7449927727) (lf 990895282047123476) (lf 7449927727) (lf 7449927727))) (node (node (lf 42333143932939) (lf 131950321729590) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015240155279) (lf 113261778239540) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178595533) (lf 1022407285701640218) (lf 132505178595533) (lf 132505178595533)) (node (lf 16443416757) (lf 6493992592248802672672) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516071190675) (lf 131950321729636) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 17046470710) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 15235268670) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 127555966140476) (lf 3178773) (lf 3178773))) (node (node (lf 10478020867438799962132) (lf 918836583665713180) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12819341489) (lf 1144052857508429900) (lf 12819341489) (lf 12819341489)) (node (lf 9076870068535266394310) (lf 7010438366023221690382) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342673))) (node (node (node (lf 565253) (lf 17046757404) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 123159128162350) (lf 3959808043) (lf 3959808043)) (node (lf 13893198019) (lf 1135039055815180400) (lf 13893198019) (lf 13893198019)) (node (lf 13577312605488510992432) (lf 6789122477532624715798) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842263877932630150) (lf 1080966174076698682) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686383) (lf 1080962874132430900) (lf 16174686383) (lf 16174686383)) (node (lf 680003) (lf 1022413883174158368) (lf 680003) (lf 680003)) (node (lf 113643491687329514818043960) (lf 7674737335355692335136) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1253401) (lf 1135033558256893957) (lf 1253401) (lf 1253401)) (node (lf 11511308765289750265880) (lf 1035941176475959354) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 977398781112287384) (lf 6124958620587021942796) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227941) (lf 15571058792) (lf 3227941) (lf 3227941))) (node (node (lf 4228079631) (lf 14362984476) (lf 4228079631) (lf 4228079631)) (node (lf 5570601027) (lf 17047486670) (lf 5570601027) (lf 5570601027)) (node (lf 66528037642281) (lf 8560027918612425900046) (lf 66528037642281) (lf 66528037642281)) (lf 3490139))) (node (node (node (lf 335897) (lf 95666572296238) (lf 335897) (lf 335897)) (node (lf 12684976269) (lf 1080959575597547566) (lf 12684976269) (lf 12684976269)) (node (lf 121510062301325) (lf 16845471756) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 114359276273686) (lf 811091) (lf 811091))) (node (node (lf 14026940559) (lf 126457662709862) (lf 14026940559) (lf 14026940559)) (node (lf 92484965266054652776169490) (lf 139650459451446) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510599237843) (lf 1022413883576811558) (lf 121510599237843) (lf 121510599237843)) (node (lf 1139548161054572732) (lf 7010591501604692099110) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12416393365) (lf 810743593928343580) (lf 12416393365) (lf 12416393365)) (node (lf 105015911211163) (lf 1080987068354396218) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890896033) (lf 8559982881516640485388) (lf 123709890896033) (lf 123709890896033)) (lf 3424567)) (node (node (lf 2885984291) (lf 15034138652) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 139653010849876) (lf 117111747289283) (lf 117111747289283)) (node (lf 13355938164704931299370) (lf 107761669537806) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3457387))) (node (node (node (lf 7379454317793767374980) (lf 1080962875541815348) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189349415) (lf 1035926877187260468) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813078204559) (lf 1022420479438716948) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859763) (lf 990893083426488346) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 139652204494853) (lf 10403111059) (lf 10403111059)) (node (lf 93091568007182266614972436) (lf 15034138678) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9002984002601856041108) (lf 15235153968) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3547567) (lf 7010609525898806263864) (lf 3547567) (lf 3547567))) (node (node (lf 10403070090) (lf 117659824193564) (lf 10403070090) (lf 10403070090)) (node (lf 12685107381) (lf 139651802824780) (lf 12685107381) (lf 12685107381)) (node (lf 59930430971941) (lf 114358605185036) (lf 59930430971941) (lf 59930430971941)) (lf 3350935)) (node (node (lf 30239724216359) (lf 126451891093532) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 17047486678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 6789122476433113088020) (lf 1941613) (lf 1941613)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 14362402844) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 1135002771930923054) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 1135033558256894052) (lf 14564270277) (lf 14564270277)) (node (lf 16175194287) (lf 8560172037099036901396) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797105876965343236) (lf 17046093829) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7010555477762724118670) (lf 954862083760619572) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178595473) (lf 1022421579353014298) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121147447) (lf 7674638256163890004000) (lf 8121147447) (lf 8121147447))) (node (node (lf 954846693886673028) (lf 8053882887) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772698647) (lf 138546787582006) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549304248486395928) (lf 1022431477910601798) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3293461) (lf 118760007204926) (lf 3293461) (lf 3293461))) (node (node (lf 2214813711) (lf 102261292744732) (lf 2214813711) (lf 2214813711)) (node (lf 12819243169) (lf 1080980472626806868) (lf 12819243169) (lf 12819243169)) (node (lf 1908841) (lf 6125012664882062114830) (lf 1908841) (lf 1908841)) (lf 3490133))) (node (node (node (lf 1613957) (lf 837765197262700590) (lf 1613957) (lf 1613957)) (node (lf 10994520702000933650442) (lf 1135020367472984110) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 1022398488668962828) (lf 44535388921869) (lf 44535388921869)) (node (lf 1085498367919587536) (lf 87970996813846) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214731791) (lf 139650460065850) (lf 2214731791) (lf 2214731791)) (node (lf 1450153) (lf 9298239976024551850036) (lf 1450153) (lf 1450153)) (node (lf 14295916691) (lf 1022431475360464928) (lf 14295916691) (lf 14295916691)) (node (lf 2089211) (lf 114359947362336) (lf 2089211) (lf 2089211))) (node (node (lf 5972893719) (lf 139653412855910) (lf 5972893719) (lf 5972893719)) (node (lf 101716906541208) (lf 139651802677306) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709890928845) (lf 5903624713299868942348) (lf 123709890928845) (lf 123709890928845)) (lf 3408175)) (node (node (lf 188431) (lf 131955220676636) (lf 188431) (lf 188431)) (node (lf 13624729795) (lf 1135033563760001126) (lf 13624729795) (lf 13624729795)) (node (lf 1080992019110232232) (lf 7674638246268285353998) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3375461))) (node (node (node (lf 1384583) (lf 139649654775854) (lf 1384583) (lf 1384583)) (node (lf 12685025421) (lf 1035923579860729902) (lf 12685025421) (lf 12685025421)) (node (lf 130306960629901) (lf 1022420479036063758) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023669) (lf 6789122479731647971354) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 138552290615420) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 139651667558454) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237829) (lf 1022425978204897318) (lf 121510599237829) (lf 121510599237829)) (node (lf 140204511772910) (lf 103365233573926) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 14564139161) (lf 113261374980124) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 1080966172667314234) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709823844512) (lf 87970325725196) (lf 123709823844512) (lf 123709823844512)) (lf 3227961)) (node (node (lf 12013838499) (lf 138552827412508) (lf 12013838499) (lf 12013838499)) (node (lf 954873085387358340) (lf 1135023662652227668) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941707) (lf 14765113358) (lf 1941707) (lf 1941707)) (lf 3441009))) (node (node (node (lf 2885787659) (lf 98965107179572) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994319) (lf 927843789899776052) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781587041621250719886) (lf 1022435872601735188) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389599349) (lf 990895282449776666) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161240211) (lf 131955757719664) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 14362279990) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 1022425979412856888) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 118759604551736) (lf 3227913) (lf 3227913))) (node (node (lf 102264984453258) (lf 139650056749084) (lf 102264984453258) (lf 102264984453258)) (node (lf 16980091061) (lf 123159665279052) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076771388835266596) (lf 5682263785514463297550) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227973)) (node (node (lf 783718705347707014) (lf 139654083772444) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1646665) (lf 1135039061855010928) (lf 1646665) (lf 1646665)) (node (lf 8389501029) (lf 87970862596116) (lf 8389501029) (lf 8389501029)) (lf 3375485))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 7822230230848925761582) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 126458870415460) (lf 5436416069) (lf 5436416069)) (node (lf 1974509) (lf 96766955749396) (lf 1974509) (lf 1974509))) (node (node (lf 10403045515) (lf 102263507337270) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 1144016572013559860) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418185) (lf 1022405086409916438) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566549) (lf 107762474844186) (lf 8389566549) (lf 8389566549))) (node (node (lf 29139004497941) (lf 138552827486332) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 15033368630) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 1022421581634715708) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 107764756545596) (lf 3195149) (lf 3195149))) (node (node (lf 33537051025429) (lf 15032827932) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341807) (lf 1080987069562355788) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798886) (lf 8559955861018387841038) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260743))) (node (node (node (lf 1335443) (lf 131950321729564) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 837765194913890350) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 17046634596) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 14765162516) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 113262181015610) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1080981570393604148) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 124809334964250) (lf 132506252353737) (lf 132506252353737)) (node (lf 139654554501334) (lf 8560136014899087638560) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 3691175955) (lf 1080990361923141637) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730988573316399126) (lf 918836585276473402) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 15235416144) (lf 123709622509769) (lf 123709622509769)) (node (lf 3440925) (lf 8560262135479863541828) (lf 3440925) (lf 3440925))) (node (node (lf 270359) (lf 113263388491804) (lf 270359) (lf 270359)) (node (lf 855787295642878112) (lf 126458200178790) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 66528037642343) (lf 6493974567954688507918) (lf 66528037642343) (lf 66528037642343)) (lf 3277145))) (node (node (node (lf 1171591) (lf 95666437914670) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 1080981569990950958) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 1022413881831981068) (lf 114912724082829) (lf 114912724082829)) (node (lf 1085497268139327664) (lf 6936804516513626652694) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5435957261) (lf 1035940071326973957) (lf 5435957261) (lf 5435957261)) (node (lf 16174686377) (lf 954865381221548086) (lf 16174686377) (lf 16174686377)) (node (lf 48933972369477) (lf 15235022880) (lf 48933972369477) (lf 48933972369477)) (node (lf 208915598835772) (lf 101166076067876) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 5972959257) (lf 139654083772423) (lf 5972959257) (lf 5972959257)) (node (lf 11584834534455803985946) (lf 123159665131578) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123160135106764) (lf 81373255860236) (lf 123160135106764) (lf 123160135106764)) (lf 3244337)) (node (node (lf 2214830097) (lf 123159530078236) (lf 2214830097) (lf 2214830097)) (node (lf 55530505183301) (lf 138552290541688) (lf 55530505183301) (lf 55530505183301)) (node (lf 893003) (lf 101164599672846) (lf 893003) (lf 893003)) (lf 3539301))) (node (node (node (lf 1646725) (lf 954862082686615559) (lf 1646725) (lf 1646725)) (node (lf 846773498378748044) (lf 1144052855495163950) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8707854107422429315212) (lf 16845488142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 87971265249306) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 116557158842452) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 126457662455862) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 1022418282294476848) (lf 134704738771093) (lf 134704738771093)) (node (lf 3162371) (lf 101166881374256) (lf 3162371) (lf 3162371))) (node (node (lf 3959660571) (lf 1035923578652311580) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 9298239979323086733370) (lf 68723570860061) (lf 68723570860061)) (node (lf 843875) (lf 96766418878476) (lf 843875) (lf 843875)) (lf 3440955)) (node (node (lf 55528894308389) (lf 138553498501148) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736542807803314182) (lf 1144046260975435860) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1958059) (lf 6493947549655459119124) (lf 1958059) (lf 1958059)) (lf 3424627)))) (node (node (node (node (lf 548875) (lf 95666437472284) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 1144013273075974190) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 1080990369439416422) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 101165002326036) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 9060515894) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155303) (lf 1144026467618357300) (lf 105015240155303) (lf 105015240155303)) (node (lf 1513271052884049936) (lf 124809334931478) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 7852433461) (lf 1044956070164627482) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980732527781374738436) (lf 15033204743) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759956) (lf 131948912345142) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 16845865020) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162383) (lf 118759872987196) (lf 3162383) (lf 3162383))) (node (node (lf 33537319477261) (lf 8053506076) (lf 33537319477261) (lf 33537319477261)) (node (lf 17114325167) (lf 1144040762880344140) (lf 17114325167) (lf 17114325167)) (node (lf 135805324288199) (lf 6124994650483552600078) (lf 135805324288199) (lf 135805324288199)) (lf 3490125))) (node (node (node (lf 106501) (lf 9060679708) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 1144016571610906670) (lf 15637881001) (lf 15637881001)) (node (lf 13893214411) (lf 1135033558257041510) (lf 13893214411) (lf 13893214411)) (node (lf 62129856913489) (lf 7010456384819777716246) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 113811198697611) (lf 123157785665594) (lf 113811198697611) (lf 113811198697611)) (node (lf 11216124826914795094032) (lf 1135030263480287284) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855446076609772716176) (lf 16845586458) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13872496543863466164312) (lf 7305793446681575456800) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 963853893275631750) (lf 126452763656294) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279136297) (lf 117661570121786) (lf 66524279136297) (lf 66524279136297)) (node (lf 1008925627905638600) (lf 1859804) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3211553) (lf 8560262142076933308496) (lf 3211553) (lf 3211553))) (node (node (lf 1812127759) (lf 1135019264605519900) (lf 1812127759) (lf 1812127759)) (node (lf 104465954111648) (lf 126458871267430) (lf 104465954111648) (lf 104465954111648)) (node (lf 66527500738633) (lf 7674566188674247294990) (lf 66527500738633) (lf 66527500738633)) (lf 3391835))) (node (node (node (lf 204807) (lf 1080959577006932014) (lf 204807) (lf 204807)) (node (lf 11879669925) (lf 1135030263077634094) (lf 11879669925) (lf 11879669925)) (node (lf 130306155323589) (lf 1022435872064864268) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 103364159832086) (lf 974947) (lf 974947))) (node (node (lf 9731956877) (lf 139651667558407) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 1080966172666970166) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 1022420480512458788) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 139104664527069) (lf 127554355527716) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12416393367) (lf 139654889177093) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648923) (lf 1135024766324801594) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232471756) (lf 6789095450437302304780) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3375413)) (node (node (lf 123156108083344) (lf 116556286296092) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926681079912863791333380) (lf 1080981572541087828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811083) (lf 8560145012202737745934) (lf 811083) (lf 811083)) (lf 3457383))) (node (node (node (lf 1384601) (lf 98962757812231) (lf 1384601) (lf 1384601)) (node (lf 1062952877562298508) (lf 954862082686631988) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 131405666967751) (lf 1022407285298987028) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056403) (lf 7010555466210603302938) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 1080980467727859796) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 17047339062) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834406084) (lf 1022431476434206768) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326211) (lf 114361021104176) (lf 3326211) (lf 3326211))) (node (node (lf 3959644179) (lf 139649654046748) (lf 3959644179) (lf 3959644179)) (node (lf 12685107381) (lf 954876384391102540) (lf 12685107381) (lf 12685107381)) (node (lf 1859779) (lf 103363488743436) (lf 1859779) (lf 1859779)) (lf 3244349)) (node (node (lf 12148088997) (lf 8053882908) (lf 12148088997) (lf 12148088997)) (node (lf 118211393151171) (lf 131956429471856) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056363) (lf 990876590349172756) (lf 2056363) (lf 2056363)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 13825531932) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 95664222945326) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 17047486584) (lf 14564270279) (lf 14564270279)) (node (lf 16175194343) (lf 8560136008302017871892) (lf 16175194343) (lf 16175194343))) (node (node (lf 42333143965709) (lf 8926462006) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015105904783) (lf 1135020367875637300) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085573321) (lf 1022408385213284378) (lf 123709085573321) (lf 123709085573321)) (node (lf 138554908508340) (lf 90170691190816) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 117110136283283) (lf 131950455947364) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772796967) (lf 139653412601910) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426865737) (lf 16845881406) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195157) (lf 107764890763326) (lf 3195157) (lf 3195157))) (node (node (lf 10478020867438799962124) (lf 113262180384796) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819341473) (lf 117661972938836) (lf 12819341473) (lf 12819341473)) (node (lf 9076870068535266394278) (lf 7305586271203111387150) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375445))) (node (node (node (lf 1155205) (lf 810743599364210734) (lf 1155205) (lf 1155205)) (node (lf 3154468875) (lf 1035941175670652974) (lf 3154468875) (lf 3154468875)) (node (lf 13893197963) (lf 139654083838064) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510795824) (lf 6936696430122569564182) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 927837190414786694) (lf 102263507845178) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879702697) (lf 139650057142324) (lf 11879702697) (lf 11879702697)) (node (lf 679955) (lf 1022418281220735008) (lf 679955) (lf 679955)) (node (lf 13872496543862660726840) (lf 8560181050895361425440) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1677910037) (lf 1135033558861054054) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 1080977172749746234) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1008925627905540248) (lf 7010402336126691033100) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260709)) (node (node (lf 221199) (lf 15034073116) (lf 221199) (lf 221199)) (node (lf 97322144410151951708749891) (lf 13825409124) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 132506789404841) (lf 90169483231246) (lf 132506789404841) (lf 132506789404841)) (lf 3539291))) (node (node (node (lf 79791760605869320014184452) (lf 1135002772535476270) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12685025445) (lf 95665565499438) (lf 12685025445) (lf 12685025445)) (node (lf 130306155323533) (lf 1022398488803180558) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 14765178902) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 126457662726246) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 113263388491830) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530437) (lf 1022418281623388198) (lf 119311307530437) (lf 119311307530437)) (node (lf 1139548160517701820) (lf 101166210285606) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14563877013) (lf 95661135872028) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 123157785542714) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622460577) (lf 84671790792716) (lf 123709622460577) (lf 123709622460577)) (lf 3473719)) (node (node (lf 3422855203) (lf 126458199326748) (lf 3422855203) (lf 3422855203)) (node (lf 117111747322053) (lf 1035944469373681748) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958125) (lf 108861181181966) (lf 1958125) (lf 1958125)) (lf 3539307))) (node (node (node (lf 1138699) (lf 1080962875676033076) (lf 1138699) (lf 1138699)) (node (lf 26941189349391) (lf 98964100005940) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532684431) (lf 1022421578950361108) (lf 131405532684431) (lf 131405532684431)) (node (lf 1728691) (lf 101165404979226) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 139652204896340) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 14362116150) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 16845766704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3383707) (lf 990895284463042616) (lf 3383707) (lf 3383707))) (node (node (lf 12483518610) (lf 123157382332444) (lf 12483518610) (lf 12483518610)) (node (lf 139100906021045) (lf 963886882180726860) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731139018789) (lf 118756651761676) (lf 57731139018789) (lf 57731139018789)) (lf 3547567)) (node (node (lf 56628003282983) (lf 139653412601884) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 14362280036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 6936696429023057936404) (lf 7584194661) (lf 7584194661)) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 15032614919) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 139649654112302) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 139653412601956) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 107762072190996) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797112474236461060) (lf 17046741046) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8781505959783715651750) (lf 8486457135990288580660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556937) (lf 1022431474957811738) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798647) (lf 96767761055776) (lf 7986798647) (lf 7986798647))) (node (node (lf 954862087049461892) (lf 9060679780) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424767508519) (lf 17046634550) (lf 65424767508519) (lf 65424767508519)) (node (lf 12691900403601361141784) (lf 1022435875957178438) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326229) (lf 14765506622) (lf 3326229) (lf 3326229))) (node (node (lf 4228128795) (lf 1080966172666970140) (lf 4228128795) (lf 4228128795)) (node (lf 12685090993) (lf 1135023668155351124) (lf 12685090993) (lf 12685090993)) (node (lf 62129454243941) (lf 6936669404126758780942) (lf 62129454243941) (lf 62129454243941)) (lf 3539285))) (node (node (node (lf 122887) (lf 918829990421299246) (lf 122887) (lf 122887)) (node (lf 1433771) (lf 139651802578990) (lf 1433771) (lf 1433771)) (node (lf 44535388872717) (lf 1022399588180606988) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919587504) (lf 90170020102166) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288473615) (lf 139650459451399) (lf 3288473615) (lf 3288473615)) (node (lf 16174686377) (lf 1144046258827952180) (lf 16174686377) (lf 16174686377)) (node (lf 14430134467) (lf 1022435873407041568) (lf 14430134467) (lf 14430134467)) (node (lf 2056379) (lf 14765260832) (lf 2056379) (lf 2056379))) (node (node (lf 2214797333) (lf 139653412601863) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 954865382295502906) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 6789068428839538032652) (lf 139103322218709) (lf 139103322218709)) (lf 3440943)) (node (node (lf 516119) (lf 13825409052) (lf 516119) (lf 516119)) (node (lf 8338874188302428700867) (lf 139653413453926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108541313192) (lf 8560081961807954444302) (lf 128108541313192) (lf 128108541313192)) (lf 3391845))) (node (node (node (lf 1646727) (lf 98964972421172) (lf 1646727) (lf 1646727)) (node (lf 15906250893) (lf 1144040760867078190) (lf 15906250893) (lf 15906250893)) (node (lf 8707854109071898132676) (lf 1022431474152505358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056437) (lf 6936696432321592819738) (lf 2056437) (lf 2056437))) (node (node (lf 14027071633) (lf 17047339013) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 116562057658422) (lf 12550824083) (lf 12550824083)) (node (lf 134705007239381) (lf 1022431475763118118) (lf 134705007239381) (lf 134705007239381)) (node (lf 1148555360443678910) (lf 104464745218086) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7969822190145161576596) (lf 954858784151683100) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227823600260169882) (lf 102262635266106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709823778976) (lf 90169349013516) (lf 123709823778976) (lf 123709823778976)) (lf 3277113)) (node (node (lf 11476983971) (lf 17047404572) (lf 11476983971) (lf 11476983971)) (node (lf 954875284410613892) (lf 139652204626004) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1941675) (lf 127552879132686) (lf 1941675) (lf 1941675)) (lf 3457393))) (node (node (node (lf 9597722763) (lf 1135006071070359604) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 1008908583192444980) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071971074416656526) (lf 1044959918052671508) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121131109) (lf 8560136011600552755226) (lf 8121131109) (lf 8121131109))) (node (node (lf 7748434236364146507923) (lf 131955757736048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 138552827412534) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 1022431476971077688) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260681) (lf 14765457464) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 102258474139676) (lf 18143888236565) (lf 18143888236565)) (node (lf 2072765) (lf 117661435199564) (lf 2072765) (lf 2072765)) (node (lf 1892455) (lf 5903624714399380570126) (lf 1892455) (lf 1892455)) (lf 3260741)) (node (node (lf 8486285992611741450374) (lf 17046634524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 139654084608112) (lf 4899528773) (lf 4899528773)) (node (lf 7315693645) (lf 7010501419716539875348) (lf 7315693645) (lf 7315693645)) (lf 3391869))))) (node (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 1008905284254859310) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 131956428636260) (lf 5973286981) (lf 5973286981)) (node (lf 16980484301) (lf 6936804515414115024916) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476787339) (lf 102263641554998) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 7822338320538517733428) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843418129) (lf 1022420479572934678) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566517) (lf 108861986488346) (lf 8389566517) (lf 8389566517))) (node (node (lf 46731190542357) (lf 17047404549) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 138553498501174) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068102) (lf 138003474776124) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3244301) (lf 990900782289698876) (lf 3244301) (lf 3244301))) (node (node (lf 33537051025421) (lf 6711328796) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309039) (lf 139653010784332) (lf 4228309039) (lf 4228309039)) (node (lf 108203214755541699262988326) (lf 81373390077966) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342663))) (node (node (node (lf 1597587) (lf 131950455947292) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 8855274920576303972398) (lf 15637749925) (lf 15637749925)) (node (lf 630859) (lf 139654889177188) (lf 630859) (lf 630859)) (node (lf 16040714415) (lf 127553281785876) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 954865384510095418) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688745) (lf 117659824750644) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353681) (lf 138003474497562) (lf 132506252353681) (lf 132506252353681)) (node (lf 66528440295513) (lf 103364830920736) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10256632912558071889926) (lf 1080990363332509798) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1515577) (lf 918836586618650682) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 16846028880) (lf 123709622509721) (lf 123709622509721)) (node (lf 3473693) (lf 14765555780) (lf 3473693) (lf 3473693))) (node (node (lf 4228128783) (lf 954875276826345500) (lf 4228128783) (lf 4228128783)) (node (lf 104466222612656) (lf 131955758317680) (lf 104466222612656) (lf 104466222612656)) (node (lf 62129454243913) (lf 6789122473134578204686) (lf 62129454243913) (lf 62129454243913)) (lf 3293529))) (node (node (node (lf 1237127) (lf 1035923578652311557) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 139652339449902) (lf 11745452171) (lf 11745452171)) (node (lf 121509793849541) (lf 1022418279878557708) (lf 121509793849541) (lf 121509793849541)) (node (lf 974965) (lf 101165136543766) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 112159112495180) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 117660226895926) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369429) (lf 16845635616) (lf 48933972369429) (lf 48933972369429)) (node (lf 208915598770236) (lf 7010609514903689986084) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 5973155865) (lf 138547391594616) (lf 5973155865) (lf 5973155865)) (node (lf 11584825526706189451290) (lf 1035945574522470458) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 138553499295956) (lf 990874390789013516) (lf 138553499295956) (lf 138553499295956)) (lf 3309873)) (node (node (lf 1297054836503805968) (lf 116554944118812) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 55531042054213) (lf 17047339128) (lf 55531042054213) (lf 55531042054213)) (node (lf 892971) (lf 7010609502809062080526) (lf 892971) (lf 892971)) (lf 3359079))) (node (node (node (lf 1253521) (lf 117659824857140) (lf 1253521) (lf 1253521)) (node (lf 1062952877965000868) (lf 837768490630168628) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8707854109071898083468) (lf 1022399588717477908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023651) (lf 90170288537626) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 116554944118791) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286629) (lf 131955220676662) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510330671253) (lf 1022420481317765168) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 103365904662576) (lf 3195139) (lf 3195139))) (node (node (lf 221203) (lf 1080959575597105180) (lf 221203) (lf 221203)) (node (lf 68723570810909) (lf 1144046259230605370) (lf 68723570810909) (lf 68723570810909)) (node (lf 811075) (lf 6936804511016068513804) (lf 811075) (lf 811075)) (lf 3473723)) (node (node (lf 10773132748219717271556) (lf 17047486492) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1468229558448218118) (lf 139652204789844) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1859787) (lf 6789095454835348815892) (lf 1859787) (lf 1859787)) (lf 3473779)))) (node (node (node (node (lf 548899) (lf 95666571690012) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 837765192095285294) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 139653413601382) (lf 7047159881) (lf 7047159881)) (node (lf 7584211047) (lf 7010609506107596963860) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 126450682740741) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 954876382780489780) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858317001) (lf 1022405086678351898) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980549845) (lf 14765211674) (lf 16980549845) (lf 16980549845))) (node (node (lf 83418980840614172431630340) (lf 126450683117573) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 8053882934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270018969750) (lf 1022435875420307518) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211535) (lf 1044956072446328892) (lf 3211535) (lf 3211535))) (node (node (lf 33537050976269) (lf 138546787041308) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200551866543) (lf 1144046260438564940) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108608413863) (lf 6789077437138304417806) (lf 128108608413863) (lf 128108608413863)) (lf 3211601))) (node (node (node (lf 172037) (lf 17046741020) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 1144026467215704110) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 139653412749414) (lf 13758980291) (lf 13758980291)) (node (lf 62129454063665) (lf 8559982887014198624278) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 783705509597364358) (lf 102263507681338) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1369155862660448272) (lf 139653010587700) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1728595) (lf 1022407286104293408) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 8560172043696106668064) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 117657945956486) (lf 126451891093511) (lf 117657945956486) (lf 117657945956486)) (node (lf 66524279136281) (lf 123159128260666) (lf 66524279136281) (lf 66524279136281)) (node (lf 8265118743802991411352) (lf 2056412) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3244321) (lf 14765654096) (lf 3244321) (lf 3244321))) (node (node (lf 4228079639) (lf 139651667558428) (lf 4228079639) (lf 4228079639)) (node (lf 103366442483872) (lf 131956429406320) (lf 103366442483872) (lf 103366442483872)) (node (lf 66527500738601) (lf 8560009904213916385294) (lf 66527500738601) (lf 66527500738601)) (lf 3440987))) (node (node (node (lf 598023) (lf 1080959575597105159) (lf 598023) (lf 598023)) (node (lf 11879669901) (lf 139653010538542) (lf 11879669901) (lf 11879669901)) (node (lf 114912724033677) (lf 1044959917515800588) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 8560145016600784257046) (lf 974931) (lf 974931))) (node (node (lf 10805715087) (lf 14362984583) (lf 10805715087) (lf 10805715087)) (node (lf 3959873587) (lf 102262634922038) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623764) (lf 1022421580024102948) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1139548161054703836) (lf 96768163708966) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14563877015) (lf 139654889250940) (lf 14563877015) (lf 14563877015)) (node (lf 103916399583387) (lf 139652339548218) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890961617) (lf 6936669403027247153164) (lf 123709890961617) (lf 123709890961617)) (lf 3424565)) (node (node (lf 1335331) (lf 1135023662652096540) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 1135024768069632084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811051) (lf 104463134605326) (lf 811051) (lf 811051)) (lf 3539303))) (node (node (node (lf 1646745) (lf 1035926877187244037) (lf 1646745) (lf 1646745)) (node (lf 1062952877964951692) (lf 123157382348852) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 114912858267791) (lf 1022408384810631188) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056371) (lf 96767358402586) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 116557159006292) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 116554944118838) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117540287063797563540) (lf 1022435874480783408) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3416479) (lf 118759067680816) (lf 3416479) (lf 3416479))) (node (node (lf 3959644171) (lf 98959670804508) (lf 3959644171) (lf 3959644171)) (node (lf 1548475) (lf 117661570269260) (lf 1548475) (lf 1548475)) (node (lf 1859747) (lf 104463000387596) (lf 1859747) (lf 1859747)) (lf 3277117)) (node (node (lf 810740302977712260) (lf 17046470684) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127008023109831) (lf 15034138744) (lf 127008023109831) (lf 127008023109831)) (node (lf 1663147) (lf 8559982885914686996500) (lf 1663147) (lf 1663147)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 116557158711324) (lf 1335429) (lf 1335429)) (node (lf 7046832169) (lf 1080959575597170734) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 139654889996412) (lf 15638012103) (lf 15638012103)) (node (lf 17114734831) (lf 103364025614356) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887580933094851559428) (lf 9060679734) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 105015105872015) (lf 139651802628148) (lf 105015105872015) (lf 105015105872015)) (node (lf 132506252353743) (lf 1022418280818081818) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023543) (lf 8560036935707285307424) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 8053882885) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930791) (lf 1135039055815114806) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426865689) (lf 15235317828) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227925) (lf 108864402407486) (lf 3227925) (lf 3227925))) (node (node (lf 10478020865789331144716) (lf 117660226895900) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819308721) (lf 123159531077716) (lf 12819308721) (lf 12819308721)) (node (lf 8781695141208057757862) (lf 82472901722126) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424597))) (node (node (node (lf 1220741) (lf 95666437537838) (lf 1220741) (lf 1220741)) (node (lf 3959775267) (lf 1080977171944439854) (lf 3959775267) (lf 3959775267)) (node (lf 927853687049044106) (lf 1144052859924349040) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507057856721) (lf 7010483406417541988374) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 927837190347636870) (lf 1135009369605242938) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11879702673) (lf 8855473082258443518004) (lf 11879702673) (lf 11879702673)) (node (lf 14430150867) (lf 1022420480244023328) (lf 14430150867) (lf 14430150867)) (node (lf 13872496542763149099064) (lf 108862389141536) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2214797335) (lf 1135033558995271782) (lf 2214797335) (lf 2214797335)) (node (lf 12416622761) (lf 113262180892730) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627771322520) (lf 78074720927756) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3211559)) (node (node (lf 516123) (lf 13825245212) (lf 516123) (lf 516123)) (node (lf 13356277955) (lf 17047339108) (lf 13356277955) (lf 13356277955)) (node (lf 131957033582792) (lf 8560036925811680657422) (lf 131957033582792) (lf 131957033582792)) (lf 3318163))) (node (node (node (lf 1187975) (lf 1135002772669693998) (lf 1187975) (lf 1187975)) (node (lf 11879620749) (lf 139649654489134) (lf 11879620749) (lf 11879620749)) (node (lf 130306960629957) (lf 1130488178395004942) (lf 130306960629957) (lf 130306960629957)) (node (lf 679987) (lf 127553416003606) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 131955220848752) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 117661435002934) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530389) (lf 1022420480646676518) (lf 119311307530389) (lf 119311307530389)) (node (lf 9335178535360133824700) (lf 7010609516003201613862) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416458905) (lf 837765192095219740) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 1135030263882940474) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709823844560) (lf 6936696424625011425292) (lf 123709823844560) (lf 123709823844560)) (lf 3522871)) (node (node (lf 11208532131) (lf 131955757547548) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 1080980466318475348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941731) (lf 114358739402766) (lf 1941731) (lf 1941731)) (lf 3285391))) (node (node (node (lf 1006739467) (lf 98964972961844) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 139650056765492) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074416656582) (lf 1022425976996937748) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9224480056518695862450) (lf 7010609509406131847194) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 139652204494855) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 126458199326774) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 1022420481854636088) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178761) (lf 103366441533496) (lf 3178761) (lf 3178761))) (node (node (lf 12483518602) (lf 1080962874132037660) (lf 12483518602) (lf 12483518602)) (node (lf 16980091067) (lf 8855392030659290234956) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280644) (lf 14765096972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359043)) (node (node (lf 56628540203047) (lf 131949449314332) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489772093574) (lf 17047404644) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389533805) (lf 7674566191972782178324) (lf 8389533805) (lf 8389533805)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 126450682527749) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 927843789497122862) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 1135039055815114852) (lf 14564335817) (lf 14564335817)) (node (lf 16040911055) (lf 114359142055956) (lf 16040911055) (lf 16040911055))) (node (node (lf 13758472331) (lf 17046093831) (lf 13758472331) (lf 13758472331)) (node (lf 8781442908838841073806) (lf 954862085102796852) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353741) (lf 1130517866014703642) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114783975) (lf 6936804522011184791584) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087250813060) (lf 138547391594596) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638307581975) (lf 139654889177142) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509781) (lf 1044959921408114758) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162391) (lf 127556100358206) (lf 3162391) (lf 3162391))) (node (node (lf 270363) (lf 102262634922012) (lf 270363) (lf 270363)) (node (lf 12685090977) (lf 139652205494356) (lf 12685090977) (lf 12685090977)) (node (lf 66527500755045) (lf 7010456380421731205134) (lf 66527500755045) (lf 66527500755045)) (lf 3178841))) (node (node (node (lf 188423) (lf 954858787440328750) (lf 188423) (lf 188423)) (node (lf 1400995) (lf 954858785225736238) (lf 1400995) (lf 1400995)) (node (lf 12249124497688531386436) (lf 1022405085738827788) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8892402629997261095088) (lf 6936723451720333836310) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435957263) (lf 113263388958796) (lf 5435957263) (lf 5435957263)) (node (lf 1450129) (lf 139650057306164) (lf 1450129) (lf 1450129)) (node (lf 14430134419) (lf 124809335013408) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 127554087092256) (lf 2072701) (lf 2072701))) (node (node (lf 3825410069) (lf 139653412872294) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399003) (lf 8855392020763685584954) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103322218701) (lf 6936642381429482881036) (lf 139103322218701) (lf 139103322218701)) (lf 3457327)) (node (node (lf 516111) (lf 138552290541596) (lf 516111) (lf 516111)) (node (lf 1613893) (lf 131955220742256) (lf 1613893) (lf 1613893)) (node (lf 1080992019110232232) (lf 96766553096206) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3424613))) (node (node (node (lf 1187973) (lf 837768495663366196) (lf 1187973) (lf 1187973)) (node (lf 12684927117) (lf 1144046258425298990) (lf 12684927117) (lf 12684927117)) (node (lf 8117504253868195217548) (lf 1022435872199081998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007267) (lf 7010483408616565243930) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 17047339015) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 14362984502) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 1022435873809694758) (lf 121510599237781) (lf 121510599237781)) (node (lf 140204511772862) (lf 8560172046994641551398) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1269787) (lf 117659421491228) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1135009369001066554) (lf 1548349) (lf 1548349)) (node (lf 123709555343520) (lf 7010510422517748121612) (lf 123709555343520) (lf 123709555343520)) (lf 3309881)) (node (node (lf 12013854883) (lf 15033204764) (lf 12013854883) (lf 12013854883)) (node (lf 954875284611965060) (lf 1035944470581657684) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1958115) (lf 6789077440436839301140) (lf 1958115) (lf 1958115)) (lf 3482023))) (node (node (node (lf 10403029131) (lf 139650056749061) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 8855274923874838855732) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416623758) (lf 15234924564) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121131093) (lf 103364428267546) (lf 8121131093) (lf 8121131093))) (node (node (lf 1220629) (lf 14362279941) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 17047404598) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 1022435875017654328) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 127555697705016) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 112155286749212) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 117661435363404) (lf 1564735) (lf 1564735)) (node (lf 65428391796839) (lf 6124985643284297842702) (lf 65428391796839) (lf 65428391796839)) (lf 3162439)) (node (node (lf 1035920284480454790) (lf 139654889177116) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416071) (lf 138552827412600) (lf 5436416071) (lf 5436416071)) (node (lf 8389501005) (lf 90169885884436) (lf 8389501005) (lf 8389501005)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p25700 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e72298c0470a613e5635c8f949f031af47c04f6d806e3db275ac2211d693dc601b8f709eaf1aec7ab41fb809207ea0fec04903f907fe02481fe8407012410143f580960fd21f9c04b07e50fc602583f087ef012c1fb43f980960fe236fc6bb0dbd1b8635d86e08db71aec36d46e38d761b8a100c04904010d7635e835c814700d405143bd8ada0ef208ec0370239046e01b811a823300dc08c40b3808a02ca05bc045016d16662b585989e9f00dc7a7412d808e04b2098c047026104be023812e816b011405a40af808a02ba058c045016104ae023812a823f00dc08f45978ad6165a2cac56b0b29164e2b5859283df00e40f743d980760f621ebc03b07ad0f7601d83dc87b700ec1ed43df80760f7a1aac6bd06a90d5e35e835686b31af41ac435b8d7a0d6a36bc6b90dad1b5635c86d48d9f1ae4367503d808a40f2803c605200d1ece02487b2a09b0e2c0ba46e58dca0042825c0cb07fe3fda824c0af010e02242f8504780aa042c38a86f8a08b37740cd8e90a08707dc2d28ee2a08317a412582490cee40fe25e84bf00553c1e2f485e7011e3e6276ccf070b023b6281ec0d308d640e281dc46907760fca81cc089016140de0228049053d40d66e782791db93fb601184351fd940ce25b84f29aa305f40c48d50a0631864817c42d08f940b600d801d02e540ae30c84930c811b2641786c90ec31fec4048761205305941a3502787022272812c5650c261a740fb8584a0470b0413750219f1a0a0a80fc683203b17ec361501b8582090413450199d92385c1758ef6a02f00d401d849f08cd40560c18c8ea027186424b847e9e7b08cc79e5011854a0a0a807cdfb1ab6060c732500d8c32125c320500b8c2a18f26abcd4f1aae060c72e4d4f82fa06246a74f599eb21d8227cc4f90ced402611983810681401e01a8039056608f413450058e9a0bba801c379061140062f286409fff1cfc3b34f519ea219627fec20719c13fce02a8ff301393ca601d8f289ff7186424b863a8dbb185c36e4ff9806a00e431e8d278bca09a268cc61b057218f23e0c7df0f81314e6938d19087a314a37dc7eb0df601527fbc48d1faf3f5c02a4fdd80aa3f740f347bf8f7e1fcc4004ff5829a01ca38fc7f70e3d1f8e3ff87e30cb11c563fc87149fe71c1437c4ff18e5e071a7f7c14f02553fb61fa84809fd7129c03947538fe61d4a7f4c68b0fcb1fcc3f286588f471fac3d1470d8fee1c327f3c7cd0ecd1c163fc87049fcb056406d80729fc70b0431e4fe181ba01ca7efc2c1075d3f7639886f89fb7147437ec0550dfa1e927ebcfd70df53f663d18fd78fd61e42399c7eb0e65248e490892300e505de069807282eb05dc00f8174858f0b1c162807289ef0acc30d82a089df13bc33084f68fa31aec31287d08ed71dac3ba87b49fab1aec34f861d0db93e1635c8f849fa705947aa4fd18eea1daa7e7c2b105393f363aa87cd8fbe1f327e5c2cf07060d027e4cf4d0ff53f1e06880b09f8b02140b946d18c021b427e1c42d08b93f0620e80729f7f1bf402a475b8fd61d6a7dec2270b7d1d7e3db875e9f63147c7d8438f8d7a0e3c3704fbb8b1e16f27dcc61b0c811f4e3e985d29f6f185c36d4fb58c360a7254fc6a10db51ff63428a9e8ddf1bbc3fe4fb38d7a09141c483589f6312dc2854faf8cc619d42784fad86aa19ac37147ab90121eaa7d5c06b00de07327d4c6170dc114c607981308a5b14b40378530897312e425d802a8a1f1af4350838b0dbd142628786690a113e9e30c85f09f4b10d4219802a9f4715ac30f83ef0d461662365c5ff0d0a1b2a3e8c38f0db91ece2b5856f03f91bd637a87d10ba51bc637887b28f5b1ffc3d64fa1886210bc0154f9f804e05ca7cec3770c12099a7cdc59d0b093e662b6856f00553e5e401878b8fbe1e2a7cac53f0c0e1b527c9c6830d853e463198f8f8ffa1ffc3ec4f778c163dda3a0ceab1c3206246b746f38de61d027c6c73d0f971fcc3e54f8b84660a0a7c4c5d30f621f7c3e94f8784660b3c1a44f858a7a1a3c3674f838f5620243fd473f8fbe1cfa310c04903f618847af4333866601543ae86fd8fae1bf22c5c3b707e50a46024858b052207f2189c0390436075c0f743098612198c18940f18092087414681fa81df03c407786769f030b541aa4f7f882611b42544f7d8cd619d42834eb9881e102c75c4eb38802102c7594f7b806e054c0394eb58b1e105c7b54eaf843a086c1334ead9d5a3ad41fe8eae9d5b100c2048eac9ef31044209845c9eef1af412085f09eeb187c21685f09ed701247b54e93842e084c7494f738092087c0394f7181da04627b7c21506613db6076815302313dae0ff802907e93da6025841700e53d9e75f862f1d753d96076830102313d8e0518f618c16099a398c7f90e613d7e10d804903ae07fa7aec28d000b012410e82008003003400280011eb701541f186f70eff1fdc3bf4f598dea1fec3644f578c4a0e3436e4f55868e195c29c4f53884201ca7a8c7e50fe61d927a7c0eb02393d3640487609e971af4120836f06b13d26304837d04d53d1e30385449e8b1ae4304868f06fa1b427a1c2d506213d063d584b107921bd43ca84cc9e7f05ac1a446d38d721b4a3b1c7ff0ec53cf616683409e771ae43684f398cf63cde2ff86c29e6b05ac1a245b98d1e1b5a1fcc3bb07f116de2db80710b71) (q (ReplayFast.packedGroup 6 0x114c256502f8c4640ba8bfc5d50bc6118a8bec60b220d0f362ce83cca2f703cc7f7517981ea0d6a7c8c5f71f2145de20186fa88ab176c2f78266888b111422a85f0a2eb08b488d517382821386072812689ab13542708676a2e303e433b516f83b607ba17dc2fb023145b610d81faa2d7042c005c00b012d45a627f812ca2cf03b408d516580fe028a8b1c08b02e5458603b80a8a2bf137c08d515d80fa0334058515b810203640515159844607ba7c8cf910d813f0601d8fc0a2af1a4c25c84f2a2ab3d4479e51538f7e15da74dc0bd01763a6a6d2c0c9017e36928a8c40b1a45453e81f850aa1431a1c850514d8cd619d428547eb88221faa0e8c1d103cd452e0aa811ea29309041ac514786e24484120866306b5451616e835aa287052c0975141819e02d289fc07f02e544f60d68daaa2771d3c178513982120bc289bc35d05ba04c289ac35706b219ac899c5e50dc5440e2fe9102a2631c2438c512f884e110a896c10909a1130607d84c1004605ca820d04106a944ae30483771e7544a61658322a24f17941ae51258c123cea891c6930ced4486304911f86fa3cea88ec61f0d460fbc2c9511b8846170288cc10913f5445e16587e4a22b0d8c79e511386de42e2888c6911e75435e1c5837121aa435c79d510f8d321f92886c0db0399442e348837b1e753cfe1c282331e7d442611e82a0a20f08f42f8510582d60d1a881c3c90af5440616a90411f010d361a68676a1ff41041ad50d38dbe1b8433590d2a1fb124487dc42d2157187c85550eb871243aa87cc38905620eaa848c687212143de34d8c34a1eb052409550f38d3a07dc8128fcd9f9a0c82878c2d506ad43be1b38abca1db0e0c5b3424b84960d62875c245215143a61b386870d89439e3b6871702152f8e33d868517c5439638087faa1c717bc13550e1829e04ba86fc38302d63a0a86ed0dd15760d845b250dd86ce0d9453f50db843e080286cc06900da073286bc5d50bba1f5286ac65b0cc61b8c869c5e506a9434603583d8a19f12dc27850cd80ce12b2865c1610685432616a830ca18f0d2c0ba50c5829604aa861c7150ded43060338536a17f0e2c85850bd8b8a1b0285dc2cd068d42e61208354a16f0b5433b448b9fae122a85ac5fb0d061b02859c087016d42c612090a8a15f092c25c50ad83d6099a855c3ef08ed42a61b68f80a14f1a7c30e86daa0f30e2483c50a58eea1e42851c59b0a261ab2850c10906ce1344361879b1009427e3618fc9068542761e484cd087e426e3c58798a0a3058482850698a7e41a284cc4b709d9425e0cc8e50a12b0e347ea5093844207ea573cae715f2408c58c509186ce1b0a847c68520a942363c287eca1170214057508981d604aa843c6ef0fdd42160799083829a04aa840c809004e0fca83fc67d0b3e1aba83ec22d0b7d41ee3a386f8a0f309141aa5077859a0d0a83ac085016d41ce0778118a0e31be43a382aca0df167c3ffc5fd0ffd41b67c186c2a0d7049c38f86eca0d3181c3675067810a3f1a832c0850161418e248842d08ed0ade15b82b500e541861c6905f8c4a1b8282ec57720b7133482cc79b0f85415e2a286cea0ab17fc36050538d423d5a828c23306ca1b0c825cfc90689412606980b4a047188c54f501b8c0e15043674ff381ba07327f6c7631e793f4e6d881a31b2d0cce10a83329f5b0afc15d80729f0f1de43d74f6587e63d8e013812a9a9f03cc09542af8df21d1c15748098a12141c25f812a8fff0f242bb47f984660d223fbc22b0b7d1fce31186da8fe3034405a44798bc611e23f5c3b707e91fa6021904a8fcf00b47f947e1808a41223efc01b1fd91f762138fd28faf00d47b147d58d763eb23e9c18b1a9d1f1e30290228f7b181480d47b987023e1a3dbc1531ec9161e2b285868aef158c2bb410b805e042a2c1c5650b05079e01881e6879b00cc1e643cb80660f2a1e7c033079d026e016809a812f00b404b4099805a026204ec02d0139049e01f8126821f00bc08740a9807a02a20fcc04103f10446017811087a300cc1e841e9806207a2086c02f02190f9602183e487c7010c1f143e780860f9a2c2c5650b091ea63ff87bc8e03202438043b590120ed23c2c8090f8d1bae3eb86ea8efb1f5c3be47358fae1cd2384c7d70e111e0e3eb87848dd31fac374477b8fd61dea390c7eb0e411c5e3f587168eeb1fac3c147578eea1d5a3a8c7750ea11cae3ba872a8f371ee43cd478d8f721e32394c7b90e511e5e3ef87d28f271f7c3ee47878fe61fc23a7c7f30e9d1de63f987968ee71dcc3d447778ee61e4a3b8c7730f0d1d2e3db87708e8f1edc3a346ff8ff21bfa373c7f90dcd1d263fc877884771fdc11d46e58fee1b9232cc7e90cb11ce63f386588e031f8432c45d38faa174a1dac77707690b4e3a582d28dff1d24169423b8e7208ea02ac70100a91be637f80548def1be402a46ed8dee0152008c6ed00211bae37580108dd31ba400846e78dce0042827c3c90bfa1a24221809104da07842bd4f9b8c1e15947cd45798ac615e22bdc5630af540ee025903aa073011481c4fef808e3fba36ec6bb0db93f1e0228fc6a063124c818502b8c0640aa80bc603202d13de11e84f69f531aec7d446d18d721b427dbc6bb1f6d0e3e312838e953f1aec54f4291843a0a42310c21b0c4116e635c85b88b17012c2c54f9d8482) (ReplayFast.packedGroup 6 0x28a632cc9719260bac63449f7808600fc64449f18cce19c428549eb8ad6252e4f8859f13d524362e88538920715bc47cc22703dd23c62fe83c920b90b0e161864091cf15b426d83da901b2034407807290f3112c436c41907b1219615e822d0c790f3e01b83ce901715ac38ec9ed13ee16744f946fd82a6047a2c8c0d92301141683d82aa89d70c4c14e44bb844a07ba1e7c0ed00fe3e62182c4df2295013601f804d1b2d0be637e851883bf4294244414d8f061e92026c04d008236e48c98dc518c631940218dd5029a16440ef91a50b1e37741898db505f23764355887921260bac08c8d8685f301046dc8c6318ca010c6ea814d0b22077c8d2916883bf010c6ea80411b7205342c78ddd0b2201341828c6518c6198c8c983131b8a36d417c8dd909aa13946e9886d1b0d05360208db9008637546328c63029a07fc01281df079e140c7b5812c879f010c6ea80411b7205340ff802522d237647af8db5009a0c148c98dc505f2377420b85bc85f323c43558dd310f213ac1758d86829b01046dc8f5f1b6a010c6ea807100da05346ec84ff07ea009c096414d808236e410f8dc504423774036804d0d5621e41758d87009f03ac08c404d808637546318c65060a01343498505234a04ac0208db918c631940218dd5060a1a4c026850303be13fc036894b03fd01360208db90086375402682f9029a053c7b58dc51bb2163c3558ddc809b0c1416f84c3000e013417c8117009e361c3d08715021d0be617c83050d2601046dc80431baa319463191f8809f0c14261804d009e053c28e8dd885f30be40218dd5082a104403783050d2613cc25b84bb02590be603783050d26010c6ea8c6518c603ac1e78dc505f247d21e7c3050086375420a807100de01ac349880a860b010c6ea83cf060a1df46e94305860a361c0218dd511ce13fc6ec80411b72132438e8865062636d417591931b891c762648007009a013c16f810f060f1c743b98518860b0f3c0218dd511ce13fc6ec88f9008236e47a78307060a36d46e2877d1ba623c46ee82211f7523c6355857512351df61db83da879f010c6ea88e709fe37640208db900e20fac20b841308223d7c0ff8ddd1ba636d40128575079e13246c391950abe24321e7c009009a013c28c83cf0efa1e92473c8e700de04ba473d1fd1bb2010c6ea80411b723ad46ee88e7025a05346e286ab1205239e47c802701d6361c8ff83db1ba6132447888e70d5615d46e283031b6947fe0208db92326371435588f109920f6c6e951fd808637540a791fb882a14ca436c2eb0aea21b247cc0411b72010c6ea8c6518c623e40a784ff082a47e60968027234a16441fa51f7a34a04aa405c0411b72010c6ea8c6518c6202c0ff802503be47d6281812c901737640208db9008637540238c6518c6163c2c88ddd234a1aac096880b07d601ca281c5030a0a19da47cc0411b72010c6ea8c6518c623e428185050cee46940ef894b03fe01b4095494b808637546318c650a0a46946ec80411b72163c8538ddd12961aac8418dc491f301046dc80431baa23e42c88c6318ca469409848f9808236e40218dd50fd6374c7af8eb51b6a37742ba88f89ed701bc0368f6aa3e7087c0ff51f181d605240965093829205346c382eb1b89406e347901a84930b6c12483548b2716648498592a36b19f48da51ef819e422a8f6c38b1f5147ae1e491cea15710b424990aaa2031a8c88051e9804a07ba8f3c56b0d46448a8f2c4f308b213c28f1c60122230dd48885123896e448a322c2c70c8719142ea8642a3c3180c24f863aa3bf3e0c29c51c7a38e257a8eec6c1210e1ab28edc6a10dbd474e2c186ad07c2144c28351c792da1a8436f838b12d946c61f7911d12c614442cc8fef04423fc601281fa9eeb053409749698f0a1fea4b3c8030f2618c24b1c3ef0d46141a4aec6fb1fe125662d486ac8b731a3c79d45418a8216e24a9c56b1ee91d0e06182ab012e1c143a14739a3621ab2366c6cd12ae435c4b646cda3b244843488953059a258c347895d06fa3e544ac83c90bfa25a48e98563238e1b3425884270e021eec2bb85a90e72259a8ecc37d0c121b528ebc6af12cb1e1c3ed47398b36471c2b185fd0792167c39c89650f16185421f84830c75475630b8a9ea3a71a644b290a712d947463e087b0a39f15dc21f91cd8f1a1f0a8e5c2cb0e0147263048f84a38f25a433e8962a38b181c88551c38d1e1b4a8e0c26704da0afc05150af8cea465c857835a9f8712447e151bf8cd60c2a8dec5f70d8d46ee16a8f430616054c08d51b98f521f628dbc5a90af246c435751b58b5215da8d9c67b0d0e28228d8c7a90fdd46be2fb86c0a35b1a1c1b186c2a2031af48804757a04a07dc3e787570649453e06e8555039904a6012801f0252453a8d5c0ef232946a617581e6a34f04b48d2c0f701ea19da8d1c07d019a028c8ae80af22fb10b4313917ca343137c8ca5169829e45a28cfc4c9233b0394087519b8baa178c230446788ce176c22f519988b611242f8519785b609241ad471b82160cc43af871aa32b054408d5193829a087c19d444d889a0f622c6c58d09fa0fd28c8c0c1005a00fc07286f70e2a46328c7c025004205e28c6c1890219462e382809aa313039c0be810c88ff153c320447988f211fa8c3c5bf00da14d28c2c0df0959460e0338534a303))) (q (q (ReplayFast.packedGroup 6 0x46d48dcd1b90c6547468e8857aa5f3175497bc5e308b90ee61dc83dca5eb106c1ed52f38d1217d42d484b10792109c2bb91d10a713e7e0118f9ea5e301543bb8488a5df0b2c3ee5065853a0a6c3139064a5db169460e52eb896214e2974c5930bc60ef288cd11915794b9e7be908d9fde14423f1c6990c1e16942c2908d0d5d1f7625887e28ba7109c2e987971fa21ec43ee52e58d22448236bc53f0dad4b8e20b85c0a5c30b048dfc6050c811d5611982cf03ee0c84141873f0ea942b632d91be847f08fc85652df87062bc296ec2451f014b6e043835a9eeb3dd4097814906194b660f092d78bf61a0c2bc4fcb8d863f247e552d58c0a4b4e1208266a5934b248cb502183ee408495f52d1845a17027e6c1f71f9a4b3e2cf9024a59b08f430285f0a5971a2c2d492a0a59300840128172a58f18445f252c58daa1b4c2ea865b0dc52dde2fe85f516ed4b0e89092c18cb63eda8ebd1d70c6548862fa859d24424afa7f5c4a51fd544568d68fc922294afe2ce9024a57b0b34955c3612195485e2d49216a5430cac34d86ae800f04f400350ff8d7a43fa820c6bd20814a663319112a407175c90140038086000a38dc13f0e35464620792a0825301840944137826e464287ac0eb21e9461e21191868eaf1a743ab451d881e1472912c13f25313f860238fe0a30708a48c151a9827e489204dc0c3013521963028864a31b04f48c6514f82a2453a8cfc13b233d43e610891a8a0ff0dbc87c45678d3241fa1dac567076949ee11392aa889b1084226446d882e11b2920c159248110c6218927aa2af04548ab5233844a48ca7a9c2271ea549861169260a57710741ec525f8442497a0e8c20703a146d62fa91b4a38f03d47f7458d884616328b0c0b922c13a6e05f8e9a9b4b032c6d247b7806e1eda4abd1c712ad4aa606692a8a57305448b3404d807a01323bec4110ef9239e20d88e68a83181c2a0503b882640ea310c1d70c41162e208858aa5270b64949430782820c1a3eac38b0fa94ade3b58346a56b114c32052b3884614da958c22b0b814abe20580cb0dd94ab620f85328daf181c36b52ab883a16f2954c07d22ba4a9e31380ae829b0f8c0a68518a54b00fc09d86faa547176c23e52a184324a7e0a386fa8a3b051c355851ca53b0344845529b8bca17bc240529985d6044294bc0d908a6459294ac5d50bca099a69cc22b1a71162606e84ac88db162423683f2a5270b5c015516d83ae45b2948c619085a180c2f8528f99260bc2946c5ff084e10fa7f0c14b1fc11b7635086dca16f1af485b528b81a21f82944d09105964392943c41307e54a1635d86250db6199c2f85183844a0e7c13242a380d6460a14dc2a30bca0a6a142c611050928d631186250c3a28d2941c5650c1e1bd2940c60b08b9117e3be845ea4ff15b41ed527d819e419293dc09f0486023a93ccfbf0f4a146a8b8c0fb22e149de03b80b9013149d612885f0a4e711140515271806610147df526f882a01ca936c0cf247549ae021895ca4d3104c23783f0a3fb03648fe52678aa2056429b426f88464992132c2650bba09ba8abc01f003a00540129156a4cb0564915526383121cb60e3916b0e5949860ad833aa4bf163c0ff525d81aa496e22c80a2a4b3056c92bc4230a65495606a80a287af0edc20883d6a4a701e404c52298d4248a2928c3ff07c5493e1168072a49b102437b524b882a0fc2924c72d038d491e03e80cd014549161138f68825b03ac09652438c461b82920c41f0aaa14d291fc07f0fad48f60768782a2ef010c8bb523b802a007403952398026006c039523781de046a17bc30305ee19da8b5c70522d548d61dc83d8a4670bdc0f75189845a16f2041c13d2311020604080830be1001e01781c70e5a1cbc38a86fb000e0432918c41d07b5484e017921285871814161522f8a7a470a916c4b70a2148ae01a80d500e511ae23584710be11d261fe83b107c60f2c3a48780a453188c371520f88f210b423b917f0c4e483a913c67b0d8511d623984750be1489607382eb0215457e036806f0b1e16fa7a9c41d0b811be602086f90ebe0cc2183c30702191e0e0aa915e80071e0c7df800307c534e606f8f528fa71f4c69c81811a7d488e34881eea23f182432f911ea44315e490fc7a90f9148766668ccb19ee0bb46384c5d8176317290dc62f1975486626f9200a42f16945ea4ffd85d204fc0854cc999923ff46685215828a04f463d52139f7e1c640865211819a483e03e80aea41b33dc0c68c46a41700e401a826ca40717a4339856f0cbe09ac13383cf2405482603c8096a40f15bc8ac520582aa137c29b5203861a07ba900c14901d6046a666cccd18e60b9c6364ccd85d20bac66651ff81a601f48fec45301453326109820d199147e606080c9189527864f089e2a3eb1bec37b870722d71c548b5519389ce11641ee51818036015c0515169860212ea852c65f1e75424e75781fe92cb25943194cf1a12633c41048ce0a127085c1068cd2a0bb1e5c3b383469017202c6984c6184f23182405c56b10153eee0a8811e9f330d0c0c98f6b8e521da25efcbd90b3a2f7a4f5c0ed0239202e40589eb13d316942d489e8956f2acc2cf8ab69e9f3dc402c83ce809f052402744bb8ade12ea4f0c56b13c2167c4ef4eb59d6a30142d48c0c9d6b167c2d28c0699273d343a64c89803e) (ReplayFast.packedGroup 6 0x4b241c4913920de180c16092d525c2281c31e81ed192710845a2c56b0b79281e30186bd04820b049a392e092c30dd433f837f0d36324c1c684c3222e25844ef8a07165e408c5a249df86f6277a503c2cf0d360dd41bf867f140e43a4195810906c24a3c79e49df8d22442c7a386d292c326644ef8961059e4d5c79f511786ea19fc1bf869b02ea130c2a39117236b058c7475117933212c44864c9396b2279c16784b102ca445c971932a960719fc5814a23982e304485a88030f824c4c3058b86940f0dd41bf867f1446281c1678c92a27746d43f251398c322eca883c161213d43a61678a070962059498587b899270cac1b0810919260bc2872d2010a1542f6084836105e141be5c38a4f20de303c85e8bf2a0df4b3c90f906ea17b18545d98c0d8d464d6a486c2cf02d64e04971890c980f03d40984af38c0a18f23d6cf590681173e33f83c90e710dd62e7837515e5173e58483758b9e0dbc1ba90d30b9d1b762ea917f08ca106425543758b9e1b741ba8aaf1e964d4c0af8c1105961a6c33f87ad0fde4b2c6054beb85aa0c4407691ba8f5b1eb425885390b9a1f721bac5cf06ea1b762e790b10db92e162b190e521692c0e19582cb06ce44e2551c15703991b7633f8c1713ce2abc19582cb21d204241b3913b1001173e26190bd0dba2a8c5848fd516061a644c285cf14de0dec8858f4725892a8e6068beb181a12c436e82cf0d364df485e867f0ac61c043dd8c071faa2e14303910b13a6173c5514b85970a4c4c5bd4c0789620b3c33f869b0ac61f943d78765180d303660691db1815303625886dd059e1a6c85e867f0ac61f943b287af23b6301e25886b913ce05943dc85391766293c2128627220d2e166038b8520de30329bed0bd26a71804885837d05820eac1d3815706762196112929510c94bbe0fb87650ea60c82928c37d07552d46084870127091b7685e867f15921a6c5ac8fd516a21b745a985a5168a3f545a885650d423d5c3718a230baa409488587c925de4df236ecb590dba2d12888c77f24a142f688890bd26a62bce570922915e54d4e9a98383222142f6584867f0d36305c9c384b1059e20043fd87e50f56173485e92eaa70f4dac4f3511196b23ea45ac8ac9270e44429c5c5a527131ee47f39024a6a7130c9a9532b82ca24364868348a22312c433f8b5716a617dc3608801221e44428dac67f0b524caa39cc5a90e7246d29c3c67f059e2d5c5a985f70d8220043c39387263a44429c3c67f059e2d4c2fb86c110061f3418a932322233f545a8437586ea3e042ee9110a70b1d34178506f8cfe41ba7c6cf8d05114e0e0fb9322a7030e0c167816b222d4dfe2d28582a6fb29f486b8aaea6f70b0481553798ad616dc69853779c2e27ac73f537580fe49527dcc2b91f713dae7b5819685c315e417086aea6e7180436a4f51a51611ea79ac16b1e6a1da47e886f1100e1b0c2e292ea8b9f12c4084867f059a05941b085cf0a7217442e68f51068d4dc62f2826aa6df20043bc84cea14744748518962a6db181413550bd82ca279a602c7ad0dde42f497546598b5230122e7c2cd0cfe1ebc3da86f10ef21d3c7e884cf05e20d1c35485cf0cb14dae1b286c4a20b3d348825369870a44529b3c0cf01614d961528454a6c73c3478986ab1ded4d863508676a6bf106423b535d807200dc188459387de1a8c30f8592a6b70fbc2c953598cd61b8a9abc4b10ac63d429aac3c912c94d4e2a38f1ca6a3372c0d48ea6a69f3c3478284c91c2d4b3630d92cca69b106c29b44bd8a16142425e83f2a6973af471281891aed324e64992bca693372c0dd8e4ca063124c8185347888a09aa9a2c493268710b4230534182d64c0a6a5c18f1a95472e34d91caa20f182488f91068c9b05ac326533f82d64bca99ec6a10a0d416e33f83c920b64c4a99dc0cf0fc1443e2b2910ea6731de434285630ffe0f243f286a7099940fe12b8308a06310b430c860308ee40c43be8461013e028405740fd809640fc28180fc92cb1fec3d59303096220043bc88030f1625948975337881e49e299ac1650a714cce03784a8a6630424440532f827e133a996c041007a0a1a995c6ad098a46d2994cf4d0f5612c40b28344a64f012402585989867183c6195325884e1102991c60f0b4a1a642c2532181ce042a98fc02f0066134298ec5a50d321aba98dc0671911416682c857a8c5b0f243448563084e17e43e0878b0f2e1ffc316843ea39b473489753198f564c0a98bc7ad0ec60d1629c85d106894c562e88346a6270f248da531182ca4c0a987c06f00da170295bd2b726054c363d58538a617445c971c7650a7217343f24da78b2a4b8c2cc49658306134232ac5f50b522594965464d8962184411985f92606369c3268655222d4c2630e869f0b29445e3d787b50fca3f442e783489b4f109c6d34f89807200d41324e6d8a2e4bc20bdc02302f538ce248842d08c505ee013817a9c071a6c88b4da79f124c0a6b1ce031cda060c6b14d91834a06a46c84d8f9b1e38cc0dd8da69b1f06940d48d8e9cb7061472d530784820b54982c37306b51f8e0fb87e2986716943194c29848a0d6260fcc33183e167c6144c2d8b5230b28e8c68907924744981c4b125fd413e3e0878b209d46de2fa91b6a603062c0c68d42a5ff109c29c52fd8102028a8e0d1c100fe09b297dc5f50b52)) (q (ReplayFast.packedGroup 6 0x71685381c497b34e1c56b41c58d262de44e386610cb62dcc1a98b8317b22f6a0cac1c5012a06528f0d1110661477698987bf8f7e423a5ecc6270cc2196c993896307de447429285270b322f641108015247617047f580ab08f1473630c8476a363197c32e917ca22316bc10892d6a15318548f043ed87da11da851c6ef2169414622a9280938f414460a89c70c0a0b048068bc6a11b05d48b2824104d53e1e2a5855692cb0f242fd912f12ca1b0c0c3818f26063e1c7c15051a582271a7e5c60505820de496c4f8389620f242684e818c0a4a543204c05879247348814bd98cc2196c8468506938f3e0c5ec89c7060617ec33c865b1eae28e4740837f0716301459b4e819f06196c4e38f5714722efc18186e31faa17942db8bb92152167459b816b070a05d47404f8397ae271a602d05113792f664e38691178a2f5e32d87f281bf037c25449c78d221a4c5f38c39138e2e445eb8428938f271c5b490eb14c619e4181869317ce1a4461c8c15186a2c744fe8163180a1f2495f8c2f178e43f46004bd782c627f24e3c6911872271c61a867906061a4461c85f50d861fec7a68b1d219627f25afc59d271d271e1b289fc86070c0c5878303184a0c0c4e38f4714a9271e18186610cb609c44e3869d184a30645fa861d23622ed24e3c303138e2d743498bd90cf24e124e3c3030cb6271c85485e50dc630924e3c38b18490c0e349830317ba435434983031f0628fc59e823315de4b045eb8b5f0bee19e47e58365138d3e0e349830317ba3d1e32d8f56976f19e433090a286070c0c8538bb69b4f105c11385c0976f2edc1a94bdb8c3e46c25dbc30317b62edc87e8bf697b72d7c5ed815f08522e22606d16d03da369a5edd3cd06da43ac181866306b617949e6919717ee30345db4429a6063e0c84742738c261a642b284b10bee16944b48c230d823e4402081f50a2e200c40082730f9a1e4c3cb87790f0e160c3188429263e44447a34b0b82be4c1a181cb0b0cf22d7c60e91dd17b62c4c0fb896918420db413892c917ee080c1b686910d26198432d930704821814160826704d60c0c03f83af02e603cc77085470aa2142a5edd3cd1617196c36d86170cb61fcc8ee8b5f0cf242fc5ed8b0b12d207dc5715133871644cc85453cf86da0d5a8eed1dd14ae28549c38a2521ab0e2c1b690d4a3bb4f3c8ee865b0c4a1b8a9e7d0eb071a4f328eed0eb27992c2e58593871665309e9c38b5a98471a642fb85a523b92f6e5ad9387161925a62fb932312d21b025afc691184e1a445ed90bf16bd2f6e348869317b6308c9c38b10a79b2c4c9c38b60a42f184451e4bdfa42e2f7a9e5c5a50b3a308a9e4c62308ed4f1e23b924f882a0fd25b1c2c126d92cce5998b62968f10849274b339666408c5a353c582ea46d29e1c3c91c394f060ac8073082a107c23c53bf9666408c5b153bd9dde38142648eeaa77705447b8435d85ba0d729dcc4fd08f14ede3ff83c923994ed6216849308b90536200814ca767166c9d8d2d70f7e42d2874d0e904d54e9630193a4a75f109c3cb48658f164a3215ec2bd10c904a602c8128a2071a2488153458c064d123ffc6890ffd4eb6211907ca467180488541db83b648ca944c68725111be601886f8a7430cdc9d052c585624b129d5c59f18414e0e7ac90ca9fcf40247f39382a5df0b3c9779008a753175454f52d9875e190419b92d8a74f1b7c370865b0baa3cea9d2c49f0c814e8e20d8532a743089c184539180de4e429cfc49f273b185c970539b84460eba9ccc69120d12ace2d2859f1565426e84d844286930e0c1a45397859e0e0c0cc8348a72b0d941c19106a7271b947a350c180d643029c8c0670951432e167838321954e3e3078630a71b0df47ca53878d3619fc9c2c4b112193e360fb8f8d259d4e0685a8969259d4df635d86a10cee14447be814f23ed4dae241855e921b0e0c4865009859e40221a0c233068144e63519138a5c70edc1ec44ed8d2613b427883d525c54d6e0eb88f8a6af0b049a9c60520194d1e2f18464a5431a0495049598cfa2562995c4970ab94c2e20d84f4a5ef180c24f842308364bdc8f052e3822e01ca96cc3391fd54abe30282c104ca4a5495752c5847a099a957c26722b64b82837c49f20dd4a3e28586a30b15487e2c584f2a37712dc28f8962a277059497f513987de1442894c23d053d445e825815b0ab5282e1b08a0aa1d3491c14f50e580d2019c19d506f8c063ee2825c55b255a15721f5c6a307d6141a126c24d04b217c27b0c1871ab53d1e3198631255e1ab2537c3af01e20ea23a2c49f0c85186e30d92e08ad31d1415542d18ad20b443804a4f8bda0a824efc2411ec12616872830886eb1a8c285435386a60df41ba435386a60dd4261898513be29bc0848b0921ae2b240b2836126ed0dd61a98375149e0e2c564838d142608cc583837f0cfe3cf64c28c0f86ca4dac0b0904a949f0d4c5844a23865644a2503c163260525863c3867f0ac644ea1a9c69b06ea0dfc261896107160e24527835306e24b244ef8c0b155e0cac1658fcd17e6303c2c98bb286a70dd44b0838b182e130c2a389e702c612c41c48a4f0d3619fc60585630bf64a24557836d140e30445118e8f216a16a4308835310063e443e082a525b2099a503c37512c20e2c25889e70cfe305c60585fb0d36158c9448aaf06da) (ReplayFast.packedGroup 6 0x16a47c885fb0d364e1c16888ab078510ae34889c702ce03a40fc4315a0462baa0e2c191038a059c04d89c70cb60c545228af90fa20ece9c38b48862b026c32d90231eae28da0fcc1f915f90b4e58b938716c907160e281670136271c348865b1eae286c9c390d5145507e69c38b4c838b026c32d89c702ce1fcc18190b5100212c433c86db0f0e189451a8a11221e25a418a856683234b0404d416986ca1eb20b3c65b01361fcc34980e91656059c0b58379165605d44d883651cfd059e34886930136196c3f98b9c81d3435404dc09b0d262bc4349809b02ce2de40b480e9148641bc5e940e9938e0c0c349869101362fa4074816716f227440b48191203e200c3e092d703c21fec7a687cd0cbe40249678b4317c20db430a845483230d7c1b28b430582064496a416981361a4c3488be9060605a485187d882d3026c34989d10d222fa40b48365168643ac52192c70482059c5bc860b06be2f9418185fb01d218cc1528267032307849d841698d26026c578809b0d260c0c074869117d2407c40187c125ae07842fd86790aee1fec7a688010f0e1e4c5f289d102ce2de447b88f3138e158c32f869b0d5e44440c88b4321d60db452192c702d24d9431941918f0e1a6c357832f02ca0b3c1a387e50b9608e411b84b507664e4a0b4cbe5258e40243198b4306f23ddc152929482cf1a4c348809b17d219e40b381690fdd059e349809b17a20c0c349869101362fa42fd80e9138e0b7c33c816717c21a642b386ad028e42d440187c10aee0f1428c87a70ebe47840c893811485064618186930d22026c5f485fb0cf207120b3c167032107168758b4313a2070e167939483231a4c04d8b9e82d31bbc82a41678d26026c4e38bb70d362bc204dc69102ce271c04d8c030a2e1454289830303f230dc2fa894d12a203a433c86610cb62f244b1850718620f8434c860f0b061f243e587cd0f521f6c3fa93130af218cc31885670422032c978409ba79a059c34884b1129a25440fc8c3701d2271c18182df0cf227fc82d8b93179205a404d87f512b2300c34c90fd1861026e2fa85630f8215dc2bc83c7013505a63078c3121fa300a04dc79302c612c43198631041e032c24487910f1e1ccc37d870505a6070c0838797099e10ac3ce809b0e5606420b3c303216a271c0e2869b02ce05a2169c20f03a7074c0f342078f2212220eac517265e1ada0e2c167038a0c0c2fd80e90cf2200c3e08577078e4b5c01889c710021e1c3c985af0d5a1abc1a9851722220b4c0ea8f910c62032c24482070f22242437d42078912081c3c890fd127a1bea1e1c631019600c47ee42078912237c7eb41d585a6059c4008787040e0752169c9c710021e1c0b381f917fa30ac5db8bc2840f271c9c38611040e0b4c5db92d921d6291a169cb3321d62972103d21721d62cea0eac167138e05a61a981c515da2bfc87e8b1482cf071418185fb01d219e440187c10aee0f0c96b8031138e20043c387fb0f561f340fc82df0d32159c3568353098a2e140ea82070b9218343078945178610b424884770a720f840b4816b02ce161c375831505a5081e33c8303138e20043c380e910061f042fd86990aee1ab42628b850a2e144c2b383c70f261f340fc86610cb616142c1831507c2081c318850717f9081e4e3869901d2200c3e6858510021e1c33c83030f82159c88892d705be1be40658f911631071618185fb01d219e440187c10aee0f1c96b88010f0e1e4c3e685af03f2271c16f8b8f038a2e3434c860f1f36159c35689610c6618c418a82070a2e032c37c41f988c2117407489c706060b7c33c86610cb642d440188010ff61f043e687870f561ffc96b81c517062e3425886990ace443c356911103aa144c28383e10b06161c2e48613062a07e429c873702d6059c37f446188ba03a4181869117261ffc3dd87ab2606058c4ff445da11e17bc30180e9138e0c0c33c89850cba0d4c24f8f510f7e0efc22e902b08c13d463488bc88f7f17ec8a990b48cbb261484785ef0bca46c424986030d26197c32e87bf0c821df47a849858d2626148d89030930b03a44e383030d222f2485a880310021f043c392d703c22eac4c2869b15d926164e386930cf2198432d86ad0d5e144c1938984a11f180c07489c7060619e433186610cbe197432d929106f2423c85a880310021fec3e687870f562eac85492eb084a17242f88615177a474e34c91d2a153057c0b5835b1675423e348865f0cba4a445e4504786da05d2815c5e50c06096c95a47bfa68a096c81545af8f7e1ffa074c303215219e434989c7257e16bc0e282df01d2166c214cb9f223a2f42074c5fb09620f248478429100620049aa87c10f161de499c928d225e3e0c26680e9018a01e40a0810b0e321c2404b45af8b5e167c2d682df171a24f449c8be1079212c42fd908f0852200c40093550f821e2c3bc9339251a44bc7c184cd01d203140a09046a15342a49e84455858211547bb53d18d262f4c9e6c353138d4e3e39f8f8aa153166c9c790a9271e271c18185a90d2619745f2860b16324e1c5b3824112a62f0a9c7c303138e167c5de8303138e167c2d4937b18554e1658c938716cd4b665a7938715fd4afe4e386930d222fa41a98691138e0c0c2d48c370b3e30c495f861525c14afe34889c7060616a461b9227892e2f22843d087244d)))) (q (q (ReplayFast.packedGroup 6 0xf3c506848f190e29746738215150a15a47b58cf7141a2974673821521ea31cc09f888310fe1d6c38b85a10df60cd468483fb270e2d14087806d01c604aa52ecab505722b947e78abc8b4321fc55a85a10df5123e1e78f6b19ee19cc2b5856f0cbe00fc18d813919ae07fc10182971eba3d7c102822118b6339c1858d09017a21fc55a8b850b4241c21e7cf6b0ad615bc16f83cf19ae07fc10182971ebe01b462d921d2112321c0d68f7119310f3e7b58cf706560b7c2b7831b190e0f3c095806d029207bc66643cf81e632640b58b688227044c0b48673079e123c83c893b90b62b04542836512f5216e42d836706c22daa42dc9ff06c6268a247ca65141a0d9c4b64113868205a47b586730cbe0c2c42d856b0cbe3dac339830b1ebe078418681c50bbe17a42eb856f0ada447c0f6893b04d6480c1ad8a5d053e3f8c03e80cd016200ac87a81132476123c60e8b9d02d6268a5cecb9d02c22daa60ecc9519020c6c64b4b9d8bbe175c1b28b61173a2d9c9d9863e973b2d842ce93b094bb2994516836512d924ee88f856b054a0ac41608a5714ca297c7eb85fb173a24ea42dc56b1ebe177c2f4804510b60ac414f493ba3724b5a1a0c56b079e30c40b48a5d068224ea49fd0f5202924ee2b58f6b19ee19cc83c8b33127624fc2ef85e90bae15bc2b682b104ce09ac7af8cd7053e0c6c03e8c8700561bf6079816b19310d062b5867320f20d0459943cf8bae42920b4c56b0ade09c41018ce3079e05a40fb836f0ad609c437e8f6b0bd219cc2eb865f1e760ebc1ad8c3123de27d460e8ce704f2316a60ecf6b0ce615ac32f836715720c2c0f69202879f05a41388f6b0bd219cc2b58fdd0dfa07dc60e839307360d6c4fa83cf187a30ba1e7ccf7196a062c90683cf18e130f62b589f50ce617a41ad8f6b0cbe0c6c1958ab9219243d41e78c87190a063461e4fdd8ad615bc7ff416982d215ac2b7827104063f746715015990e0c6c66b4c1d8ce6444a1a0c36513e905a62b58271202a30bc0fb8c1d0cfa08cc16785d70cbe0d0479d8c310bf605a44fa43418ad640541388c2f03ee0b3c1af83411fa2201c1af856b183a19f488f901d186140562b5856f04e23ffe1018ce29fbb2ccc0fb8a2c9eff338c7bf8d129faf15ac52e8a5f0b3a295a7b5cf6b1fba3f5a617cc2f163a07dc5314fe38bbe17a42eb82b121d13f767b585d70bbe3f8a7ebcb4d1a613f3e2ce8d089f87175c2b6865f1f0a41a41ee4f939f2632e25a6cb4d0ad60a1c9d58c2a9f373e6c207840d1a413e6e8a88d2890f315b443c45819a46160466e4f939962160466148a18ad615bc8f946fd914224fc0fb885a85ff0bfc37e4f7f84ee33ca7b5c56b0b6e08b464985df25c13d4656d8b7917224e1c5944eaf82ea3192611cc23031205fc6344da784562d12630d1e507b130d684386ae984740546354c158ad615bc16282b903f9304e6678cf905d631d2604c5df0bae18f25fcc379075d2fbe22783d897af15ac2b684ff07e92efe2718b50976f14ec1ec4bb197c2167c5f34b858ad62e125cec6110c1e29725c2cab50b3a2ae25b2c2210f652d5603580690b752d362b58b4c96a3106c93f4b4d969a16a42ce8c2e969b15ac9768c24962f330c90d8cb2960b179c33885d70ada197c20c841b08c613c41ee4af98b3e4de2572c56b0b6d28de6308ce0946b4304255c41f095525664ac827294374cc441749e3a2322f924e3c9fd157e04245f3498593fa27bc2cf89f492c32b044ff810917d125661a98bd2928b107c7f5853682ef107c0bb493d86a609ca46fc091032d23662ea92a2915b17fc33d85a512ce4152288c65b0cc21442455c49108f1229645680450096229423c85550a9e011c3facddb1caa068475e47db8cf6308a3eccd731d12060c70f47d58c3a1a7c99347d1a08a3afa3e5c415083e11da3d3c36708a91e7601c92448a23011c02585108f2f236446b802a8ebf17ec61047378cd64b9a395c2b104d11bfe3058fc28df3028c302808088d3104c7bf84a908d217c2349c04b24dd1a4687283a48cbb0b549e7462586f648ba2e5c371245d172607c8172850f30d45df902317f10a0614385cb05010a0e30982828b2b12c43468b50849702bc845824a8b0f1fec3d592fe8b0b0b340848f6b068d160e34e92ee84e709cc60a456786c2059485d4273976209cc609851797ae4482139c9e304e62d541b28c090bf61a0c36187fb1e9a432c58244619fa2201c363445d8bfe4c9222ac5f70d8510ae2fe8f9285070e0480481f71ffe0a0a168c23d05a10f0e04d916d03f6087c18543b38d1a042417a4315823a27ac8a243038c2e1f52169c5ff21210b463128fce84e730541c58bb124522fba100c07f0055071604d8039006e0c3a0c8c09b05aa4d7488041678b32369c2ca40e9871648a204dc0e9038a09c40b3809b138e0c0c348865b23aa44cc36d90a70baa17942db819105a60c542d49387166607dc77183791d5e08020c8c09b01d2429c32d87f3226647540e28167138e0c0c33c819105a24e1c1398ae485a30c0c4e38167038a03a404d91d50cb644cc85381910cf209cc9df419195ce4e1c9c08b3281d306440b389c701d20b441d98af885a3271c0b383030856071404d82df0cf2196c3f986110b5212c485a87bf1f22200c40087fb078e0a9c3e087930ef21e1c96b81d515be) (q (ReplayFast.packedGroup 6 0x80c637416982d22efc1eac41913e215b41ec893f01ba21e42eb8ba51c6626ca12fc1330ada10641ec893f01ba21e42eb8d4f02d22efc5d28e330b4505a62b5856f18de319c0fe821f027231c2054c3e1083a02a405c80bd04be24fc5728c44815315b420e83d908720f84054870724ee05a412fc56d083a0f6405285df0bce11ec625845907aa2054915822b0442097c676827919b90ab649f8c50815315b420e83d907c2029431c8b2d015201dc12f816990f203745b28ba4815302941f08b2d0c7215b420e83d9087200f405487110e1e1d1c382809904be24fc6228ba90c560ab40b4820918852ea638b856d2462130c20e856b0b7641f41028227188e31040189225174230ec5df8c4c974b0f540e64b658ad6127c2db425f8ada10741ec85df0bce17a423d8c4b08b220541ea895b04be48aa596c41d1b4d18e620e827116ca18e466e82791b4e33b231cc27116ca107449f8ae50c7200b4621827918892b962b58b2c8c7318e406e827116ca00f4669827b19b20e6466a82151742337c2aa8a5c8c7303742b6841d07b200f413c827f15ca127c31c8ce9174a0e646724ba584162e8452e8cee9743100494f4b178ad615b465d841910f224fc93f83d9187e10e401680770172026438387030e1a02a41388b1716ca32c413c8cb3165b18e43fb4b178eea00f46618403162e32f45df8c6b165a32d409f82190df52cb64508cc308060f847c983e6962f100c01e86710cbe144c8c884f1196a45a46578213254a43d464244ed8bce0f842ef80a5090611ec1008d171a5a199c33888e709d9168e333867109db141c4d9448b8ce215b432f83dd07b2106c27842ff8b3a18ec4dd425f84420a7a100cd17040213b464782ff197e24fc65d80bf007a15b44739193197a168c6358eb90282330c0178185196e097c12d8cb31d262c5c15742ff991e00f405285df0bce15b461f802d184602e40c38bbf197e32dc65e88791742139c17f8eb3197611ec1ee9231196a10e466181470d56122a276c0a51a2e13b46968b2d174321e45cec5df0bce15ac5a24b2d9a5a02942f38d1710f2177c23d88e716590f5601d86710ada01bc036805900ce056493f83d507b113b60528d170bbe179c2b5893f09da2d1623e858a89db08045a243d589da19c432f83d509e2054491d8118968b345c2b68b9d177e464c65286710cce141c5a24b9d9a2e179c49f85df014a11ec69686670ce2345c49f88e70a0e447c6558c7f030a2e725a2c1ad23e23232582c5df0bae15ac2db8da70c8124fe2b6841917dd080649f8b45160a080468b8b4d03763232582cd170bce19c42eb856d0cbe2e84582927f07b213c42318ba38aaa2be25d0c0a51a2e177c2f3887908fa345c473856b0b162cb633886670a0e19ca3dfc6830f7d19ce68b887917423f0c2f486730bae2ea45ce836506be2cb41aa839b04d52e762ef85d70ad62e8c5d28ba90bf61a0c36188030f8215dc2cd8b858b3a167c31d8286968b029468b86670bbe179c338856b168a11f42c58cbf11ce141c2af8ba0969b15b403f845921a2496a100c04701e608025a2c879197d2be606e8a5d82b2073252bc0d50399168e338856d0cbe10746309230891715ac5dc8bb50b3a168c245493f9a2e03b448184e71a59240e93f806f0235226e0aa841f0a691ece2b58eb48e57137c2a345a1808a1682377c0cf039918f63829208840315bc2b68035040115a610e828f0f65123e2fe91ce879f0a4c84543418ce6197c12a830d240d05a62ef85d7182a05a45b2863c82d3175c68c8fb90442324a089c59f0b3a0a1a087cf6b1a0605a408783170ad615bc0898ffe857318cc7c784548227043c1bf83411a62177c2f4856b02260a7415c85b682d30f3c087837f0ad615bc0b482031efe28720b4c10f06fe177c2f485d7053a044c31e8168821f123c08785df0bd2175c2b481690c7a1904649822704cd15a62b5810f162a2c4c58e859f26f2344c1ca810f163a123c2ef85d70c5630243208c93040a15a41af8b130cfa15ac58a859f1136227c7b58cf31a06331469580c70286447c58f85fb203e200c3e08577080e0aba2b4c35f0ad6043c58a8699162619f42cf85130d5a1fbc377901f223e2c7a247c10f079f0b040b4c56b162a2c4c57c8b1c821f043c0b483931a2507160e2888082d305a4247810f02d20e241e7856906be0de45428ab512f60b3c2fd8683220d15a61e7911f021e0de456043cf82d21cac2b483cf07121d7e0b189a28e5705a4247c341091d15a616f85e90bbe05a481b8f6b0ad615bc2b4804f0e560a7c0ff811300da3dc41a08ca88e57168464d82971839168601b856f0ada0214076802a8ad30b7c2d0890302d20d042b445a1821e3dac60990c718c90f3e16f85e902d23dac2eb833d079e15a448181130e5616840b58eae8dfb17dc3af45a19ed6013c7a7816b183915a66049378891f177c2f4829d022634421e7c1690683175c2cd8d19169905a688f810f06be05a452b8a650d0617ec1bc836f141a28b44b68f5905964aaa089c56b0ade08840ff410f82d20d040898d05021e19cc7b58cf7079e0cac83c8a62879f3dac1e7867320f228321e7c67319ee15ac32f830b061a3d7c49f410f9ed619cc32f848f190e043c87a830c821f0f3c2478c87141a2a1452e8ce7021e031c65b814b0dfa04aa087cf6b19ee) (ReplayFast.packedGroup 6 0xbf4684818b01c61cb4627413781a20f3a071c007000202660018257114233c2005c001000e45a4001c8a1199100060038d171a5a0294000800309ce054c8b38ca10332480464540038002002c68e80a51a2e34b443c8d21019234a42b6921518f600bc8bb872f0132130c1ee84590006313204cc00118f6029490a8007001607fc68b8d2d10f234840648f9b02d2328404c8b4d1899026600080a51a2e34b443c8f9b242a31ec69080c9000e002c0ff802f0dee1c5409b918d1916038c841400b814a345c6968879000234840648007064e3e6c2b684110efa0f64273853b0872116490a8c7b0912313410181890f22207437d4001800e345c69688791f36002c0ff80a5028a0c9c2b6800108720f742618099038e080c17c41c79a5a345c43c8f9b000e002c2b6800108720f7426184e7013207fc0528145169a491c0e3802f05f1071e634819b18a9026668b8879014a0ab492391f8800334b468b88791f36001c0058000800702940c481c6800307fc0528145064e345c43c856d0006130c93f83dd00de11648fc82030dee015438287770912346c62582550cbe0624000809884ab05fc9294203805e00c401685a3187507fe450848a8007029468b8879000505a60be83408007051428c879f0efe000c06480c7055a346c67683e70ad21602001c5190f4a13b40018d1a8017345c6968879014a15b4208877d07b2130c273843908b214ec8fc81450a3213b43b98c4b18f200b40c4881d00a9001e68b8d2d10f23e6c052856d08c6002c00381691a52348c62780c92326116463e83dd07b200bc26184110406347a0b4cd171a5a002c00380a508c621e47cd856d03fe130c273816919fe33f46238c710192116401783d9082233ec101c04305f105a668b8d2d10f207fc27382030016001c05284631f3605a46968d1709ce130c43c80a504be3484064825484bf1aac12f434181ce484a12fcd2d1a2e139c2618879014a095413980c9055a14ec9238c4a8407177c2eb856b005e080c63d83410d5618fc2f341699a2e34b4005800710f2177c2eb856b007a05a4355891b170a24ba0b4cc4d02d2317a12acd2d014a345c37b80550e2a1dcc28e8c7b189a020c5a68ca083ff345c696800b000e029423188791f3615b41ee877d08b231246268c4b188e010c35580c903fe480461d802f24f107fe6248043189a199c338850d11fe49e2005c5e90bae15ac2b7800b042e0864109820d19ca332c66a82552125002e102856b0ade340410581ff19c1001e05280c108c6345c69688791f36002c12f85a10986139c0038c7c8b430294060802d1a2e1df49358d1e84bf029468b818902fe31f42d08ca8801734b40528d170016097c0c4817f18e2325c2d0c4e701da240a12fcd171a5a21e400580a5018200b42318f9b0c7249ac67d400b814a030401684631a2e34b443c8f9b0ada002c12f8c7b09ce49fc1ee877d00de10e468e916722ee3284383817f0b41097e05280c1005a345c2b686ab04e6097c33984c309ce3f6c0218c768ce749e402189f7240231da32fcc7922ce3272005c0a5018200b42318d171a5a21e47cd81890c72002c355882b12b9002e0058d1c8c7315b4208877d07b214ec4f0400b843202940c480c1005a345c02191770dee1c1c38a86390986002c8c646398ada0f7421c87e68bcf24ac08989168b43026493b807918be168465045a3988245a462344ed881612247ec85188917010c0208cda88c705140a18cfe855b032462e4203805e00c4636416988b2491a052c0a502d23312100c22d1ef505a668b820302d20bfc15641699a2e05a41018d2d0402199c2ef85e70ce215b4631848b07ba1df422c84628917177c68b86670bce19c42b6853b07b2491c20884638a0e11dc33942019746239c5df848b16a2177c2f385d70ad6118c1f0851f0fd611dc10043e181aa29720b4cd1702d20bfc20e8ae5127e17a42eb856b07ab49ec13442ff883a2c120b4c20302d10ab62eb85df0c7634c43d9827284bf10445db877c8407345c43c8d2c8403457463141698bbe175c0b440a9841209e43a140a58402345c05482031972097c2b5858b014a0a7e2ef85e708f9097e65c84110efa19c432f8879037632145eb90f509e1080e68b85d70ad615b4101841910f2037449f83d904be2e94719849f16ca26e44db81131a3d097e2b6841907b215ac2c5849101ba21e45d24203814a345c2ef85e70ad62d142f385df014a11ec68b8203083a15ac2de80a50bbe17a4115822119d6336c14f827912b5080e05285df0bce2e7423d8d1f0bbe175c2b589b905fe26da0b4c63b101502a61008d1709da2c5c0548d250ada106493f83d9098610e415692770e0e1c5c0b4820304be0f541f0839b19e50f866748c7519f20d049128cce84bf199c2ef825e8407199c2ef820304bf0dfc371810e840705a4101825f07ab0e8c1cc8ce884bf33941cd8cf884072efc0b482ad0ada10641ec843924ee1c1c05c802d0076080c7f083d4840700f41028ba119de0e6c6874169855a15b420c83d9087249dc381870d22c209c438387170e0a02e4016927f098600f4052856b0ade09e40b48a3703fa087c10d82051a0233445d092251a522efc63e4169883249fc06e887907c219c432f8403042e1bdc0b480ff09e215545d24169927e00ec2b5856f04be05a40238f0701d6))) (q (q (ReplayFast.packedGroup 6 0x2524195869b0ad21aba1eec465128609f44a7851d0d0e1e9c4174283838a0a0c42c83dd117608cc13e894f0a3a0d8c1668465128617dc417876123590f7632f84650506250c0e288590c221474030805f00c601944a4889d0caa248a141c1c50506177c42842838bbe0f7414182a50a3a09f44a385f70c7e4da445a45df8bbe0a0c32fc2a50c7f00d401c863e8c7317dc9b445df84fa177c81189048bbf0f742fb851d0d020714030805f00c601942ef82cb0c7220e41b183830cbd18e62fb85df06561a043f185810c7222c22efc1c5106e4da44424581870244521eec3dd08ca0a1c13e8941038a2134141851d00c2017c009801700c602bc0fd889306760cac34d8581071622cc1b192ef0bbd16066e082791da50f7623281c5109a0e1c44942838a3a11940e283dd24861604426838b112622cc1b18283124e18e634f87f28b030f742fb924306fe147434381c500c2017c03180650b0218e41c5883710720b2c1b1865fa13e058440646398bee0dfc34391150c22071400b8063071607ec442832b0d361f8c8eb8b330b364c222c0c37f038a214488a838b11690f762c0827d07b9160613e8465128209f40e288550c22188c370837f0716226445b85810b431a743aa451d8a3a22043f988608a3b119443981c5106a220400b806300ca1a7c0fe887110ee16fc821885c88cb18e41b7851d08ca18e41af888b12320714030805f00c60194195869b108a22bc1c092ef1222429c491451d8a3a168432f84650c7222ec11982cd04fa253c2fd868b06be1b2232fc1c5106d1686232868b0c720d7c13e81c5006a00e403180650596168442c8855107217ec30282c11ff209a42de822f1faa0dfc3d645e9838a21642cd859f261221222d0c46504fa14744a788bb0bf6409c88a4581a14e24d228ec06300ca18141608ff9214e16f2232c63906be09f40e28035007221f441a885d0bd21ef442f90091fa221ac403901c84fb119413e92e510d111961be80610072018c16f84650a3a3b24175833b1ded147616f867288cb0b7c1be8061006e018c3388e16850708cc14142fd8e8e0bf213ec27d08ca4724472446584fa2464261806300c2017c032892321ae147213ec1c500c2017c031806504fa214440684650b8216049c6883c8b030714232884d0b02472441f45818b5217d401b803b25e64edc1e481831c3511960e2885923aa210a13ec27d105200dc01d91c911de4b9443b8109271a4f0c463427d84fa16049c684651e8a23d22c0c27d1e8a205a232c65f04fa158c86b860925ca0df47c28863241623b44608b77114e0b341b08163045e1844213905c8877175436d427d84fa197c41784c3006e00d401d806300ca17044a185a908761cb470d8d711436063c1bd8f02887700dc8e2853f1436388a13ed2e500c60194232827d0c023edc34f85bd1ff61c442cf88d284fb0f242fe8439038a017c01b80350026005c01d806300ca17043979023016612a485381fd0e8e1ffc70d8d711ba23c8c76f87bb0b02168421d827d25051d1e2d4859f124d1cbe03180650b821c442d488fa8e230f24794446588ca1c4443344658d42408c36d88bf0bc6175401a803b0a7e1192388c06300ca1c442e0803711f6206446185a9021214fc71147118e224754461472d91960f2447a47118a7e405a32fc2c10cbd1c3e0c18e6e8e1b026c7a1467380c2018c338c673067619c2339c03700720b9c1748dfe8ce300dc01c8ec505da383232fc37d1f1118fe1b782648c7300d401c87c68bd319ec34388768bcf00dc01c809b06da3d0a2efc1c5002e235c47d8593124d175e01b90028b47151c23345a190420424438458190e60424412456d82fe05f46a2451d91ca222c9c388ae868300fc83542fd8b4a2442156c67b05da0bac61a41c58682418480382ad119615b44a4901b124219f403180650b82250c4a4894f0ad200dc01c8e271d9a46bc400878705fa0712156d061200e250c03180650b8225242b482ad05be25240308063113a0cec1958efe855b1474830888106f60ab22b6d0610ada252228ec51d0682418480389431292253c33d856920aa20043c381c50adb1a6c44e41c59102026c01b803b0d5a1abc289832709e619d40e2451da0c2401c4a18949129e19ec2b4905510021e1c28e456980c2017c03180650b52248a28ed06112924a8444e450d8ac63fa227ac65b09e513960d88d8a897719d427a448b8cb619a427a43e38cea13ca1e7ce5f227a38da1a0c3cf07c60d02231cd3f1bea05fc6f443e3879e0f8c82988e287c70f8c829890087c7414c454938711110f3e1c783ce87bb226443e832b128d0f3e44e894911ea43ac440832b00c6018419d8389006e00540958a1b1c1206f46ef4341913a23d44a4938711750bfe34488f085fb0bac35742ad847a182490542ab87623d6a12fc36f02e1095620892e2841b09e41554203a296026c91b41ff89ae139433b41c7927a27120b4c65b1346054e3f989948223120c2ab40e38bfa47aa052c159013315440e640838cce177c36d810e80a705440e64051852602ba005c3b107c5000668b800111ce34b2003c0c1010644c412a400382221c5492440019a2e34b443c82ff0002001c04c8001000608340058007014a014c02888a118de310c66484bb05be498a001c00b0002014c0288007014a31f400184bb05be) (ReplayFast.packedGroup 6 0xb048a38f49252e4b243598642908b435c1b8922f0d1e1b44608484386560b2c345856305be435c1b884c3096216ec3dd874d22060bcc08489e3135e4dcc29f8958907f01bc866483d844e08b41874839a61613c241bc51f04e520d6114822504c920be18582d703f520ae0728ffc84a30364128808124e520a601680c31f7d207e1d3822306150d0e32b83428e4f0dc47ca4725884e477c82a45f38c0218ea217c42f0779171676c8f0e82ef00b401984270bf2426c0bb40018002207a221c03100661a2c2bd4001800224cc221890f0ac6171459992e5225621bc49586790d1e23a425881770f2a16ec44745c5800224cc1b092e510dd110e016802f0886171c2e285f3166605940cb87230f563d347aa45f3888617cc0008933005a00bc1bb91471e76057c33c868f032e23a439284b10ef24c7a221c727088623a4344890e88871c9c324802d006620a4462842708861e243d581630a7120a600089330a82243c345837b10dd1c9e0168031006600bc0b181970e4e1f04414417789624c7a000c8d1005a00cc0bb8001118a17fc415400180024dec4924461805a00cc2ff912e82ef207c1b3836510de2ccc858838b12710006000846111890006315800102ee2cca000c42d006600047bb8623127120a62bd890e88c318ac0bb8b330bee00b4019842708861e243c587ab1006415432486870a722c2c4374177924a17dc414846102ed20a61b2881e82ef05dc42389250bee00b40198829118a20ae21386c71f2e110a414c033000245f435d893882ef40244474013802605da412c01312891a4e00986928c8b004c322482180264f0240ec0131f9503f600980fc9033004c7f5481780263f8240ac013252520360098d389017004c85747fd802643fa3f6c01320810ade00982b68fcf004c7d642c780260b1a3f2c0131f491f8e0098fa08973004c25c47bd80263dca3d9c0131ed100ae009802a80e7004c03947ad8d7a05d23d3c13b05f10abe01682ae85570ff41554437a2c609aa046c08d086d1e5e95085bb0fd91dfe35d93608efb488c79d47739fa606e40d38e3a8ec31a244b247558c263e322b4c0ed0ad10b260ac82c88407055410147378cea1cda059c66d01651d1e0a581cc8e731a247c1472f8bfa4eda396c5fd18091c4633d89688b070e042c145df8d1a177a371c5fd23a10f7607383dc8163034c058400b87fa002a01cc2d500710146068805085a30e3416846dd81364322364c09b216d0c2e04d830a8623026c188430d81360c3234ac09b0d291ace04d88f88d5f0b041b792d48cfb178c36e46738d0a3cd2014c02925d119c630790208cbf1a747e6463f81363dd22f4c6a317b5179e04d8bea8bbf0b3485e45d78cfa1ce22ddc681239516863408e028b0319f48db45778026108c1158fe48ad305447b890eb02e1147628e8eab037e36c228ec1ab0352373a26bc3652195131672a81ad1bb511ee0cc8e5488cb17542ed847a841b082483d820c87bb06147fe430f81360c3a198c5b520150bf60098b4685933eac29a41ff82aa07fc10142ad827e0bac19840b188de02c2141c0a304ba02020fec6bd05aa479a0ecc67b0d0e1ff20e2c02f005a34ea059c15509ae080a031c2090816051c06582f880c30ac4884829b0c424a5202fce17031235b201cc09b06e60c2a01bc7691fa21bc440385390b8a1b1a01ac60904ca09ac00cc1d903dd005e00980471fe90056342906d25d5004e00980150592026c1bc935c802b004c00a889d00c20de400c4015806e005402f86830bf6071400b8859204e08cc3d68365105d005e00b806106be0066009809b26ba19ac01a803900320e5c371803b8baa17941364017806e017c00a901f0ff63d3401d88010f0e01841938063038a005c0fd868320121a6c2f486ae807707144289009112900de01b8015216a017a01bc0130166221445a869b038a20e445d8061064e018c00b81fb002a017c34185fb0ac6026c01b803b100620043e087cd0f0e1f9496784af16664c242cd85770d66131428984f3114d01968538b3280c3004c01c85d680bf02cc4578013038a018402f8037006a005c01c806300ca07f44918379003207ec44583090f8e0a941c0832725a2244c98486110b42244213ed0091f923ce20fec1c5108902ce2f38012802b005400cc0190025005613e80150582250200ac013002a0a9400cc3791f11005613e891f0c56018c03285c104fa071442a8611129e004c00b80630bce22dc0fd889904660e0498490211269004e1ee851d04fa071401b8039003200547ea82fd0166004c42a88490bee214434c8e27055a3b32009c2fd002e018c0e283dd002a3f540fe828300250bf61ee80151faa119403180650b750a0e78f827f1dc502ce1ee80151faa006423282fd125a167448c4013802a004c02f81c5050602cc6e6801700c607141ee80151faa07f4009805f050602cc28e8037007236dc6d98d8504ee0bb41758dbd1b920e746e14015850609f446d83dd07160a0c45180190bee00542b485810a390056031806107ba0cec28e856905960054095838b06fe0064009805f038a0a0c059827d10aa21448d988390bee0cac1b1909f1b8a06b4723456987ba0e2c00c851d04fa071444c88370c72221200cc465002e004c00a828300321e5a1eec51d08ca250c1ee88010f0e09f44a78687113a)) (q (ReplayFast.packedGroup 6 0x449a0c4cd490312378255ac17509c92ace0c6818b1a892ac62a88924946f06947184a1b9d1e38940c18d7691af364475348b191ae04f445849e9827a27a46bc49f78836119a4f8c8b11d7d27a60c48e26925f24e40c4892c91af04f475f48c59faa108c3fb892e8c5f241445888d70c5e23124f2c0bb018234da4f0cddb1de209e477042db85b600aa462c8c51d75271627193a2800f1adc6bc8ebf1c4e001c748492382fa062c73f491b920a212448d817d124526660c181851ad925d66f7818f1aa525a6305826a92cf06246aa49659cae390c3178e5292ab18bc78f48bf8baa4d1a063c0c7117d253e18f831b1df125267288e41062e391a4a3c2e91df125168c087e692871314747494185261fc249fcebd1e22060474748d38046493a460c9051092066446088d30c5e395a49ec18102fa3852499c9331cca38ec0d78eaa927335946bc862f1ae524d626f8924926724cc74181a31c6124ce0ce9096925b24b4702483f907e14d2497cfd520fa0eb2496ce270c5e387a493d187124b3cbc778862f1e6513962728925124d24ae20f84ac924f36840d08e30924b066c0cc8d9688f711ec75e49239c0a18bc71348d391a639ba23dc47b1d1d248675d8e1f02fa3a22231c4631d79247e7128ebd02fa3a3a48dc849120a05f470f49059ece3a721edc467085a106c1ed83b708ed239e233802307b51f8e0c58e7c8cb31adc32c471d920a1c7232cc8e70cb10f4e3f183d30779246640a830c922f38e40d88e6292271a6c34c8af691cb188c3e588e4916700fc459489380e2224a187c2d7061d244603580670a65243e21185bf112701b429944639aa237b40bf8d40865f0cbc23188931a96378a482d3011ad6062470a49038fd6122a480c97513ca0d8c4cc48ff804207ba17dc15501de0bec0ff48fba502028a47cce1102fa39e247ac5db21c523c62ea93708e3b3a946fc818f1ab11ade31589e90e391ad620a83f68c8f1ad432386b691df3914779831f1da109861309274897318ac55985a915610ef601584b9077911562fb896708a923b69e58c2d18351156343845491d3108c7de456f83de45bc2b748b3808622ca473c1ab034a393a472c3f52791238e0cf81a51c5d223e23c84150865222e0ad8225067519666d78e3903723aa22d5c5ab0b62169c60c43cf911e0f3a25dc663097500f601f803c8867188c23e847908660fd2063c0c70cb10f3e1e7888b1b3206e471448bf8cb2032c45f456f8ade19da01ec041007a363246dc611271d235e74e8dbf0342390a469ce9d0332390a3b9c7731b9e3aac0d08e5091a304fc0a08efa827b04f4139488f9116223c0d381a31b11232e1c18a1c918f07b419b83088453088c1148308918b375c0d08e528cb33a6c6d28dba827b169432c4003827a000a461c4230a690ae62fb867b05711a0e80f868322a523067448ebb0332394a45fc0bd1b5922ee2df87d500e522de22792ba916b012c2088072916700f46ca47a7807e1e9a458ce5703423772457c29722d922a613b827b1afd229e30193b49147105427f814f0a69207e19b881e914319b4332814b02b2142a44eced504123b9244cc2e905da3b0a44ac14f0d251f4e10e81fa8d630b7439b432f88c606343e94323865e0c8c09d86b0912706140c38d3a88c7355c231488f9c5a397c0d08d9e9117222c0d9819d035e362a445c3cf033606646c944e5911606d4272488b9b3206ec71448899e5e35dc21e8f268e1f1c3c6b24885a70e26c21e9c3d3005522060fb871090fb0e0c4c84879870a0e0c4aa48778d1a44b2439c7e31eed0bf60ab80dd05f921c625b852109e50f96076913e8027011400943cd87621dd43bd83cd07c90a8620782190d5649e2045c08501160a82437c02f23e90a4622c9164800f0f6c1ec84c30872001a126c1d70522012420e824d0fc648d2297c1590a5d21ae573832b050d21a616682cf14ed219e0b581631331218e06780d107592186024822100e50f7e12a935f07bd217e3448f4126052176069908b071205d242cc499092a01ca42ac5db0baa0114025848090a31a243468ab48af31a242bc484d87921ec43d7878b0ef244bc0c78738909339bc74488478c5e3a42422c1b7108706f471847dd870a2b4a393cac3059629e232ac295207a17c22e5c2cd0fb90bae7638ef305d6383a179c5130fb5057e0af810fa5ca172c393810f21ae2a3455a8aa10a821b8c17981e10d5e2af22a0c16312f50bce86b810f25e62afa0afd2e521ae2abc087d0d7021e057c4248bdc82bf043c86b854117123094589832b05961a04304824106e2451c4f7815f2382042498181e10f5e1d3c1794541a1ae043c3938c0a821f0b7c087865506e2150486b872712b1195686b8b911092435c213860904820dc45f3904f0f32271c39c410f8482435c1b8810f108619544238b188cab210c0f090d713221a2c1b885f50b5215e43e1879b0caa2bc49178b088cab435c08487390ca9210e86b860904820dc4357826d10922c640488af10b521cbc32ac65515b5043e2b182df21ae210c0f086af1092043c5f289e3096216ec3ca8739171e19563938352821f043c331912a821f3e74152860906e2090413690d7021e1ae41ad91c10daa4664306865490871a6c195858121ae210c42286af17ca2126347912a908b090486b8371108a2f94423c6d126e6) (ReplayFast.packedGroup 6 0x1ef63de88c70a46240c4898ff31249244e87a934a92071ef44518501118e148c48183951fe6297436f80cf08f22702481c9251206243e31584ab2046279a481c7bd118e148c6a785d691d3411c7b847bd8f7a2492469c1bb037a373a3dec34f118e148c7f9434f924a231c2918521079e05d4863834f075a1474069908b0f7a4192463c925083e14dc0ac815b075a053c86383ce918b03cc89f48c19d7a069472a48bf9e3a39540dc8dda916724140cf88488d0717ec34142ad84220ab2458c135233910ee06a843a89c304d427048ad86f2231a41cc15114ad02ce33480b281fb009407e420d808208320eac67f03a91f8e30788ac8fbf3a3c0db8f1c8e933ba40db8e6e8dc3331c0cf8cac8dab3af40cf8e8e8da70d2c1d646b59d3239040d08db88cfb255478c434d869a05d2333c073102a20f232cceb70e923ac2317c6c70d0a4dba2ebce8f1d7a066c6ed44ab81a612aa14fc479053e13e21a6c6bd06990f6e8bf83da8b6309e46af452d94c62da41c08b1c88b71bfc92344358baa177414e412d9a0e06046534099804207743eb40078c56429c003815523e202649218623025a14b4488890f255a14cc44787cb086a02bc1498925247a154446043cf91d239940d88e3a852b034c845412d8132001c26f9243071605d409691f108f505e675e8d7702fe3a3a096c099214e41841e74099800e47c40aa8099025a14b40bc904b247a16c20bcc099025a2bdc00392b90a5a15440bc412d800e04b48f8829507ca45742724295825a001c26f84e301320554920845b0a520e6c14a894488b7055452b4295a5f21b82096c45b000e137c271862b01320554096829515ca22fc3708af70cb10a5622d862b214e026414a8af71161116e00384e309be490426190a70d6a2224224cf2b0e923c9a21dcc89232902660038155013214b4956862b214e243c21d904b247a47c4460443b800e055404c862b214e243c9568ab10a590a2e36986d50cb610ea04cc099000e0f9404c800709be45740bcd1f11285037e03f80ed02f1026600384df09c647c48308099117e119c3709049071605d44a14099800e137c0aa862b051602648f880df12850a2e853862b0b6e24d400340df9ee242fc0ba4099883e2692003d0e1000e20e404c80df0c5e116c224828b2422175a317c0df000e429c315862f12ce223c83092108c5f001c04c80d722ca20e42d8caf709c90a5621187f685073afc49e87e31be1037e003809901ae20e485380df0b6219f43f940df800e026406b88390d760a0c853862b15ee037a141c7f30cce188c141428ba0be0a2c94240df81be15748c388b0819b06a40d28d96813320e4003862b0132234c85386bb0c5618bc8ae92a9019a48443f99243052a199c8cc9165118918be853862b0b6e18ba04cc007116616c43f989030b621fcc33386231166107c00388390132429c35d91a30fbd16c6003915d0b6119f633e8903889e1244245852c8cfb157433e920e91a7114c4b348b39072429c315855d124d1f7e3ef80a2907320e400382c907420e6c869855102ea41849088942907318ac85385b710720b2233ec9030a5916c66ed81bb1ca904ce5ab8361155902fe05f80cb1b7d026615180d90ab9001e8708099214e4184099852d1222001c05a80af0c46234c8314007800e04cc29685510bad169e1c5836f21a504ce04c800720c218ac85385b70d7614ec15182c9116202d405787f30c4610b401186670fc2493c2288476800f026483080070a5a244c33e90a70aba124435a88b3209604cc88b862b0b6e4d2c2d889f11b1e2c142d3821913ca2572489c159248227dc2994007a0c2026451b8913000e19f62ae84912091001e51b934b1226026431590a70b6e4184151867d016a02bc84586db085a008c24587cb000d244e51b934b0c56429c2db8912946f026431590a70b6e49048bf86e10736249233ec6230cf9244e35b89f0907f14ec2ae45b1805e00b46a24099a1c2418485386bb0c5602643f992430c46199c1e7883f0726244c09b928b065e176c3e587f70d6e238a2d3c5b10b4e27ca474c19f146d20fe853906101320f3c31588e912ce20fc24c8913211611ea489d0a720c202641e78659248523a6853906101320f3c921838b214e18ac0ba88c58b6e23021e7c6232482223c06780af004610d49e34099879e026457b85d78cb21dca04cc3cf02b2036c04c83cf07360e8486981590c56037c2eb8533083605d448945d7879e0e6c36f83a1214e434c289848b077e05d42eb43cfa14e418431583cf0a5a244448780b5118a23a44b3862e91d3412c999855c918b0f3c296862b214e243c41cd24115610f3e85390610c5623a41e78b55118a02d432cc38b15690f3e47490610c560f3c4b388c1125e41d482690a70cb10f3e4749061079e0e2c41c904915692c1671d81bb1b6120e646090750c5d0f3e47490610c561b7c1d583ad0cb619a40ad88390a6a1574254904921ca0db40ba83ce91d3429c31592410592154449288e9160a0e541324b058dc2175469340df883e037a57bc94120be1fc2572c55d0a52037a48bc6550fc1238e4718916907f107c41f4ad38186031477649b795a61b7a02fc05f1d4d259e20f854f107d24be49789048adb403c2b689671be1269606984a89227222450d89a48baf286c4de89b71226175a569c6e10cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x36fa1eac94f1db9093e30a824f075b1774800424f8c8618141ea83ac81af035c1274129825227e255bcab7030e063c6f34ab79a7a06146a6497592ea06140c38d42956b23bc18c83171c7d093e12792fc946f2ab486747fd8a162ab433a87fc92ef10f42764129896e04a20c5ca370316396a480c79d0a111c3e480870f12ed2ac63308506955b196c330850a953b3bd470581851ce529ce18c834089f313f427c4a2b8d564cda204ca9d14e63cb42048f2089eb12dc27a8fb08e871d0c2c78b5491f328ac47c4a9d881610142068f2494e7101c2078f2294a3102c2448fd9134923e647c8ea294831a448b24a35946a444a51bcde7030237ca44cc8991bfa0b9c704409983ae026251ac1db25a525ae88f896a945728ac0c0818b1bd528ae73081851bed285e5138a41270e285a505c5a50b522942500c4b7243e4cf24fcc04f060a142a4fbc40b05f105f67388e0702fa3a7a4f4cd8102fa3672094c11f023a452c09449a58816146a4bbc9011529083605e820c92d7090430488f111ea17c24b3cab7050d093e1279198888f13c422384f292bb383473a81831ad1255e0a890728b13104c2c4495580d6028a49eca9d16664e1c539493595424e1c53b454d8a9a0d9c1b28a008b0f161c169492f844a005a495c67b12551a4615f869092572afc3438c38924f0df49d3417f9d4e35b40bf8e7e83f32ffc0fc8bce922748042b6490f9aee3c440c78e2491db23b460f43df97b22dd21dcc3b907bd20fe248883e920b1e8c28d468d879221da286c2cd0d1a45521fbcf7907ed0b863c386810bea16a4170850c92030d9c1b28a7a868b05941a1c3430689239e33591128b9b1a1c1b386c325121fec2e6930c8f970d948de46459c2e3a9c0be8e7e8c773f4440391bc87b718641ed85e30f9619122f1c5db0bc618ea469c68f2249232e2f085eb08f922ce6b38e07030639c233ec67d1dd10f3649683cd127106be78e8e55035e3a3a13cc2791ac502a672e81b11c6901de03b80a89153082c10a8ece9147279405c8db090c70b045794743882e457c43044eb847a13aa341c2150e850f1e2d683c70d051f7620e88608f7b0a4c1c840b18162008c934427784ee0824282410b8282042a0d9ce651b6206cc755477384822d8a1d2c389056241e41d281db04c904ce480813312020d941b38a7c80330b0430287c704d620d400c456b90f215aa26ec4dd050d15ae2b589568e1f0d8459c46cf90b62a141b28ac08cb343744bb89f906c626722d8d0ed15cd168e1c387dc8b23088c0394583919628b22b5c387132115364b58a0b145514862ff909e89bb4e145f244db8c0a3e9a255c4ab13f912b62ed85e30c81111604f83d284f71114320427984f212b413b827b1a6512b62d88d3484f312b40c1827904ee09ec6cd42799b3e09e473444ad9152380413c8d82853f4ee414f44ab93a2268c9c3899088a3365c13c8e40885b108c20f864287c30cac2c143ad8c060eb21edc045009611e21d6d19b0c810dc68128af08313062471d42b5a7521b3a04ec37d0139071e18c8e0c813b02741ce83a10726071c2908523056a0dc40228863056e422c2a48ebd1e3a067474743718a923af478e81a71bb50ad604e81c70a4614841b880450fcd071e04e83930742071c2a68f1d0a9a06ac75e41c7856a02740e3825b0a8e0f6a15ac09d07260e841ce83ad04b610b443191db1f8e419c3f882b507c215340bc89e6885b02741c983a10a390f86290852324710eb60e38371075a106c290915d0b450eb604e81c706e201147e387f122ba0adc291854711cd0dc60e383710a42106c04e825b0b450dc604e839307421dcc04e814f008e1f9a0e3c3ad038e0dc40ba41c7838e02741d083e10a46151c46043e1875a027420f8393074240b415b929d0a390eb604e83a1079e071e04e814f008e107c3f3413d836a36aa04ec62b013a15ac09e9378813b071c04e862b12690d3e81a827704f636e21a6ce191ade060c74142ab8e1e38120dcc25f037206bc0d98d96837336840dc8e3084bf373c72881ad1d05071e315809d0f7a0f3c280834f0556137445184b70dc2097a0e2c42d2071041e0838c91036a3162083c19f0352315a04ec107038a148c7f981c50a460d3c26e81070c56027449580d3038d097e8d287370ced071e0e390c70a39071e12f83ce813b0d3c0e284db096e1374083841f240a18ac2c8809d038e0d3428080cc838f0d3c0e284dd0a46071c12fc5010dc247da0e3c62b020e107c1a78591240a071426d84e5013b10e4291862b095611bc88e809d13d2243a0e2c34f020e18ac20f90c10a6e053c0ad8a3524ce07140e390c70ee5071e083841f069e499c4898536838b107c256847108a2151c35c89170759041e1a7810706fa1522083c25f020e0f840e288b2820f097c280834f029e041c8cd8a9f1272486449684fb038e13741a688490306279a0e3d0c114ba24bc0e343cd83062122155c34f06fa151a12fc96504be2974067839511a5097e0d28904838b03cc03f825e820f136c9a6409d920a004c1028ead038a356c6fd8ebf1d3a3adc758865901860f341558707020e0272155c04305550d3e315834f124e24d686c911a924f0d3c31587bd0da9244e0a783ce92070dbc0ba40cd819a2c123ded0c722ea0eb21a7c7bd07c20d3c3de88c50da9231e65681b71a29) (q (ReplayFast.packedGroup 6 0x18e4e0848313ba46ec4d789fb13fa1f8c4fa40178abe018c24880171791018e00b80631791020e0418b5484f7020c13d408d8106023233bc083267513e604184f881af020c06b46558106255a329c08320e5136e04184da8bf3020c97e45f18106245a2e9c083234d0bee04182fa8b67020c439459181061952126c0830499094604182508a43020c3bf40b3810602ca0ffc08303fd080e04182028a07020c37c4469810611a226ac08326f903f604180fc8943020c8be449981064b3224ac083252111d604186c888d7020c2354461810645c222ec083246d1106041847485ef020c17b43f98106140a1d2c08322450a0e04191a48463020c8d141c3810646aa0c0c083233105fe04184d482fb020c3f040ef810603ba094c0830be103fe041867680c7005c03181751726152c2af8483092e300c8dd8b6b186e30c43078c390b4a1a642b285f9084e25444a68b1f070603fc56086cf257a1a042e98767121a08dc11c878b0f9a12d425986e7087e16cc3c0800a81ff0de422e84e70505018e00b855f244e005c5e480170a96157c24c8c3900c6491c94b80a3260e139400f836f1582420c87a8b1f065605f2031cc39180612dc8dd8495163e2b041958063187230dc61885a50b6e0dbc38e4063a1ea14242378d8f1eda139200bc55f00c6114c24f849d0942124429d801702ea15b490083ce802f114c00b80ff030227ac45140ff8f4a20043a78b9f152a2f1a00bd0eb002e41240664017a402195c19b801680c703fc0318bc70cf62bb45b98b3b0bfe070a031c0ff0a96157c24b84c3090604a425b896300c62d9c1438b8f15ce0d9433d85ff2705018e2fb817f0cf61b0403187fb0fc63d3459984d7162905fe2fb8b69163a0d9426b8fd1100e0fe2094c163169e300457f8b8306ca19ec16783830a4103fe2af80ff1756152c241817f02522dcc2ff8427152e4244401878b088202443b941298a96130c46488030f162dcc5e38bc311ba17fc2138441035602445de86a306de04a44f2417f810612dc0fe86c902fe129c2528591066e0ce440c417f96e6130c5e38bc311ba06ac5de40ff8abe125c2a58499046212dc24a88c910061e2c241817f171e03fc1df928c82ff12dc26185f700c6109c230865308820d9c04883a506de05fc8459350892b020c24c84950d92164419b833910b116461b68657075e42b408b85908463157c2a58163092e120c5c18bfd180217fc33d86c10462200c1df8864919324ac8d78b8f05a62af23d2c6c5237a2f8a392ca1f147228449c38a308e23237c9a146b583ee1ad2242c48513f90e961b783a51f65195e1b686dc80c72e440318b828ca72afc54b8aa90356258c55c464f865e491c4f44487932e0d8c4b943f98d86407c33d8c24846b491c85987f126d9057608b815c835719ec8d788010f0e200c3c985f70fb61c443f18c33263a01041048487046903fe0b182870cf6415439288010ff62014257864f0cae1d4c7a6872917fa2f0c4b18c2b15ce0a1c26b8b67035603fc09090f50ca640cc1bf929881ff3ec41fc866b01fe1e940c941ab8356069432947a586be41e4375ca5f27023082329c325144607dc55e90eb14bd121633d87251382193c2598963090a27d22d9c6991481121633d91af10021e1c40187cd0fb6290498e81470299117604d90330b6e43d447140638cf646bc400878710061e4c2fb88cd11922dcc4b18b8d0c1e16943ed871118664c740318630846b051c4fb42318cf61c9425984b50cae194c32791af10021e1c3a98803098608c45bb8aa915fe4b2c5fb42319212241c3c9878b0cf617dc1bf8389148e2bfc3088323275e08c411a86eb0dce1e94242928d08ba18c404a85b32499121624284870a321bdc2d986ac89eb47c427a4b77a2ae0db45a8865c960b020c35e86c920e52906307937e874b0e24875836f14820e924a0c4e5128224ca581c91b160a1912054c0a9033e06947154a9595da2c0c54b419d95d62a541958bc4827b06745bb813d1cbd2dde0cf81a91b3d13d627a856c90fb21f44d144f5a48e1394097931b026106761bf819c87f3147c27a43f787f20fda31fcc070c7d106620f841886930b3c1a443a586de0e923b9c36f0ee50c8e34d83228f4f10043d3484d8bfa21325bad189075d2d9620f854f23090986113830a811b02341304b57803a016408d4b5581b2114c37c412d825a33025a8c17522c63e02187d16d061e07ea454d1f10ad9227687a856c836722a444e41a79e1a38840c28e8a833b06cc0d3819d1b4109ee30b827a95ef07bc132494f9dfa3cc43558f3292473b744a78e508c8b19144918af71bf52d3697086430c2a46224f4c9e91b512d1e2de8642968b371c72481ad1ced2cb632086430c2a16f2127c24f25c12c661cd8393065d2c5e0c0817e956f035455148ff84ca13ac47f80ae813302640fd48b3956e22ca585d18306752c2625b922d03171a4c2854081a23e182494a808082fb062c0be42838b6e0a0a55ac02f006638720c6c31f1da906060c08f611cc906060c0818d1aa923be55a88ef1c920c6c76b4923924606147324ab38a4a149c3f349e580be228e5598d5b031e37ea438c9e51146356a20cc4b708261064283865b10e12c1612d856c95ef06046f84ae59d1635d40c18e2094e7389474781851e2127e609c8a72869f0d3c7748ecf04fe) (ReplayFast.packedGroup 6 0x44e7a285c880cb0e4c1c6838b0226019212ed2c10da10196564825d159e2b343098ad1141e1844152867b1f2216940324671800e15f2309d22f1f2a2b3c5658ac515864bcc0b1897c84bb475456341138582044c1cb8393071a0e2c1cd82a5214e3d7412e8b328afb005c2ad425d843a07dc5148a270cf616943078f90843b3a640cf81a91cd61a146dc41ad843a1be2089c2c1071606b434f8b33072e0e4c1cd825d0b6e184c089857d16b5184e471868513e109760d686d90d42196c1c9838b07361aec87a8531224a09720d6c38b0db617543f9839b0726066c0d690f516720a2c2dc86711a9e04bc30985c90d3b0e4c7ca852501b2251458c4671829e184e00b85c9890a09ca2bec5a50b3a2d7212ec9a1127e2c6406bc25d01ad06b61c581ad00c912161a98756835b0e341c5839b0afa12145148a250b3e3edc2db81ad13e112162be8f5d071a0e6c35a81ad8fe61fc20cdc38d07160e6c023804500921f540cd8b3310761ad4443419b872e0e4c1c6838b07360dfc2e487d503362244022804700b6017444b85bd111a167c4f8419b8faa0a940d6836306ca1c74119819b126221ec24282870ce224720cdc2c100ba1fdc11980490c2624a448a81f70b3e1d5474b819b2711184e00e801b008a1adc0b887d0835b184c0d6885710a64e1c46988408c2724c449b938711a623aa0d6c233059e1a740fb86130efe1cf439d87530ec60c943fc8049008a4e5c0d68da28b93011c1cd8393008a235a0efc3ff087a077c005408b9f6641e41588389011617223c0c36f25a51dfe1d483af06fe40423b9c83717cd1d7e14181308eaf25645e59023172d1bce5c183df96f61b245c090d716fe2c8c8e483de8d931b2459186f306ca26a2379c6c916462b5c167838316fe19ec379910713511bce2fd8b7c8d932e0c1c5924316dd0e0600b855886630e144d140838c2a020a06cd0a70662036481189b88663275406cc0d92242196c3f9898081b31b2406c82cf06620e04379828722424b9433c89790d6e27b481290f324421f241738fec8de70e040fb82330c260b3c9c3875f27164c8c2d287cf0eae1bcc0d682888ebf0cc47a289ca8d93418438e43319e8a1b22041d2330c021ae41be91d9058246fc19880830069036686b80d88d93435c8ea86c88e8327cc4c4938713911c764af896d0d421fcc4ad450385821f1c94a85028df345b441746e782a2052c51b46d38da6044c52c85a914b51b4e52a8a0b14a51b363668d7d036a378a366c1a9033e35ea30dc16b0ebd168645592a720c5062600b861b0b42169c48886bd21c20f3c06684a5247a08c41c4818913b9168630d80170a76137c2d390e10b422774066924713ca0d2c0c4468d843e4192342c3a9026e0eba30dc01702ea168687083ce8b0702d427bc0af0046022447244a5894a0f3a25ec42d168d11a62d185828833186c24c903d09ed0af64048413250e3d8c25e411d82d61a1416683630d8600543fd85d1220903660b4912080334b945404017802e006423492c30a7e14f406c811d1326269c4d5938712fd047606c853d023a0af49a087af0f6a3f4497284b10b4219fc9c3896f059a443c79f8419131116860b5898d0f7244847a386cc891f4e1c4c542bd933a267c15e899a8833425436642bd8cfe109c1e485a926d6123a08ed1210cb61fcc4d840d9a5ca03640ba853f0a7a058c08e82bd08321fcc5b8938715a9106632d9120857b1b4c543411da242196c3f98b2081b314f429f817525ca036408e82bd071a106215ec16326061ed47e887af0ef212c415e8ae70b424bcc5388a150466159a2d0ca750d1a2c3a15ec16307064e1c3dc92bd141104760b193030f5e12c4890865b0fe6047453f828716b6158c2d08ae6823b2cdc9798b3081b344841be865b0fe62e542af80d9162d006600b811d0a7e4b9430082c106fa0ebc9578019057a1df401091fd12aa2d32369c36106fa39fa234c0170a7e11a2360c2cd02123e62234c37725921824120914723821df403482232119047600b853f0a7a157c0af811d0d81036635c80d922b618248908469156104760ba837d162e19148fe92e5003e0472360c9af13fa27ec4e889a302d64bcc4f744198562494200bc0170abe08d420c849723aa26ca20cc6c10da608d400b855f20c21b9c82490a7083214ec4de8981110a2652373d0a70906124481189d913b6275c4d487e313a91b4e36081748d9327644c189c3270e265a360c5a7002d1a065748bb903ee28e227ac38b136d10662a5939109ca43d420c812f0cb6280224ec4b72679106687a812f025610648404235846a157c00b86bb20c2412424e84a723aa185c8f6849f0a0605d4340449da0c2412427a853b093a114c36085a702ea04f2360d0a7071605d434086a1122612f2340c8a909c913d68309049214e152c9c8868123b6169c0ba84f48d034e44824838b02ea13d435088091f62104c7b244f5825e139211ac0170abe408c2488234894b422c066448585822fe214cd0490532164211ac235252e14c4066808510ba05cc0768188846b13d41e74189831206f43a040638da60eba00bc01713fe005c2af806309222702031c0630a96005c2af89dd134605ac11a8497138108d64d784b7098612144fd40638a96005c2af8063094e129424b836f20fe1abc1608605046a0ebc846892f09c9))) (q (q (ReplayFast.packedGroup 6 0x1740b984e5039a15542a8804909ea22941a081610a3e476c39b88bb16ae00041cc839510922a7418682d08093012c00d804900ae01640238045003a05cc27281cd0b422382024c05900ae05c40e6855500920114025847911c1012600d814f003a05cc022804b02e2016402b81cd0aaa11e42a880a30336012402d805d0d761f5445d84f511aa0d04350851f0a22476c39b8b5700020ad41cc839503fe0f3432c85c48683066c00388fc8337012c0fc80452026066c47041ff83fe0c3216dc6a508e9066e7d486170faa016c02e819b0b7a2bca168c86b10e908862fe834080c704e40314035a5ca00d20a7c14f106507e602c8057008a011c0e680cc82e340b402281f8829f053c41391d51035053e024814f05a2203a0a7c82d0faa208c2d2805b0c5601742df8049102607dc77140f987120e6c8f788f111ea11f2068c0f905b605c2055c6a30c3e3e8c88e93270442108c055852707722164039901308ee034425640aba23a108c7d182210d46187c99383bb2272053c03983cb08f202ac2f443cb877644e40a7911d0d46187c99384231f460884039849b22350eee88e84b7256613ec25b86610c3e05641dd847721f6176c1e543bb896e198488e83bb215618dc1e5d0570a8623021ddd30f22390ee688e8fa30442446a1c2c09b102a03fa1a0c4b1084e4272192cabf1526408c55343238a122ab425b928f21310c863b387650f9a1e1c8e9419d9d42067c73a406f80d601bc038819c85870e1451742ab819e014a141c4e521ea1b3205fc7830a1502a60548e5d21ea02fa102d0a720462802093c2830a02438205fc1a90c9d02b60a590f502560b64186406384160c6c1a0400d80c63a740068e43017e018c74e800d1c8633d40dd81bd1b7e3ba411880ad1aca3814093818f0409049e0318e9d001a390c0dd8dbf015a381407281bd1dd20e6477291ef052e3b3c18d81b3072a049c38d42a183ae497a102c3951dcd049e1748ee6801b052c0798e6f001a06d43778dbe8243099447884ea801b3bc40068eef0aa20482006c00d1c86011c28980170296353c093800d1c86011c28980170aa6081487a8e6f1aca2b4c7028749072a0e647738ee507ba1c643849208840b39bc67a8231036a36fa093c00d1c8633d409382311b7e23140da8e6e824f003472180470a26005c09382ab01e703cc8624127801a43d4721400d801a04860318e9c801b003405fc1b11cdd00ce01183bb11f500361908ef1001a47bc04285691c0a33d41188d65024215440ba8509071e27740c781bd1dce0d2c774400d99ea08c493e800d1dd611cc01982550a763bc2019c00d1dd61044161803308be0f5a019c00d1dd60b0c2a88eef06424ae47028eed19ea08c48f7927d1aca189c569803308720ee2019c40b01ca04d4017803f09124bc452887910e42049c19681bd1dca0e64774400d877e0c8c00693bd0aa23bc2006c3231c0a04d41618eed054233d400682311aca2b4c778855109da3bba006c2c31dda0c8c702813505421014019803f017e122497887910f1e081438b877b11620f441e582df03ca0034760918b03de3594012913e86470a2c190c1bb1b7d0a8621c843d05410b0e2a98ef085434dd46b2428b81da3f12056c1bb036236fc73791ef24fa02b42b4406380c6069472140638352067c6df8e6f01e6420c04281c100c605c2142c17302ea03e485c4281828e0a8210ec1cb039201ca101c4a7058507662ff81d90d8507e602384e483e728f41c38aec833b04ac58440d78136148c08b8a00814f36e418d8d9680cb2f348118b9a8003029c1cd800100ca0e2c1c985c90b72175406b40658d42066c1c9838b07361aec917857d0a4e05d4101869c800300041bf839b07160e341c9839700ca184c053819d204628ea0ced023033a07dc8538bba833b0b3c1528f3f0eca1d4c3b3873f033a2f1434d816b064a0a040d081751cb106765e2869b03e206b40ce8320814f029c10e81f300022fc40cd839b265619c45fd40a783f208740f9800103360e6c1428671002e029c5fd4285843a00045f841f9843a00041c581f8843b0e6c1c68393033607cc10e838b0c46172406bc6bb2386035c0ba8b1701b108769178f9504ba429c2be828b12222d942c141f383e643841c5839b02ea25020f9c38d0fe20e6c066853121ea066c2be83930c8a26d2053c52b0a520b1a000c2c100ca05ac309819b07260e341c5839b06fe1a7c00080a702ea39fa053c3650e390006032816b0c260b3c0cd838d07360a941bf82330ff21d9c3b28fd10e7e1e4c3a98787100e08742fb8611050a4cb47c586330c6a029c0f881f303ee166c206930900020c8c13986710d010c8e33d832320aa4bc210ec37f00ca08cc30982cf02d61fe47e88807050e19ec6079055043a1ad65d7902317d908764dd8613072e0e4c1cd90a71eba087441f81f717151a7e0b582cf054a172434f82330ff21d9c39f87930d6a0a1c5f19387181e272a35ac5f70ce218447c5863303e207dc2cd930917324e1c5dc469f8d3e19c4392469f942e0a1a309c2c10c2601941c6837f0d3e09cc509867b04663cf234fcae703361a7c559800685070a0c7f7469f8736066c2be46138c260e4c8ea825d15f9160e2c1888e8c272b9c032819b07260e6c309867115d648bc7ca8ae915c62b5499f8adc8ce3408c3384613960e) (ReplayFast.packedGroup 6 0x4c0a049c3770c12413a045c59b02c627044ee911d1309003e25880110012166c0e98b290d7a09040458571135e058c007853916e610945c184db223a024a007c6f1100a42440074093971a16745c7408b80222ca40e9808b135e12c4850800e811717ec00740118012074c045857501521e540088b79135e01ee2588876802302a43fd87950f120024045857503a607940f1857300620784166868b084e040c00884b1225e21dc39c8527099a10fc06282ed081e20c437b87052412025c03d92b68023109c47b89d117d244bc04a843f0122024c20680e30ed21bc489d84b3096a2f4400881110eee2f7c24640e38c12159c117837d04d902a605480e303a502a60e98009067a0b3404580310ae607942ba80a90f564c44345856309621c0408084b1084e1a2c418885b13fe1b2c40188010f161de421f912f0a4e133420680c50d4e49e2080c1d3059a1a2c2b184b10e02002404580a90f564c4421385730b36040437a857f13ea277488e89c08203074c04580a90f564c0c0b7816d059a1a2c2b184b10e024c4411782330e3a20c430487ab260612c421380090aea074c0f185730062078434581010442133420687990f1644bc04880c504d24824159870713f61dd4374859d095d040635389fc81533d343d58b79135e159c2e881048117022c2e880a90f5604045bc89af020b12c499a41018152022c2e885c703a60b34004868b01c61eac2b184b107921b8c881872d26221c0425c87c30d4e1e343cd843f0a4e031424489a481c73d343d589d106c24b7c1a240a9811608dc11c85c703a60b34004868b0f761c8c3a680a90af6110c88183c50782274447b816506c20bd417781050202086437281950dd9022e0e98009011612c40b48bd1084e27442b387690de204445d8408b8116074c3dd80a92206038c4e8410386c60762071d13b0ed6159a054c74d059a2de44d783610765022e0e98f4d0ace26bc0e98f4d0ace1eac9a089d0801f057c5c94009801214ac0e98563001e3d445b9862706de022a007c9af02c62de42588a2f0c22003c5948361058608cc2869329262e1b043a6873b0352177c144831d15b5003e0af8241135e2de40848b930a960d9c1b783151c2500260e9852b015212c439782ff0d16109c07180c508161ffc3dd87ab26061f0c3cd87390a4e0f2443b82d3020601e43e287510f0a05dc2fa81ab24121c1c38587030eea1d2c9a082e30012003c1da86fb07ce4a0c99181f504750b8e1b5865105ca0b8a1b5c68b0ac61c04354836b10620bbc0f186e88a63057c4d142e385c61602257c3e7076906ae258872f05fe1a2c21380e3018a102c3ff87bb0f564c0c3e1879b0a4e0f2443b81aa85a747740d5d209120a1c1a088c16b173e14e42578530815314ac31581d313a2058c0888be902be2d0c0ba836106fa39ec73e85450b6e448405486610aa22f444b18b9e822327440b186bf05a6161c2a58803095e1e4c5e88b9f0a622f845e98bd111e617d40d58b5f0ee60442298c0ab12c514ae2958be50c0a0b045cf900d17a514ae2958b8f0a620b049a98b728a632e1c295c7ff0f861e6c39c87bb0f564c0c295815f0c3514ae2d7896083a72a3455081d30ffe1eec3d5852a83a72a3455081d30f6214ae2a0930283a7166c55088510bfa0f24213887f11061f043c59103087e44bc10980c5081a14ac03d81d30e621ccc37b87070a4e025c3ca87ab140d14ae55083c90bfa1e2c8978427087e0314241885110fe220c2b193af0c5a183455e848d1fee17cc3c78ac10e0a1d8429387950f564824975452789620f2439c8141099913ae2758fbb002d148e5108a2d0d421fcc50f45118a9a1c7227dd01b09eb4e344ac44eba392452a25cc68920b21332247c4b90649122631e87a088e7218c21092e081a7034c2f8416996f20f7c8118b6c821f144c0b4810f0912143c4fe89fb13fe1f6c23989f48913149c29291d5008e4d4c4e044738156270222fd2b122ea0eba087c10f02d305a4853845e82d305a48ea845f8a3e12aa179c2330ce505a60b489fd204626f20b4c45f02d2123c4ce41698a3e0bcc0b4874108be0bcc0b493870cfe144c2b286990b4a11cc35687ef131e03648e285cb12f511ce34c845f05e605a49c3851308e6173c4c780d913dd11ce4d680d9135d05a60b4912113410bce28982f30fb62cca179c51f05e61d0222fc51f0a2627344e891d5139603644e790a70fb62722055c3ef015511162f285dd01a605f221ec2b100c208c409040d18002190200dc01b01a10e1600d8384843b006c10e4411803619c21c0c01b07010f4e00d857c8313006c0c44235803608d200bc01b002d0bf600d82fc87a3006c3fe43cb803611121dec01b0ccd0eee00d89188773006c1de434180360f4a168c01b0b650b1e00d8858856f006c93242b5803615da100c01b040109be00d88248323006c0c8426b803620820fcc01b1039066e00d881882e3006c40a414f803648aa039c01b04dd017600d880c80b7006c405405980363f0202bc01b0fd9012e00d82b68093006c3f3404780360b1a022c01b0fc900ae00d802a803b01cc00dc05910aa012c022929b008e015c00e801b03f21684051804902e61394921839b072a09aa024c04b008e0124284890a80b3012c02380490a12233a024c19b029e016402b804b003a006c022804700b6)) (q (ReplayFast.packedGroup 6 0x3b6c4578ec880ab01540058e4d020a07540d2c00b2691017e05c8d0d0462017a0bfc1bd1e0102e60a280b91e1605440cb8f108173002c726817f1e2205140a881a5039a033c6e592b909ce3c1441c8d6d0016393407691a11e1a04ec26180b8834b002c726814501da4684786813b2572139c78284c3051614ec6e59375017235b20cbc5531fe502e605c897682ff06c473f416d887215120a2c00b1c9a04160d28ea681d71054082924e8193051406484ed06a62942021c0c1035635b2005c00b1d4e4d440cf8e7f210a1a12005d0f50016372c0da81d28017002c70b8d0d046226640e9400b81e639fc686800b1ada08c40da8dca8017002c78680eb1e16102c70b80f31cfe039c183934f0986050401780c502fe494c21c83d71e12010c0b681b70f223c0424683990c563bdc0cb817714563b247a98f1282ff1c1c0b6c00b1e1a03ac785840b1c2e05043d1851b01e639fc38b932101ce0c1c9a7802f029606dc0da8f011b960e640678ef720324d8c19580591dee3c3410d8223044e3b6c0068f1326c60104061840f066503ae0b6814b1fe5002e00580558aa23c42005c14b1fe6438427f8f091e160ffc07980430a0234347f790f5004e03d470b802f03ae0e6c00680cb02fe3c14005877107323bdc075813f00a905fe0bf92f483af39fc0db8f0083ab033c52e40eb9dee082c10a82111db63b9c0758ec883a703cc73f41779dee08440bb8ec883833c4400b80a08357032405d8f111e1647fc6e541779dee3434105821504323b6c7738f13049a009c0bb41979c2e00c40f08ef720320c2410891a91022430a0cac4352589064e16c830a82ef4d6c918824d05b20454186416f8802101c78483b71e0903ae075816f07463bda075c22301d603b47f8828f051a06e20b7c327003e009c0eb8223077607ba0b6c5531e2105a619b939b061504a628083a4823b1a847d84111883e155429741058d4614ca081c3b708da113492f858f03ba40ec09441018456016206bc135005e00fc2009278816f43647d5814b24da4312054d1db0716408c35080a904e23edc00081750206172425b827302261aec080813301360e9426a82d900de429c06b83f30256008c05b84e521b2053c4788a9e820709cc05486a106be3edc811838b0203429c5d78bad15c23f9c59740bf896e13a487a80ef017d038e84183ae8153414c05486a11f6e292a054c0a90d423d5c291838b245228ca054c6a10152044c7ab8a4c8153028485386a11eae2924139860f0d423d5c242867b0b4a12dc19084d7142502864f389d3204626d2025c04b047a182c4b48267014207b400e4095821e0f4a049c9c120c21c744c090a71372024c44089bc812726fc06c89c0802b274c04989d7002a276c4ee8997015202544ec40a993ba024c4eb8617002a276c35d835f090e080c239939f03f2140c0f6821c812b260c830871d04fa4e7c1ef409381261c744ec89dd132e429c0b5898327162752049c9dd132e0e344c1817521bd02461c490eb0d7a0dbc21e401581b22772008c553002d003e00a8009012602a40b18175001e00442a38ca701c62eca007c009002a4dec9c68009002a127c04580a901261b3c837800f02c605d404a82c125c2093c6f292a9147a02446bd82751676161454b40e3894240c2054c093095502560078109152d024e35e80150012090435782c106de125496481ef044e1d145d9408ba2963eec2af4015812a022c00784b110a2002400a8c3713f6278c2fd909106ce42844008805077e1de43948163099e064c4ac8bc30a26070411a86fe802b003c04a8093011600542588009087217d405488b9117a2dac5168b691346216c30885a902120f1c15c84550c5e0aa41538e6c81530024007808b012602540548c3913fa271c1b3836f02c64dda054c4b10ac616a43cb8a1d0b52158c2588797163e18442d4856309621e5c2fa8851216a3e449d887bf1006200415282a9054e07843e087930ef21d3c3c382e10c62075444f92710eba02a41af89de8153194405484c90d520bc2054c62f055a191a04ac0150a62022c00a800f001204240af8b6716d2186c0ba85a916b214fc6f68e8d261e047a049c09302be005400480930d72128459d40938116005400784b10012024c5b38b6b0bea186c30589a310b6042484890a1100a0efc5ac87291676124438840938012182c1c4836f056228d41d3408b8116005454286bd0012128454b408b802a2a1435e8009141a057c560860b048229dc54b832512a64e0455c407b8a7e3a3a00ac33d0956003c0088015157a30dc2fd811c802b003c19e801100f61b3c004860b02d612c4428801515822584166808b0e461e540cb8193099e02440e08513002e38cc5e4408b8f563d3498a8104802b17d40b588510d8600543fd85d11e9a21a4814407b955e304460b85f50239004627a8008801f00240078be9271a1d5a007c00f16862a842fd89d121221fec7a684d715e1003e0af8be90bf61af455080090c1609044e8909110061f345cf84a1092a254c5218be517c216741b84009801e00242cd801117ca218c30c8b9e8023003c004859b0b3a10a45f0400f801e0f24258801103a601ec4d188770c364c643ca407b801e0f2421384b103a61a2c120808b0f621ebc37887c10ef22014881807b09a20bb4215809313fd022e00780090116) (ReplayFast.packedGroup 6 0x15432b82490fa60e1c506913501e6390202ac383070e148a022c0450052036c3a340458736011470c40498626064a022cde10746071a014c2bb039200a4022804905620e8406d83a3073608748ec805d0a4a450c037809304960152049c2b1073611a478e406f9faa434c003800515ce1964477405d805201148ec81c9009201bc08f83a10736155c163805d21a6010c32c817514e6024a02ec02923b201241d0839b00ba09240d2405d843a00a42ab841303920b1c02b804907362eac7be911303de040202bc2b500ba155a02ac0db008e09ac5d540478aae0b1c5d54045805207241cd8047058a066c7d485570a4a0ad41ed8baa80530e6c2a88029008a015402b8fa90201015e02a8045005215440e4804900de047c15883a107460e6c02b810124863f540058659028a1c3c08a41458306123c78f410183920124037811f05620e841d1839b08d2060c0d1832480af072408f8f95274e11a40ba818312f60d349089255003e431412f405584b2088c022804900de0e841cd805523b6015c86280250efa053425540578446087415880450aa2012428483e903de1fc48c7810080ab0ac48b68223008a0724024806f023e0e8406d83a30736450c02b91ef24224504057924300421df40a6871d02ee015202bc04500ae463c8a18101873606e202bc04922b10116037804907420e6c35e8057028a069c3318045044615ba022c3a10736154c12481a705ba040402280db0562092c23e85e506b206ac01d4101828a0e841cd806f00ae15440d382dd218a142c08041ab80fe0a120d3c39b222505161cd88e68203434c5d540578cc219d43348057020100a62a8806f03920e8406d839b04561ecc01486750cd220240a2810189820d5a014c22b01b607243d9810100920ac41d0839b034e05141248f4b222607ec0f7866b05ba166401d802900fe00aa0a2c22b0562036c0d3839b1faa07243d981010aa20124037811f074611a477c8e191e363c5478b8147099205120d3c2c10b6d054e0a98e5083473be478d86ab1e3d01be1cd804900de4eec0e4811901b60ac400f80af009e06e2037c2b1073601bc0d1924323b61fc48a181750371068e03783a1245e012415882c10345069649d800a8347053438e89fb13fe25ec31c810a8333198c1f1406f85760ac41d0839b01b6092c10e8529039242e4331866b0cea0b747d784f321a6154c45a806f08f22eaa0c9c1830649062e1ab82dd218906160ba8a7283072264175417f9d06061470c414d8d9e010a08dcd6f031e386202ac71d0662002c77c8edd1d0635bc70c820b05d20152024c04903920e841d1814d03060e6c32e83a30742012415881c901b605fc056846904be02bc00f811b061a08a40c986750cd6062c39b419388d202b44ee825f015e007c08d834c82ff05fc81f418387360e8c1d080ad02f30ac40bc417f8236095c0c9414da2ce1b740ba41158e3a21e41c3897c80930e8c1d08049029a0454158839b21ea2d4432e816f08d205e692187f1037105be72881b11d05053604d830d0cea12ec2a884f280930e8491782b10392036c1d1839b054a0efc080804905760b04858852902de0c34184830f0cd60b6412b90c50dbe05d40bc88b30016069c4ba86ab029905be06d81c902020e8c0248529073642c416083bf074248bc15882a509ce06b487a816f02f31c740bb8ae7130e184497d898c82ef25241c383d482df43d41d082b1074606b41cd800b02de053492187f1117d05be1d1894e829b0534296892282a70c6c76e414d96360d94567414587620532086c3a10085042e4d180150d42054a082c12b025e12fc07a8520820703bc1e581c280670edc019406380c634bc11840639d1e018c0bc40e788e21644222846a81af05544e2406381ae286c1ca90f50362018a072c6650cda142a06bca1b21ea06ba069c669096e1172031c0631a8d02e6211886080c7061c725405f83064c8202ac0e703061c6a021c0550016010c753400b834a343411880551ada030c773800b1c9a0e6c0bf405580aa034c005806300be235a031c00b01ae393202ac0d302060154786800b1c9a02e470b80e5026a00bc01f8ef700c63b6c08282f924f227e41a98f011e22005c9a481b1019e0a5c8458e7e820b3bdc02a8f0d0016393405c8e17026a05dc782934f0a321e7c3d0871f0e2a1384194919e8207015478680b90816101c207816f1e163c1478992bb116e112c48740d7873205fa069c0551e1a002c72680b91c2e039409a802f1a16034c26584c702063c2420080d70e2e1c843d192a5021645cc28d82cb0f2e16ec19682132009035e02a8f0d02063c2405c8e1701a63c440058e4d0f22043475381991cfe235c0d18f01026e003408280d7002e0d4a086cf11021a3c2c2a980a0821b05140868e7e828b002c0d88e4c821b120c02a8f0d02063c24200800b091a024c2848479002a47bc1c789dc8207015478680b901a63c449a784c307ae10e42258f0b0816040c10380551e1a002c72680b91c2e04d401787210f464a9427081450a35040e02a81c081a70154786800b1c9a02e470b80e5026a3434183810d0816101c207840102de1c4c7858f051e263c24226871f08da13840818edb063e0c6c7808ef701a60bf446b4145865a3bdc1d1800d0412085c1078edb1e260a84764405580aa0512082c209041e)))) (q (q (ReplayFast.packedGroup 6 0xd6c33583d107b206642a58a7313b900f601580d50052028c01180470482006c1ad866b05ba43141e893070d7a198c32a815f06b20e2c7d99211232e07bc969803d033209544368465175500f62a589428053011c120801b06b619ac16e90c5260e1af433186550cea0d641cc91971f6600ac305809f23ca0b443c0862103de01b411392111286065c92e8028803700ac06a8241247e012401e806d044e086c0f68a57277600ac35e823126ea01fc079804701aa09047cf801b06aa0e2c015807f02e603ec3a2860b048248fc35e806f0712016c24882510c520dd45d5405b8aae0a4429d8029881200a201ec02b01aa090491f804907ca195c8f4805a8053010c00681b3156a00f46e98dc51bb200a46c384c905d229b201ec03d017a06ec6f0845111a2141202dd13f005501260ab8399044a42c419d404780560354120804707324524858888b247d011e01580d50482011c3eb923f00fa0d6c8e380a51285011e0ac802b01aa090435e804706b24c1c1ad838b014a2974331866b0ca629cc08789dc808f01bc0159375008e056406a838b06a2295c5d180a50e8a24941f2865701aa02948ec8ba302b2295c35e823117fa147c34a829f152201240214047844e01ca015c17d075e09049b6817702fa011c335835506b6016c36e80ed00ee43ac13280d321ea00ac0f6815123de00340d9808517562fcc16380f8810b0b7c35185b7010a04e406d8f6f0eba06ec0268d371bba16ac41440db837600a2015c26503d623d44788ae717fa1a8c2db802b001a00a40dd80859cae1144369402b810a41d414a83ed005501de0be805b0dba43d413281ed0482011c335835b12d2036c87580d3075e47bc77e923d0a9208741fd800d1ad23b547238dc51df600b409d820c80b70904023866b06b605f40b380430482011c335835b20f205f41d791ef26da25a447a88f100b6037403b84810b12024c48780490201016e12080470cd60d6c0be83af04ca0c4c83c91ef001a016c021817f02ee09049b681a3030624e40c7892c80ef09049b68969095201c403b417f84ca089c03bd2c915ed016e6b48ed5034a01dc6e24047808e05fc0be824104ca016c0b3d3bb075d016e18a919706b6016c0f7866300da2c12023c04702fe05f4120936d11e20994983847521d630342db83af25721364799404784824db44788265008e059c18980d3a1d645b2023c24126da06340bc930704ca11d435e809b08c20b540bf817d12d2036c0ff90eb008e3d7c36981730a9202144f04047a60e09940f6817d02ee1af41d781512572034c26c8046831b09040bf817d05be1af41d793bb06b6198c32a418b83163bfa0bfc26511e209049b6817d0dba0c4c0b385b7031a3bfc0bf81a5808635a40c78e0c831b05f436e824126da05dc0c1818d034721ac55e418d82fa1b7413288f104824db4189816701b60634476848f03270d9c021418d82fa1b7413288f104824db418981670b6e010c6bc818f1c4d062e02182e91c4d060e08089fd065626420bfc6b712960a1a0bec24104ca076c1aa835b210a0e6483c817f02fa4394252417f82ee099447888f5048225a49b6883503b60d541ad87b702fe1a9432d90790732421435e89e5019a41d414a847709f20f4c050417f83b641e48b6839902ce05fc351818302b6446c2cb91fb0d26122c0c482a283070f4c5f9417f9ea609542cb417d8d7a026c2308fc5019905e6247896682ef23c41c593592171054e8738368829b1b740a2c2e90201037e07680df086d047e08f84ef1f56436415b8145121d047e08f839512061f7a0a2c9031435047e277851f14e63e7c261811f08721bfc9258448823f4dd4487411b86fa010a004c0091711045606580c31ae502ae1f780ab0a110406080897a821b043c2ad410192e6408c4b840b5816a18640be40c5818a077a069c66101a503ae27e80ea81fb056437340db8d7a25aa053c5ed0889024e2a7801080df0e9c00283a88083010413b405d803e03f2014c0a71b89002e2f7847d1765001600283a10736434c0ba839b000a00a406d81cd029605e2002c05d0742002c01480db0736014c00282b108d205d40bf400580de036c01480530742002c00283a30dba2c7c1b38a7680df057c1d080db0052014c005839b056211a427d817f26ea046a02ec0051321012671282e91df90016002815100524432002c3a107460e6c02e80050492011449182b10fa50116079818a800b0ac402e804500520e8406d83a3073600140e68a5d0296448404d82c1261e068c0248325128e23ba002c05d07460e6c77c83a100860174022802907420e8c1cd800502020ba453e4005808a0ba4037805d00520e6c1678093000a04540f8916d0fa63b2c01281cf218a394408687190e6a43e208ac2e91dba054c0fb914315723e8c54b40059faa001476e81f71555043617482a507ba20ac3fc83650ece0b0446d8aba812701741d083a307360402037c05d07420e8c1cd852300de024c0868511020306b4056815281270e84021804505d2448404d868f064a4e1c502406f80ba0e8c1cd8ef880bb0e8406d83a307360174158806f0086024c07990c5003e03d405783571daa39d46e2833f04fe148a049c39b07460e8402e82b100de0634723406f8fa600141248fd508d10176158804500ba0ba4086405d862e0c641d083a30736) (q (ReplayFast.packedGroup 6 0x72434a810481c300240ba865902c6212206dc3950aa2147c2aa86a10d760e2c087808b0309036674781b51bb502e60ac80b881ab0c9406a86a101b247543f99061214e24f406d938714d5036e0048a8314ce148c4408a7e81b30c9406a8a990d421fcc54740d5926a2a12009c36d0025034e82491410ac1022e0459195013603ba041c47909fe033203fc07f069600aa03ed14d061901ee073829880cb034c49f405f872201ba02bc39500850046320847f002101562ae8557095a178c0ac8056806f0dbc03683d2806b1b1436386490c96171c01b83468043108406e801c8033056c461400fa18a038a004c009001e3d140af84aa8013006431580090226476400b80930a7a057c1be92e509d605d4581842308bd0066004811323b2005c00780930a7a0df4972807d0582190c216808316e900260af811302ea00248ec8005012600641d68f4880334b940af800f23b2186c29e809300120014007837d006a09941138018801300248ec8005001e10e40af86b926ea035492a837d0c12448497285f90042234c94a85c90d66024c30d86430033212403e400f9e8a0154972892723b2003c00086010c2e097423f8395002d003e8e4892701b24764853815f02ea0e3400080650032024c02f81630b6e003c4248c2680cb249c032851700f5019600491c901b2476485384eb02be05d4000801923aa2a7c04985b701b6005c581851302c6019442f8b3e81b7175400491d9087215441ca8f3b155a431400f925511e101ee00491c901b24764853815f0002006403d8017010a0e5412e85b726c62e544268a0680f7429c2a78007112612f40328b4880ab00240b691d8801f2cf454d8bd501b628fa004c15f0012003c02a901b0b9203640ba816300f5036e1b083e080ab036459292e506fa2a241b08042801f00245c4901b0012003c0af85c913de05940ba807a801f00240af8b608013057c004805516522d6430393991f0a003a02ac0db00aa442c2ea8a9f1645015606d8a7900321c9c56190a720c201541958b330cbe148a06dd38d022500260af80092586036c06c901b0032429c2db817500ca16a40b08e9080cb2b9c9c3806481b74b0c97280d9214e418406d83610235036e0bc8a6914062a2c0b093888013036c070837d11a60022070c0db02be03843128f5081c32e1c06dd01b001e026c1bd86d70b91034e197845311f1006600c837d1f2a09ca00ccf4501a600640af899e8033057c0698b2701b60b7c00c40db9682058c98187af0ef20c94084873916b9034e08d80d325ca0c92069c36101b227f204fc5e1149d017e57a805f23aa2c32046c3790085017e5808b13011a0dfc1c6838b142a2b2c02f8b1122424e348e4867915b21934577405f962602341c68a1507162b2c2fb936900be29c2046cb1323b6490c56f405f86f2010c1b289868027004c046809f05820eb402f80d306720572069c08d0026034a04fc013011a027c069c3810b91027e16a80130582190c034808d05aa004c1d6835b0c8612b430291bf1d0223c411f861524f601fc2de9157082e0ee2034c07100d2027c41e408d85aa004c160808d075a0d6c0768fc505aa004c160808d075a0d6c8bd923d0fe9027e00e820104c1023606982c1085a0b540098643095a026c35e830d107a056c00e808d054613e404f91cd1765023616a80130582190c06983ad06b6026c35e808d0aba134c7cf858d01fd023600982c1075a0c0c06982d50c8620f4216830d02b60074188835b21d6147c25686bd0aba4734269853b20ea3e7c16d80e10c2a0232069c2c105aa004c1d6835b0c8612b404d86bd01a60c3492c84f9239a421487590750199034e0aa92b3247a157204cc339066e0072009c099002647b45f94099802647b424b8baa8027004c12082d506b6034c253849b0946478c04c8d4f0b92152419140d381320b54120835b1a9e004c069833702d21b7495c8ff3032e125c19140d381320b54120835b1a9e004c00e84130a11026619c865702a23f7a02fc2d506b642140a486dc8027107c16a805f061a056c1888225003a0374009819b0d7a09bc29a81290199017e20f815500be00740cd849b113647545d9405f85aa453c0b44029800a0e7c0e5839900be15ac43e809907320e7c002815718520914014833a8133092496e82d50e3a092c1e1834e80bf055c002839f03960e640698337043a0fec16f8d150086003404c80491ade09944fd80c30602386406d916b0f4203e478d899101f639446a78e83241244c402f40fb824a146428d938702a503e629485250846044433e40db828204d478d8e510a4a438204cc23100c21c7404c834e81a73454069823100c21c741a7821f0131034e090826511e220d438e916d11fe0d3a05ed0f5123d027e25b8520810b055c01e4081800a003203ec00f184101de8539023086501ce5529023152101b6002801a80b70a6c954829c807b0cec02d8069044a436401e839f000a1ae45858f950102028a02dc39f0086087c86c822500d20e7c1cc88350f5a00149ba923f04623e54120823d00b500f610f839f073200145858f4b007a4844021805b869e1532024c39f11e22bcc17e92e0807b0e7c1cc8005044a087c0ca402980d21a3200dc0470056035412086bd00360d64983835b0716198c33582dd02be195486280290146008c01e80710482) (ReplayFast.packedGroup 6 0x191405190f509c902ae09b8393000a02ac4f288c5000a0332055c005026e43d406640a38526484204fc397000a3a840ce81a9026e3712044c0630296073406780ff01b1018e07f80a280c32fcc0558bb280b7210c741405580aa0e5487a884502dd0156021803d84620d7c01e828b162d00f602a8231007a0a2c0d88d54807b033c15580190516001402a803f046200b40c380630aa600f473a8e8915a600347458147042a102c4fb8505098609c4023919480af4b6c057403d82a200141af803d0602099202ad0f504620a2c6a481871c61012606790c5008f007c057401d8eb20cd200cc0050aaa15440e580470032147c00e801500aa01240c2839502ea249450d80b904a6016c8a192110371015600c8529043a15540028643044e01541ca8e8080ab011c00c85510aaa015428f8015000a190c294821d0b6a01c40444049808e006428f801d0a5208740248bfd00ae01c2024c8ad02490066030801d0aa21554002801902b214cc8fd8423083624940068f2f1dfa38947958ab5042a0122030c551021e011c9e2404b837e3682024c13f0fd1011e0028046803300642a8800503960e641cf807102aa00a404c8525003a011c0c2401995f20b24030809b00920e7c0ac910d00320e6404f804b01a23f5481190db22820d3a068c5a301a1012e0c890f121b6012a068c159221a00343218d151e323c7c33e81270196103410b8ae71ca200fc886800d0246295c1578d6e813f003404d864323b6027c68a8f191e3e19f409380cb081a085c573884b109e39440919070813f026c23486bd21e23e0416a84f923de4a6c0f94061a1ca2972024c1590dde0e641cf8060803308b40a480cf084605640a7853700320ad41cc8049275a0e7c19d81fd1faa1a8c25b809f05ee099204fcd15013e11a2024c22d02b2108c15a814f0091011e1b78046816704ec2ad408d871601c2045c28d01e2465c1c840898aa2056400e8533023e1fac8e68baa80d701c428f806a801f01bc01483aa800f001c139808913f9001e003808b06de003c00382a506de00ac00d9211075e4c1c84280cc811703bc029c0b3000f022c0038b69163a058411983491fa203bc40387ca800f001c139400f83260c92003c08b01a202340298007064a0d9c021839508222cda003c053054a026c1bc80070d761a8454f800f00d605d494a82fb0c8902361b28639011a0c92068c1132046001a045c08b14c602ce04482728117286407c852306ca18ec86540898716014a03cc397001900ce04d8126800f27646008007050e04447db803316962bec1b284d71fa2201c80f8bf4800f09cc03c8c0100e2001c02b83d280ef01dc006407982220d941b38b4b064a42fc6004077800201c2039c2d905ae05c41db834080e3417c029cfa92486476c5d391db000e490c03891db0dbe014c019817480e3034c8a0801680d7003c1e94053827a450c0dc404b875647bc1a740338cd60e2c8894027804e021c0448fb5239a4502013c0af26ce3ed42f791cc803b00740358151039614d200ec0530aa2155406b801d08ce2224379401d803a014c06b85510aaa00cc01389b28067105401983f507e21bfc22d88cb11b2187c2fc402788b611e2011c0790d0500760298119000a008c2aa8551003a01bc04283010132106c828401d8aa215540028023003a035c07e401d82a204640598005004615442aa860b008e037c2188027003a1a4c13585290836108c97b91951f764be4940842f0bd60e140258ff10b2e1a940038ba6809741845d5402782a2046400280230c1615442aa8071004e012c9628fbb0436138c97c9128804f0014305804701be0e642a8855507221aec00390a701a240bc1fb8163004e046c0398e70804f182c04d823f03da099485681028047009c9ba843b09be008c029402782322e8c01383ad16c500263648008804f054452e80a5004e14a400e811900ee089c1324077814a2e8c4928a5d014a009c2948ba300ee2ff4853906109ee450203bcba700ee2ff2013cba302a2459c8ca80271a5e018c045925701d6190c4928479174d0576830924322810466052811923e23a3c03184c48233054447440fd838a4a02011d24701fa008c900843b0fe903f692391f101fa10ec27240fd804647c4051ce5503623a3a011c51f0aae156c06e80fd0146008c00f8119013621b484c4045802e024c00281c9039605741b6865d05aa011440f8b510a1222d48ab415d82ea05740b185b11d0505760ba809b096e058c7418849037a38c487a90c509e6009c00f841d0779056e00791da80e721ac0394155810a00a2001c2e90005054e12290b281a3185c06841498846056c00e414181fe479406d408f848e023a004c009180504ee00482348273002449d413580121caa099c0090e1d04a60048a64824b002432c4121801204ca08ec0091f0d046e00490dc822700245e2411180122ffa07fc0090a8d03ee00489fe81f3002453040ef801230e2073c00917f5038e0048bc081c3002461b40db8012152206ac0090a92152c28f80168077054441c910d26d9003e06a811d214e408c06d849d0b162a7c00283950732003c05690f5004e009400f84ef07e614ec038925503de00ea06ac00901b6429c81191d50d421aec002838b03920e541cc82bd0116038c8a685b7061a0354021865901c21adc0c540e38012))) (q (q (ReplayFast.packedGroup 6 0x422c28e404181e60d748624013909206c44b2400786e609047c0800100364c1c12083731f020004003807f02e5001e12083731f020e6400990eb00f2001c9839085064e169c04d86bd01da1184386869703c216044f789e50462033201dc37906de002201cc39100de0de400440318012035c1bc806d1f5643640188039156e0c24186866f01c2017c12840398062002406b837900da08fc86c81fb1f5602ec47885ed048619dc01c80dd102e02641dd830d02f619ac04a839108d22d1413c812906ca148a01cc00906f2035c01ac8f1017100c600480d706f2054401d8ff301a5009e8bc908280370dbc00d8002801305d40298043006a00c40048081004e094c131825b007201dc06d804104620604272804f123601a430e89531765010600486e08073002404080390dc208c201cc009010200c40268027017a139201ac0310012020406b8039009a01041298035248e175a01ac04d006a113c0598bb2809b114c06d40398062027c057808b176500c600480770062005c049804d007249840284039809a01dc0048017060a024c013803912350136018839d00e900e601880770012498400b403180121b8400480770006020412d80930462031c141819d001a085409f818900ee009c0498009002e0c14490804d005e020401880d5010610e422c803925e205842028e848103009c004856d0012013c1e74067908e0142020c009127e009a004c053008600241ca8011802236840db8dce802306d40df8e828013002403b8005008217642f086bb0022019c06d806b1765010600480530086033c036839501b202d2004c05300860e5400488c7046100260298043072a033c0138009039a0aac0a58845069900260298043010200141ca8077019e029401380850aa607240ae8041009e3eec02a84e70a7603946298008808304541a6895d0fb22b941e681b7028e102c6f88d55005e010473580d10fba3a1c0628e8480ef46d4013407580a6010a02fc07500bd014e013813300a6037c0904053804e04cc029813908220482029c121004e021400c813900e20e340b180771d1639d485380530d5601a4748403994f6042459540278142042c08080e306c61a1c04b8039059a05ac054871d06621fe47e888071e6e26bc01389c08153025c43e810b02d6040407183630d0e025c01c90771fa2201c79b80a9135d038e07d80978072025c00a4039814200e400a815b01c500e601c80a081c7042c08082cd027221f407d86870bee05ac84f40ab800200aa013c0d7011602aa00ec0270039011631580448027004c00e403b80760072070cb2d00390046008801c81bf4d5c00e40b5816a007206cc4190039035e160801c806b00d400e40d3875a0072068c62b0e850306256801c81772d8c00e40b9a37e0072059c8a7003902be9ce801c81574e9400e40a9a0de0072051c4990039027e970801c812f475400e40959f6e0072046c62b0b7d022e30c801c80eb185c00e406d8c0a0072035c493003901a631585b680cf190400e40518c860072023c12f0262019c02340358d7600d201bc36f00d900d6301827a8063147c059401d80a200745f28bfd0062147c01b8035003b0074045403580d601a403a8b670ff61eac7a685b1068900760b58069003a00d43fd87ab1e9a0d0c1bf807117da48a45d7406b93f601ac054801480d3023400e806906ca0cf404a806b80a2272c0358014812b007403483650141023600e806906ca27ea045c08b175e2d4c0748bec81170144046808b167d01a6028806916ce2cfc5a9808b80d62d22034c01d00a2022c5fe8be500d207f48758c2b050e1bac573408b811a1ad203ac01d203e3082034c01d21de27ea028c069006201c41bf8051003a275c046838d169229141b282f280d301445fe400380060eba028c051098601d403484dc80eb01445e1406989622b9c028801d050e43dc4fd816300d22af41b382cb10d617342e1859480d3014457390eb06da297c96485931856130c00e930718421bf42f392cf0b3e07843e487a90af101461438ae7270e408c2878b348073025400a40318d6a3042010c0690041007607380e12046038a001c06f000300e401880010726000c09b829300a21fc400f80870f7a04c435e835b04b211043584003800a0e4c021809f015600e41588001072e000c87a8391029a37ea001c1a9013e00146d88143009a00e4018822301560e4c02182b1057e095c4388d3722da36e410580751baa22546ec90f51b0e0ba4437800322d6145400e4075813e00c4158916d1b72082c12b8d37000a21c41608db1028602ac1c9804300ea361c174804d10de100c1fe8ddd1ea6374a03ad0f50073001415882bf094900c6055809f0726010c1cb800505760b0405c833d007201d4026808b012e050c05d8031014605146ff40a3a1ea068471e4031808600c4173821106d21db43ad87330df60cd406981e903a20fec2d681cf0b8229bc7714097808636d417383690eda1ccc06981d1039e29bc6dc408b80863a5417383690eda1ccc06981d1039e29bc74c407581720e5c01c833d057e0ac4055809f0726010c0008005026e02bc051808b00ea025c0688e950182357204bc0971d2a067c733409785ce0da43b6876f0e661c240e880971ac1034e173821103cd0346173810081730ac4000839081570e4c00280ab162e) (ReplayFast.packedGroup 5 0x64005803100120c340138055002900c61c48056804f0e541cc90ad0056240200bce750086002c0018da1037638c487a9143020a0fe41868df108f20ba454b40139d1e000c1cc80050026000c0028007012600bc0068e8901960e5402180191d16072c0e48027002d00be74480670019009e04d800b000643d40e184d91c6202fc23a81bb002a00f46d04017873239d4002800d042a0e541848df127421e74015802f00b23a1c7188e8509921e9a009c01b0011002e65686bd0d76186a001c6e1000e0f4c00184e5006600040044003800643d41e740038462001c005809308c6000c00380930219002e0018231000e0e042b6810e800708c40058009000624cc01d80aa8007000c00390e10701000e00580090162000c00980170712011a00bc007012611ea009d1371265002e003800b002615641188463002a0b5400b893300f617749824017801608c4231801521d6011a009c00b0136049c23d400b879e001c0198016800f009c0008013000e00d4018800b21ea00dc026813d17e603fc06d8009013612dc81983a50282111c039808f0721013601380ff01b600d401880010012026c003801321ea2fcc5d984b720660e94283845700e6021c2204037804e03fc01a803100020024003801321ea026c102875e806b002c01a85d7014219a401880010012026c005800721ea050444e4035800e002c00990f5046215b405040318002002404d80070026049a013c6d50017001c86c8fab029602dc40b80270b4e00ec09580f506b617940054027800e052c04480130012026c0138669096e174a013c007002602240a580b721b23eac40b8027001100ae1cc83950159009e013809b21ea2fcc5d9803308f2433c279812b07f2036c00f8072804f026c08240138d7a19b4004802b004e004c0444027820e1aec5d9802b08de00ac24186bb0cda19944f38bf30a0e009c035809d025a04d4032402b8d7617ac2f086bd000e219c64f8bf31766232c23b84ff194602dc64880c90872009e06d8d2e800f018c00083cf21b2001c33286bb10ce320c0dd8bf318ae22840678b088027026c7f98ba3022e13cc00984f0800f0f3c000800900c600ec0038ff31746045c0ab830d1f5e0664009c44b01b5001e1e78fab000a43640038013011a429c0304007879e00ec00383991f5643640008009004e00ac15b883900fa0052015c3cf000a000406080a30061009e1e7803b000a00d2003c3cf037201bc0678aa2800717942f78153048a029c23b40018d7a013401d8001005608c401b82410006001c01384e4800f001c01b803b000643940268389210a1292026c0370076001c7a580910d22)) (q (ReplayFast.packedGroup 3 0xc00981b70362002c003801104623944038800521ea0d3401d800e802f3d2c00180050732006a00ac38b02b60052009c01300b6004c00b804b1d05005e00590f5000e004c0388003000a072c00c80170012026c01d863f015a43140148099004a007c07a80f700ba1f7c1f593670b42024c8f9811d008a007200bc049048a0102009c003072a0e6400280070396072400c800b002619ac7458e75001a005c2ab802721ea38c401f81bb1b4208c40188d55001200b4061802105023a42013c0431cea0c346f88a730289005e00180050732001c1ca80130cd6196c0e48093005e005c3358003072a0e6400381cb0392) (ReplayFast.packedGroup 1 0x102ea000c00b8009001e00ac001800f072a0e6400b8005000e004c0d881b50016365c0068e47008608c46a48187002a008c1388038801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25700 : (runProg 6 (evenMask 217) (s25700,get4 s25700 0) p25700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h45 h46 h47 h64 h78 h79 h86 h91 h96 h109 h114 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u47 (R u45 (R u15 Z2405 15) 45) 47)
  have u43 := (R u47 (R u45 (R u15 Z2414 15) 45) 47)
  have u39 := (R u47 (R u45 (R u15 Z2416 15) 45) 47)
  have u63 := (R u47 (R u45 (R u15 Z2417 15) 45) 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s25700 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u91 91),Z5194,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1827 4),(R (R (R Z5815 u43 43) u63 63) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2781 117),Z7098,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4310 u63 63),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1150,(R Z5337 u124 124),Z1150,Z1150⟩,⟨(R Z2029 u111 111),Z6170,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2950 57),Z7368,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z446,(R (R Z4610 u43 43) u124 124),Z446,Z446⟩,⟨Z1328,(R (R (R Z5488 u48 48) u91 91) u114 114),Z1328,Z1328⟩,⟨Z2225,Z6526,Z2225,Z2225⟩,⟨Z3359,(R (R Z7740 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z655,(R (R (R Z4802 u39 39) u78 78) u91 91),Z655,Z655⟩,⟨Z1564,(R Z5678 u43 43),Z1564,Z1564⟩,⟨Z2623,Z6891,Z2623,Z2623⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4030 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R Z5226 u43 43),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),(R (R Z5859 u63 63) u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2845 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z4368 u63 63) u91 91),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1179,(R Z5381 u63 63),Z1179,Z1179⟩,⟨Z2071,Z6274,Z2071,Z2071⟩,⟨(R u121 Z3037 121),(R (R Z7443 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z493,(R (R Z4690 u63 63) u114 114),Z493,Z493⟩,⟨Z1363,(R Z5521 u39 39),Z1363,Z1363⟩,⟨Z2270,Z6654,Z2270,Z2270⟩,⟨Z3425,Z7803,Z3425,Z3425⟩⟩,⟨⟨(R u15 Z710 15),(R Z4824 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1646 96),(R (R (R Z5718 u39 39) u43 43) u48 48),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2669,(R (R Z6931 u64 64) u128 128),Z2669,Z2669⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4216,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5273,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1948 u46 46),Z5974,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2909 u128 128),(R (R Z7226 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z4474,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5417 u63 63),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R Z2131 u109 109),(R Z6336 u46 46),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7511 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4714,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1469 u61 61),(R Z5548 u124 124),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2391,(R Z6744 u46 46),Z2391,Z2391⟩,Z3543⟩,⟨⟨Z758,(R (R (R Z4858 u39 39) u63 63) u78 78),Z758,Z758⟩,⟨Z1718,(R Z5748 u39 39),Z1718,Z1718⟩,⟨(R (R Z2718 u114 114) u124 124),Z6983,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4270 u39 39),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1121 86),(R Z5310 u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1973,Z6094,Z1973,Z1973⟩,⟨(R u121 Z2933 121),Z7301,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z384,(R (R Z4552 u39 39) u63 63),Z384,Z384⟩,⟨Z1290,(R (R (R Z5457 u39 39) u48 48) u91 91),Z1290,Z1290⟩,⟨Z2176,Z6442,Z2176,Z2176⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R (R Z7629 u46 46) u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z4777 u48 48) u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1506,(R (R Z5576 u63 63) u114 114),Z1506,Z1506⟩,⟨(R Z2506 u128 128),(R (R Z6817 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3589⟩,⟨⟨Z864,(R (R Z4884 u48 48) u78 78),Z864,Z864⟩,⟨Z1765,(R Z5782 u63 63),Z1765,Z1765⟩,⟨(R u117 Z2743 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R Z5205 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),(R (R (R Z5840 u48 48) u114 114) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7119,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4334 u43 43) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1155,(R Z5357 u114 114),Z1155,Z1155⟩,⟨(R (R Z2052 u39 39) u48 48),Z6206,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u57 Z2954 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z459,(R (R Z4619 u43 43) u63 63),Z459,Z459⟩,⟨Z1335,(R (R (R Z5493 u48 48) u63 63) u91 91),Z1335,Z1335⟩,⟨(R Z2237 u111 111),Z6562,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3376,(R (R Z7753 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z663,(R (R Z4808 u78 78) u91 91),Z663,Z663⟩,⟨(R u96 Z1581 96),(R (R Z5697 u63 63) u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2645,Z6901,Z2645,Z2645⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4038 u78 78) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z5232 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5864,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2857,Z7173,Z2857,Z2857⟩⟩,⟨⟨(R Z304 u39 39),(R Z4386 u43 43),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1192,(R (R Z5389 u43 43) u63 63),Z1192,Z1192⟩,⟨Z2079,Z6286,Z2079,Z2079⟩,⟨Z3062,Z7459,Z3062,Z3062⟩⟩,⟨⟨Z523,Z4696,Z523,Z523⟩,⟨Z1396,(R Z5531 u63 63),Z1396,Z1396⟩,⟨Z2279,Z6682,Z2279,Z2279⟩,⟨Z3456,(R (R Z7817 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R (R Z4840 u43 43) u78 78),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5723 u39 39) u43 43),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2677,Z6936,Z2677,Z2677⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4234,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5293 u48 48),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,Z6002,Z1959,Z1959⟩,⟨(R u57 Z2917 57),Z7248,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4509 u63 63),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1235,(R (R Z5424 u48 48) u91 91),Z1235,Z1235⟩,⟨Z2151,Z6350,Z2151,Z2151⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7530 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4726 u63 63) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1473 u61 61),(R Z5555 u43 43),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6763 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3555⟩,⟨⟨(R u96 Z803 96),(R Z4863 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1729,(R (R Z5752 u39 39) u63 63),Z1729,Z1729⟩,⟨(R u53 Z2728 53),Z6999,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4286 u48 48),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1125 86),(R Z5315 u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2004,Z6106,Z2004,Z2004⟩,⟨(R u121 Z2937 121),Z7323,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4569,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1300,(R (R (R Z5461 u39 39) u91 91) u124 124),Z1300,Z1300⟩,⟨Z2181,Z6458,Z2181,Z2181⟩,⟨Z3321,(R (R Z7659 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u45 (R u15 Z614 15) 45),(R (R Z4781 u78 78) u124 124),(R u45 (R u15 Z614 15) 45),(R u45 (R u15 Z614 15) 45)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z5585 u63 63) u124 124),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6838 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3595⟩,⟨⟨(R Z890 u22 22),(R (R Z4889 u78 78) u114 114),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1796,(R Z5788 u63 63),Z1796,Z1796⟩,⟨(R u117 Z2748 117),Z7058,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3987 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),(R (R Z5211 u39 39) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),(R (R Z5849 u48 48) u63 63),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2810 53),Z7131,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z228,(R Z4352 u91 91),Z228,Z228⟩,⟨Z1162,(R Z5369 u39 39),Z1162,Z1162⟩,⟨Z2058,Z6236,Z2058,Z2058⟩,⟨(R u121 Z2979 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z466,(R Z4674 u114 114),Z466,Z466⟩,⟨Z1339,(R (R Z5497 u91 91) u114 114),Z1339,Z1339⟩,⟨(R Z2241 u111 111),Z6594,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3388,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R Z674 u46 46),(R (R (R Z4812 u63 63) u78 78) u91 91),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5706 u63 63) u124 124),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2659,Z6907,Z2659,Z2659⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4047 u63 63) u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5258 u39 39),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1907 117),(R Z5868 u63 63),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2880 u64 64),(R (R Z7187 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z329 u79 79),Z4402,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5403 u114 114),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u57 (R u45 Z2089 45) 57),Z6298,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R Z3075 u64 64),(R (R Z7467 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4700 u124 124),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1415 u32 32),(R (R Z5536 u39 39) u114 114),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2291 u124 124),(R (R Z6710 u64 64) u128 128),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3489,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z4849 u39 39) u78 78),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u1 Z1663 1),(R (R (R Z5735 u39 39) u48 48) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2683,(R (R Z6945 u64 64) u128 128),Z2683,Z2683⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4242 u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1108 86),(R Z5298 u114 114),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1964,(R (R Z6026 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u57 Z2922 57),(R (R Z7264 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4533 u39 39),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1250 57),(R Z5429 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2161 u46 46),Z6394,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3206 u128 128),Z7578,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4731 u63 63),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1485,(R Z5567 u48 48),Z1485,Z1485⟩,⟨Z2493,(R Z6775 u46 46),Z2493,Z2493⟩,Z3570⟩,⟨⟨(R u1 Z814 1),(R (R Z4867 u63 63) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1738,(R (R Z5760 u43 43) u63 63),Z1738,Z1738⟩,⟨(R u53 Z2735 53),Z7014,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4294,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,(R (R Z5321 u91 91) u114 114),Z1129,Z1129⟩,⟨Z2013,Z6126,Z2013,Z2013⟩,⟨(R u121 Z2942 121),Z7343,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4579 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1311,(R (R Z5472 u63 63) u91 91),Z1311,Z1311⟩,⟨Z2185,Z6486,Z2185,Z2185⟩,⟨Z3337,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4788 u39 39) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1530 96),(R (R Z5660 u39 39) u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2572,Z6861,Z2572,Z2572⟩,Z3603⟩,⟨⟨Z917,(R Z4894 u78 78),Z917,Z917⟩,⟨Z1813,(R (R Z5800 u43 43) u48 48),Z1813,Z1813⟩,⟨(R u117 Z2752 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4014 u43 43) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z990 4),(R (R Z5219 u91 91) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),(R (R Z5854 u114 114) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2835 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z250,(R Z4362 u91 91),Z250,Z250⟩,⟨Z1175,(R Z5373 u43 43),Z1175,Z1175⟩,⟨Z2065,Z6254,Z2065,Z2065⟩,⟨(R u57 Z3001 57),(R (R Z7422 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4682 u114 114) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1347,(R (R Z5505 u63 63) u91 91),Z1347,Z1347⟩,⟨(R (R Z2264 u43 43) u48 48),(R (R Z6628 u64 64) u128 128),(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,⟨Z3417,(R (R Z7786 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4819 u48 48) u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1638 96),(R Z5712 u39 39),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2665,Z6917,Z2665,Z2665⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4198,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5265 u39 39) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1924,(R (R Z5872 u63 63) u124 124),Z1924,Z1924⟩,⟨Z2904,Z7200,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z335 4),(R Z4417 u63 63),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1217 96),(R Z5411 u63 63),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2117 121),Z6322,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7477,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4705 u63 63),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1432 96),(R Z5540 u39 39),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6732,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3517⟩,⟨⟨(R u15 Z722 15),(R (R Z4854 u39 39) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1692 65),(R (R Z5744 u39 39) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2714 u114 114) u124 124),(R (R Z6970 u64 64) u128 128),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4250 u63 63),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1115 86),Z5303,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1968,Z6044,Z1968,Z1968⟩,⟨(R (R u57 Z2929 57) u61 61),Z7294,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4540 u39 39),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R (R Z5448 u91 91) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2169,Z6414,Z2169,Z2169⟩,⟨Z3255,(R Z7593 u46 46),Z3255,Z3255⟩⟩,⟨⟨(R u68 Z590 68),(R Z4772 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,(R (R Z5571 u48 48) u63 63),Z1497,Z1497⟩,⟨(R Z2502 u111 111),Z6791,(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3582⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4873 u43 43) u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u114 114),(R (R Z5776 u114 114) u124 124),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2739 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4303 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,Z5328,Z1135,Z1135⟩,⟨(R Z2025 u111 111),Z6146,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2946,Z7356,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4599 u43 43) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1317,(R (R Z5477 u43 43) u91 91),Z1317,Z1317⟩,⟨Z2217,Z6498,Z2217,Z2217⟩,⟨Z3352,(R (R Z7704 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4796 u78 78) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5671 u63 63),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2582,(R (R Z6883 u64 64) u128 128),Z2582,Z2582⟩,Z3633⟩,⟨⟨Z938,(R Z4899 u78 78),Z938,Z938⟩,⟨Z1817,(R (R Z5811 u43 43) u124 124),Z1817,Z1817⟩,⟨(R u53 Z2756 53),Z7080,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u91 91),Z5196,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1828 4),(R (R Z5816 u43 43) u63 63),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2782 117),Z7109,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4311 u63 63),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,Z5338,Z1151,Z1151⟩,⟨Z2030,Z6172,Z2030,Z2030⟩,⟨(R u57 Z2951 57),(R (R Z7369 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z450,(R (R Z4611 u43 43) u124 124),Z450,Z450⟩,⟨Z1329,(R (R Z5489 u48 48) u91 91),Z1329,Z1329⟩,⟨Z2230,(R (R Z6530 u64 64) u128 128),Z2230,Z2230⟩,⟨Z3372,Z7746,Z3372,Z3372⟩⟩,⟨⟨Z657,(R (R (R Z4804 u43 43) u78 78) u91 91),Z657,Z657⟩,⟨(R u15 Z1565 15),(R (R Z5679 u43 43) u63 63),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2634,Z6892,Z2634,Z2634⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4032 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z5228 u48 48),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),(R (R Z5860 u114 114) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2846 117),(R Z7168 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4378 u39 39),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1180,(R (R Z5383 u43 43) u48 48),Z1180,Z1180⟩,⟨Z2072,Z6276,Z2072,Z2072⟩,⟨(R u121 Z3039 121),Z7447,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4692 u63 63) u114 114),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1364,(R Z5523 u43 43),Z1364,Z1364⟩,⟨Z2272,Z6666,Z2272,Z2272⟩,⟨Z3451,Z7806,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4825 u63 63) u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1649 96),(R (R (R Z5719 u39 39) u43 43) u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2670,Z6933,Z2670,Z2670⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4218 u43 43),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5276 u63 63),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1949 u46 46),Z5978,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2910 u128 128),(R (R Z7237 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4478 u43 43),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u86 Z1224 86),(R Z5419 u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2136,Z6342,Z2136,Z2136⟩,⟨(R (R Z3180 u61 61) u64 64),Z7513,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4718 u63 63),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1470 u61 61),(R Z5550 u63 63),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2395 u109 109),Z6746,(R Z2395 u109 109),(R Z2395 u109 109)⟩,Z3546⟩,⟨⟨(R u15 Z759 15),(R (R Z4859 u43 43) u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1720,(R (R Z5749 u39 39) u63 63),Z1720,Z1720⟩,⟨(R u53 Z2722 53),Z6990,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4274,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1122 86),(R (R Z5311 u63 63) u124 124),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1974,(R (R Z6098 u64 64) u128 128),Z1974,Z1974⟩,⟨(R u121 Z2934 121),Z7305,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z387,(R Z4554 u43 43),Z387,Z387⟩,⟨Z1291,(R (R (R Z5458 u39 39) u91 91) u114 114),Z1291,Z1291⟩,⟨Z2177,(R (R Z6446 u64 64) u128 128),Z2177,Z2177⟩,⟨(R Z3263 u111 111),(R (R Z7632 u64 64) u128 128),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u45 (R u15 Z603 15) 45),(R (R Z4778 u78 78) u114 114),(R u45 (R u15 Z603 15) 45),(R u45 (R u15 Z603 15) 45)⟩,⟨Z1507,(R Z5580 u63 63),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6820,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3591⟩,⟨⟨Z873,(R (R (R Z4886 u48 48) u78 78) u124 124),Z873,Z873⟩,⟨(R (R Z1787 u39 39) u43 43),(R Z5783 u124 124),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u117 Z2744 117),Z7053,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3963 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),Z5206,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),(R (R (R Z5842 u48 48) u63 63) u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7124 u46 46),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4346 u91 91) u114 114),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1157,Z5358,Z1157,Z1157⟩,⟨(R Z2053 u39 39),Z6214,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2955 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z461,(R (R Z4620 u43 43) u63 63),Z461,Z461⟩,⟨Z1336,(R (R Z5494 u91 91) u114 114),Z1336,Z1336⟩,⟨(R Z2238 u111 111),(R (R Z6565 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3378,(R (R Z7758 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z664,(R (R Z4809 u78 78) u91 91),Z664,Z664⟩,⟨(R u96 Z1583 96),Z5698,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2646,Z6902,Z2646,Z2646⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4039 u78 78) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z5233,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 (R u45 Z1891 45) 53),(R Z5865 u63 63),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨Z2859,Z7178,Z2859,Z2859⟩⟩,⟨⟨Z317,(R Z4387 u43 43),Z317,Z317⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5398 u48 48),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2081,(R (R Z6290 u64 64) u128 128),Z2081,Z2081⟩,⟨Z3072,(R (R Z7460 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4697 u124 124),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1398,(R Z5532 u39 39),Z1398,Z1398⟩,⟨Z2281,(R (R Z6686 u64 64) u128 128),Z2281,Z2281⟩,⟨Z3458,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R (R Z4846 u78 78) u124 124),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R (R Z5724 u39 39) u43 43) u63 63),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2678,Z6937,Z2678,Z2678⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4237,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5294 u48 48),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,Z6006,Z1961,Z1961⟩,⟨(R u57 Z2918 57),(R Z7253 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4510 u63 63),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),(R (R Z5425 u91 91) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2152,Z6358,Z2152,Z2152⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7538 u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4727 u63 63) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,(R (R Z5556 u43 43) u124 124),Z1476,Z1476⟩,⟨(R (R Z2399 u78 78) u109 109),Z6764,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,Z3559⟩,⟨⟨(R u96 Z804 96),(R Z4864 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1734,(R (R Z5754 u43 43) u48 48),Z1734,Z1734⟩,⟨(R u53 Z2729 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4290 u114 114),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1126 86),(R (R Z5316 u39 39) u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2007,Z6110,Z2007,Z2007⟩,⟨(R u121 Z2938 121),(R (R Z7331 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4572,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,(R (R Z5462 u39 39) u91 91),Z1302,Z1302⟩,⟨Z2182,Z6466,Z2182,Z2182⟩,⟨Z3323,(R (R Z7666 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u45 (R u15 Z615 15) 45),(R Z4782 u78 78),(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,⟨(R (R Z1524 u22 22) u32 32),(R Z5586 u63 63),(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6846,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3596⟩,⟨⟨(R u86 Z895 86),(R (R Z4890 u78 78) u114 114),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1799,(R (R (R Z5796 u43 43) u48 48) u114 114),Z1799,Z1799⟩,⟨(R u117 Z2749 117),Z7062,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3992 u78 78) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R (R Z5215 u48 48) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),(R (R Z5850 u48 48) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2819 53),(R Z7133 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z237,(R Z4354 u91 91),Z237,Z237⟩,⟨Z1163,(R (R Z5370 u39 39) u124 124),Z1163,Z1163⟩,⟨Z2059,Z6238,Z2059,Z2059⟩,⟨(R u121 Z2982 121),Z7399,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z469,(R Z4678 u114 114),Z469,Z469⟩,⟨Z1340,(R (R (R Z5498 u63 63) u91 91) u114 114),Z1340,Z1340⟩,⟨Z2242,(R (R Z6598 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3412,(R (R Z7768 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z675 u46 46),(R Z4814 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 Z1634 96),(R Z5707 u63 63),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2660,Z6908,Z2660,Z2660⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4048 u63 63) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5261 u39 39) u48 48),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1909 117),(R Z5869 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2881 u64 64),Z7191,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z330,Z4406,Z330,Z330⟩,⟨(R u86 Z1212 86),(R Z5404 u114 114),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u57 (R u45 Z2100 45) 57),Z6302,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨Z3076,Z7468,Z3076,Z3076⟩⟩,⟨⟨Z546,Z4701,Z546,Z546⟩,⟨(R Z1419 u32 32),(R Z5537 u39 39),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2292 u124 124),Z6718,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3491,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z4850 u39 39) u43 43) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u1 Z1668 1),(R (R (R Z5737 u39 39) u48 48) u63 63),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2684,Z6957,Z2684,Z2684⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4244 u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1110 86),(R Z5299 u114 114),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1965,(R (R Z6028 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u57 Z2926 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4534 u39 39),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1256,(R (R Z5430 u63 63) u91 91),Z1256,Z1256⟩,⟨Z2163,Z6402,Z2163,Z2163⟩,⟨(R Z3207 u128 128),Z7579,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4768 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1487,(R Z5568 u48 48),Z1487,Z1487⟩,⟨Z2495,Z6777,Z2495,Z2495⟩,Z3575⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4869 u43 43) u48 48) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,(R (R Z5773 u48 48) u63 63),Z1743,Z1743⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7015 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4298,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1130,(R Z5322 u91 91),Z1130,Z1130⟩,⟨Z2016,Z6130,Z2016,Z2016⟩,⟨(R u121 Z2943 121),(R Z7349 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4585 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1312,(R (R (R Z5474 u43 43) u48 48) u91 91),Z1312,Z1312⟩,⟨Z2186,(R (R Z6490 u64 64) u128 128),Z2186,Z2186⟩,⟨Z3339,Z7688,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4790 u43 43) u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u86 Z1531 86),(R (R Z5662 u39 39) u63 63),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2573,(R (R Z6873 u64 64) u128 128),Z2573,Z2573⟩,Z3613⟩,⟨⟨Z922,(R (R Z4895 u78 78) u124 124),Z922,Z922⟩,⟨Z1814,(R (R (R Z5801 u43 43) u48 48) u63 63),Z1814,Z1814⟩,⟨Z2753,Z7071,Z2753,Z2753⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4016 u43 43) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z5220 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R Z5855 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2836 117),Z7150,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z251 u22 22),(R (R Z4365 u63 63) u91 91),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1176,(R Z5376 u114 114),Z1176,Z1176⟩,⟨Z2066,Z6258,Z2066,Z2066⟩,⟨(R u57 Z3003 57),Z7428,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4683 u114 114) u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1349,(R (R Z5506 u91 91) u124 124),Z1349,Z1349⟩,⟨(R (R Z2267 u43 43) u48 48),Z6630,(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨Z3418,(R (R Z7790 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4820 u78 78) u114 114),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1640 96),(R Z5713 u39 39),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2666,Z6919,Z2666,Z2666⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4200,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1044 u22 22),(R Z5266 u39 39),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1928,Z5958,Z1928,Z1928⟩,⟨(R Z2906 u128 128),(R (R Z7201 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4418 u63 63),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5413,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u121 Z2119 121),Z6326,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7478 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4706 u63 63),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5541 u39 39) u63 63),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2385,Z6733,Z2385,Z2385⟩,Z3538⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R (R Z4855 u39 39) u78 78),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u65 Z1698 65),(R Z5745 u39 39),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2715 u114 114),Z6976,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4252 u63 63),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1116 86),(R Z5304 u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1970,Z6062,Z1970,Z1970⟩,⟨(R u121 Z2930 121),Z7296,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4546 u39 39),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R (R Z5453 u63 63) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2173,Z6422,Z2173,Z2173⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7596 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4773 u39 39) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,(R Z5573 u114 114),Z1498,Z1498⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6792 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3583⟩,⟨⟨(R u65 Z845 65),(R (R Z4874 u43 43) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u114 114),(R Z5777 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2740 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4304 u124 124),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1137,(R Z5329 u39 39),Z1137,Z1137⟩,⟨Z2026,Z6150,Z2026,Z2026⟩,⟨(R u57 Z2947 57),(R Z7358 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4606 u43 43),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,(R (R (R Z5478 u43 43) u91 91) u124 124),Z1322,Z1322⟩,⟨Z2219,Z6506,Z2219,Z2219⟩,⟨Z3353,(R (R Z7726 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4798 u63 63) u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 Z1539 96),(R (R Z5673 u43 43) u48 48),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2585,Z6885,Z2585,Z2585⟩,Z3635⟩,⟨⟨(R Z964 u91 91),(R (R Z4900 u63 63) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1818,(R Z5812 u43 43),Z1818,Z1818⟩,⟨(R u53 Z2758 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z5198,Z970,Z970⟩,⟨(R u4 Z1831 4),(R (R Z5838 u48 48) u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7117 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4314 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1153,(R Z5339 u63 63),Z1153,Z1153⟩,⟨Z2042,Z6174,Z2042,Z2042⟩,⟨(R u57 Z2952 57),(R (R Z7376 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z452,(R Z4614 u43 43),Z452,Z452⟩,⟨Z1330,(R (R (R Z5491 u48 48) u91 91) u124 124),Z1330,Z1330⟩,⟨Z2235,Z6534,Z2235,Z2235⟩,⟨Z3373,(R (R Z7747 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z658,(R (R (R Z4806 u48 48) u78 78) u91 91),Z658,Z658⟩,⟨(R u15 Z1567 15),(R Z5689 u48 48),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2635,Z6899,Z2635,Z2635⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4034 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z5229 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,(R (R (R Z5861 u63 63) u114 114) u124 124),Z1871,Z1871⟩,⟨(R u117 Z2847 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z281,(R Z4380 u39 39),Z281,Z281⟩,⟨Z1182,(R Z5386 u43 43),Z1182,Z1182⟩,⟨Z2073,(R Z6278 u46 46),Z2073,Z2073⟩,⟨(R (R Z3050 u91 91) u124 124),Z7451,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u15 Z505 15),Z4693,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1367,(R Z5526 u114 114),Z1367,Z1367⟩,⟨Z2273,(R (R Z6670 u64 64) u128 128),Z2273,Z2273⟩,⟨Z3454,Z7810,Z3454,Z3454⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R (R Z4838 u39 39) u78 78),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u96 Z1653 96),(R (R Z5720 u39 39) u43 43),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2671,Z6934,Z2671,Z2671⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4230 u114 114),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5281 u43 43),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,Z5982,Z1954,Z1954⟩,⟨(R Z2911 u128 128),Z7238,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4493,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1226 96),(R Z5421 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2138,(R (R Z6346 u64 64) u128 128),Z2138,Z2138⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7521 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4719 u63 63),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1471 u61 61),(R (R Z5552 u43 43) u48 48),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2396 u78 78) u109 109),(R (R Z6747 u64 64) u128 128),(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,Z3547⟩,⟨⟨(R u15 Z760 15),(R (R Z4861 u48 48) u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1724,(R (R Z5750 u39 39) u124 124),Z1724,Z1724⟩,⟨(R u53 Z2724 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4275,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1123 86),(R Z5312 u63 63),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1975,(R (R Z6100 u64 64) u128 128),Z1975,Z1975⟩,⟨(R u121 Z2935 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4566 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,(R (R Z5459 u39 39) u91 91),Z1296,Z1296⟩,⟨Z2178,Z6450,Z2178,Z2178⟩,⟨Z3317,(R (R Z7642 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u45 Z609 45),(R Z4779 u78 78),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1510,Z5582,Z1510,Z1510⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6828 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3593⟩,⟨⟨Z879,(R (R Z4887 u48 48) u78 78),Z879,Z879⟩,⟨(R Z1789 u43 43),(R Z5785 u63 63),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u117 Z2745 117),Z7056,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3982 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R Z5207 u63 63),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),(R Z5843 u48 48),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,(R (R Z7127 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4348 u91 91) u114 114),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1160,(R Z5362 u63 63),Z1160,Z1160⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z6218 u46 46),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u57 Z2956 57),(R Z7393 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z462,(R (R Z4651 u48 48) u114 114),Z462,Z462⟩,⟨Z1337,(R (R Z5495 u91 91) u114 114),Z1337,Z1337⟩,⟨Z2239,(R (R Z6568 u64 64) u128 128),Z2239,Z2239⟩,⟨Z3382,(R (R Z7762 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z666,(R (R (R Z4810 u78 78) u91 91) u124 124),Z666,Z666⟩,⟨(R u96 Z1588 96),(R Z5701 u63 63),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2647,Z6904,Z2647,Z2647⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4040 u78 78) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5234 u63 63),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),(R Z5866 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2865,Z7179,Z2865,Z2865⟩⟩,⟨⟨Z323,(R Z4396 u48 48),Z323,Z323⟩,⟨(R Z1207 u32 32),(R Z5401 u48 48),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2082,(R (R Z6292 u64 64) u128 128),Z2082,Z2082⟩,⟨(R Z3073 u64 64),Z7461,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4698 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1403,(R (R Z5533 u39 39) u43 43),Z1403,Z1403⟩,⟨(R Z2289 u124 124),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3470,Z7835,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z716 15),(R Z4847 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5733 u39 39) u48 48),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2680,Z6940,Z2680,Z2680⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4238,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1103 86),(R Z5296 u48 48),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1962,Z6010,Z1962,Z1962⟩,⟨(R u57 Z2920 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4511 u63 63),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R Z5427 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),Z6362,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3201,(R (R Z7566 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u68 Z580 68),(R Z4729 u63 63),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1479,(R Z5557 u43 43),Z1479,Z1479⟩,⟨(R Z2400 u78 78),Z6768,(R Z2400 u78 78),(R Z2400 u78 78)⟩,Z3563⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4865 u78 78) u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1735,(R Z5757 u43 43),Z1735,Z1735⟩,⟨(R u53 Z2731 53),Z7007,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4291 u114 114),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1127 86),(R Z5317 u91 91),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2009,Z6114,Z2009,Z2009⟩,⟨(R u121 Z2940 121),Z7334,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4574,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1305,(R (R (R Z5463 u39 39) u63 63) u91 91),Z1305,Z1305⟩,⟨Z2183,Z6470,Z2183,Z2183⟩,⟨Z3327,(R (R Z7677 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u45 Z618 45),(R (R Z4783 u63 63) u78 78),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u96 Z1527 96),(R Z5653 u39 39),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6847 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3601⟩,⟨⟨(R u86 Z901 86),(R (R (R Z4891 u78 78) u114 114) u124 124),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1802,(R (R Z5798 u43 43) u48 48),Z1802,Z1802⟩,⟨(R u117 Z2750 117),(R Z7064 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4008 u39 39) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R (R Z5216 u91 91) u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),(R (R (R Z5851 u48 48) u63 63) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2833 117),Z7135,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z243,(R (R Z4358 u91 91) u124 124),Z243,Z243⟩,⟨Z1169,(R Z5371 u39 39),Z1169,Z1169⟩,⟨Z2061,Z6242,Z2061,Z2061⟩,⟨(R (R Z2998 u114 114) u124 124),(R (R Z7410 u64 64) u128 128),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨Z476,(R Z4680 u114 114),Z476,Z476⟩,⟨Z1343,(R (R Z5502 u63 63) u91 91),Z1343,Z1343⟩,⟨Z2256,(R (R Z6600 u64 64) u128 128),Z2256,Z2256⟩,⟨Z3413,(R (R Z7775 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4815 u39 39) u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u96 Z1635 96),(R (R Z5708 u39 39) u43 43),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2661,Z6910,Z2661,Z2661⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4190,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1039 53),(R Z5263 u39 39),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1913 117),(R (R Z5870 u63 63) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2883 u64 64),Z7192,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4410 u124 124),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u96 Z1213 96),(R (R Z5407 u63 63) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6306,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R Z3077 u64 64),Z7472,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4702,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1420 u32 32),(R Z5538 u39 39),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2293 u124 124),Z6722,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3493⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R (R (R Z4852 u39 39) u48 48) u78 78),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1680,(R (R (R Z5740 u39 39) u114 114) u124 124),Z1680,Z1680⟩,⟨Z2699,(R (R Z6958 u64 64) u128 128),Z2699,Z2699⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4246,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1113 86),(R (R Z5300 u114 114) u124 124),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1966,Z6030,Z1966,Z1966⟩,⟨(R u57 Z2927 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4536 u39 39),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),(R (R Z5443 u39 39) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2164,Z6406,Z2164,Z2164⟩,⟨(R Z3208 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4769 u78 78) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,(R (R Z5569 u48 48) u124 124),Z1495,Z1495⟩,⟨Z2498,(R (R Z6778 u64 64) u128 128),Z2498,Z2498⟩,Z3577⟩,⟨⟨(R u1 Z819 1),(R (R Z4871 u43 43) u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1749,(R Z5774 u114 114),Z1749,Z1749⟩,⟨(R u117 Z2737 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3809⟩⟩,⟨⟨⟨Z175,Z4300,Z175,Z175⟩,⟨Z1132,(R (R Z5324 u91 91) u124 124),Z1132,Z1132⟩,⟨Z2022,Z6134,Z2022,Z2022⟩,⟨(R u121 Z2944 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4586 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1313,(R (R (R Z5475 u43 43) u91 91) u114 114),Z1313,Z1313⟩,⟨Z2187,(R (R Z6492 u64 64) u128 128),Z2187,Z2187⟩,⟨Z3341,(R Z7693 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4792 u48 48) u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1533,(R Z5663 u43 43),Z1533,Z1533⟩,⟨Z2576,(R (R Z6877 u64 64) u128 128),Z2576,Z2576⟩,Z3620⟩,⟨⟨Z924,(R (R Z4897 u63 63) u78 78),Z924,Z924⟩,⟨Z1815,(R (R (R Z5804 u43 43) u114 114) u124 124),Z1815,Z1815⟩,⟨(R u53 Z2754 53),Z7072,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4023 u48 48) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R (R Z5221 u63 63) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R (R Z5856 u63 63) u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2843 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z254 u22 22),(R (R Z4366 u63 63) u91 91),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1177,Z5377,Z1177,Z1177⟩,⟨Z2067,Z6270,Z2067,Z2067⟩,⟨(R u57 Z3014 57),(R (R Z7433 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4684 u114 114) u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1350,(R (R (R Z5507 u63 63) u91 91) u124 124),Z1350,Z1350⟩,⟨(R Z2268 u48 48),Z6634,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3420,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z708 15),(R Z4822 u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1643 96),(R Z5715 u39 39),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2667,Z6922,Z2667,Z2667⟩,Z3715⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4206,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5267 u39 39) u63 63),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1937,Z5962,Z1937,Z1937⟩,⟨(R Z2907 u128 128),(R (R Z7214 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4419 u63 63),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u86 Z1221 86),(R Z5414 u63 63),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u121 Z2123 121),Z6330,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4707 u63 63),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,(R Z5545 u114 114),Z1447,Z1447⟩,⟨Z2386,Z6737,Z2386,Z2386⟩,Z3539⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R (R (R Z4856 u39 39) u78 78) u124 124),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1706,(R (R Z5746 u39 39) u63 63),Z1706,Z1706⟩,⟨(R (R Z2716 u114 114) u124 124),Z6980,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4254 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1118 86),(R Z5306 u63 63),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1971,Z6078,Z1971,Z1971⟩,⟨(R u121 Z2931 121),Z7297,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4549 u39 39) u63 63),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R (R Z5454 u39 39) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2174,Z6426,Z2174,Z2174⟩,⟨(R Z3259 u128 128),(R (R Z7604 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z595,(R Z4774 u78 78),Z595,Z595⟩,⟨Z1499,(R (R Z5574 u114 114) u124 124),Z1499,Z1499⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z6805 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3585⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4875 u43 43) u63 63) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u114 114),(R (R Z5778 u63 63) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2741 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4306,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1141,(R Z5333 u48 48),Z1141,Z1141⟩,⟨(R Z2027 u111 111),Z6162,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2948 57),Z7360,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z436,(R Z4608 u43 43),Z436,Z436⟩,⟨Z1325,(R (R Z5479 u43 43) u91 91),Z1325,Z1325⟩,⟨Z2223,Z6510,Z2223,Z2223⟩,⟨Z3355,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z653,(R (R Z4799 u78 78) u91 91),Z653,Z653⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z5674 u43 43) u114 114),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2613,Z6886,Z2613,Z2613⟩,Z3637⟩,⟨⟨Z966,(R (R (R Z4902 u63 63) u78 78) u124 124),Z966,Z966⟩,⟨(R u4 Z1822 4),(R (R Z5813 u43 43) u63 63),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2759 53),Z7086,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R Z5201 u48 48),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R (R Z5839 u48 48) u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2787 117),Z7118,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4316 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1154,Z5353,Z1154,Z1154⟩,⟨Z2046,Z6194,Z2046,Z2046⟩,⟨(R u57 Z2953 57),(R (R Z7382 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z453,(R (R Z4617 u43 43) u63 63),Z453,Z453⟩,⟨Z1334,(R (R Z5492 u48 48) u91 91),Z1334,Z1334⟩,⟨(R Z2236 u111 111),(R Z6556 u46 46),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3375,(R Z7750 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z660,(R (R (R Z4807 u78 78) u91 91) u114 114),Z660,Z660⟩,⟨(R u15 Z1570 15),(R (R Z5692 u48 48) u63 63),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2637,(R (R Z6900 u64 64) u128 128),Z2637,Z2637⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4036 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),Z5231,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z5862 u63 63) u114 114),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2848 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4382,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1189,(R (R Z5387 u43 43) u124 124),Z1189,Z1189⟩,⟨Z2076,(R Z6280 u46 46),Z2076,Z2076⟩,⟨Z3060,(R (R Z7452 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R Z517 u43 43),Z4694,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1394,(R Z5529 u124 124),Z1394,Z1394⟩,⟨Z2275,(R (R Z6672 u64 64) u128 128),Z2275,Z2275⟩,⟨Z3455,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z713 15),(R Z4839 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5721 u39 39) u43 43),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2672,Z6935,Z2672,Z2672⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4233,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5284 u43 43) u63 63),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1955,Z5986,Z1955,Z1955⟩,⟨(R u57 Z2914 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4502 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1228 96),(R (R Z5422 u43 43) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2140,(R (R Z6348 u64 64) u128 128),Z2140,Z2140⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z7522,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4722 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1472 u61 61),(R Z5554 u43 43),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2397 u78 78) u109 109),(R Z6760 u46 46),(R (R Z2397 u78 78) u109 109),(R (R Z2397 u78 78) u109 109)⟩,Z3550⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4862 u78 78) u114 114),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1726,(R (R (R Z5751 u39 39) u63 63) u124 124),Z1726,Z1726⟩,⟨(R u53 Z2725 53),Z6992,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4278 u43 43),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1124 86),(R Z5313 u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1976,Z6102,Z1976,Z1976⟩,⟨(R u121 Z2936 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4567 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1299,(R (R Z5460 u39 39) u91 91),Z1299,Z1299⟩,⟨Z2180,Z6454,Z2180,Z2180⟩,⟨Z3319,(R (R Z7651 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u45 (R u15 Z612 15) 45),(R Z4780 u78 78),(R u45 (R u15 Z612 15) 45),(R u45 (R u15 Z612 15) 45)⟩,⟨Z1519,(R Z5583 u63 63),Z1519,Z1519⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6829,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3594⟩,⟨⟨(R Z885 u22 22),(R (R (R Z4888 u48 48) u63 63) u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z1790 u39 39) u43 43),(R (R Z5787 u63 63) u124 124),(R (R Z1790 u39 39) u43 43),(R (R Z1790 u39 39) u43 43)⟩,⟨(R u117 Z2747 117),Z7057,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3984 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),(R Z5208 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),(R (R Z5846 u48 48) u63 63),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2807 53),Z7128,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z225,(R Z4349 u91 91),Z225,Z225⟩,⟨Z1161,(R Z5363 u39 39),Z1161,Z1161⟩,⟨Z2057,Z6234,Z2057,Z2057⟩,⟨(R u121 Z2978 121),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z464,(R Z4673 u114 114),Z464,Z464⟩,⟨Z1338,(R (R (R Z5496 u91 91) u114 114) u124 124),Z1338,Z1338⟩,⟨(R Z2240 u111 111),Z6582,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3384,(R Z7764 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z669,(R (R Z4811 u78 78) u91 91),Z669,Z669⟩,⟨Z1594,(R Z5704 u63 63),Z1594,Z1594⟩,⟨Z2649,Z6906,Z2649,Z2649⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4046 u63 63) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z5257 u63 63),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R (R Z5867 u63 63) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2878,Z7186,Z2878,Z2878⟩⟩,⟨⟨(R Z328 u79 79),(R Z4398 u114 114),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5402 u48 48) u63 63),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2083,Z6294,Z2083,Z2083⟩,⟨(R Z3074 u64 64),Z7466,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4699 u124 124),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1404,(R (R Z5535 u39 39) u48 48),Z1404,Z1404⟩,⟨Z2290,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2290,Z2290⟩,⟨Z3471,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4848 u63 63) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5734 u39 39) u48 48),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2681,Z6944,Z2681,Z2681⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4239,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1105 86),(R (R Z5297 u48 48) u63 63),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1963,Z6022,Z1963,Z1963⟩,⟨(R u57 Z2921 57),Z7263,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4520 u39 39) u43 43),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),(R (R Z5428 u91 91) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u46 46),Z6366,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3205 u128 128),(R (R Z7577 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4730 u63 63),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1481,(R (R Z5558 u43 43) u63 63),Z1481,Z1481⟩,⟨Z2491,Z6769,Z2491,Z2491⟩,Z3566⟩,⟨⟨Z811,(R Z4866 u78 78),Z811,Z811⟩,⟨Z1736,(R Z5759 u43 43),Z1736,Z1736⟩,⟨(R u53 Z2732 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4293,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1128 86),(R (R Z5320 u48 48) u91 91),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2010,Z6118,Z2010,Z2010⟩,⟨(R u121 Z2941 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4578 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1310,(R (R Z5467 u91 91) u114 114),Z1310,Z1310⟩,⟨Z2184,Z6474,Z2184,Z2184⟩,⟨Z3331,(R (R Z7681 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u45 Z619 45),(R (R Z4784 u78 78) u91 91),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z5654 u39 39) u43 43),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6855 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3602⟩,⟨⟨(R Z914 u114 114),(R (R (R Z4893 u63 63) u78 78) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1808,(R (R (R Z5799 u43 43) u48 48) u124 124),Z1808,Z1808⟩,⟨(R u117 Z2751 117),Z7066,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4010 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z5218 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),(R (R Z5852 u48 48) u63 63),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2834 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z249 u22 22),(R (R Z4360 u91 91) u124 124),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1172,(R (R Z5372 u39 39) u63 63),Z1172,Z1172⟩,⟨Z2064,Z6250,Z2064,Z2064⟩,⟨Z2999,Z7421,Z2999,Z2999⟩⟩,⟨⟨Z482,(R (R Z4681 u114 114) u124 124),Z482,Z482⟩,⟨Z1346,(R Z5504 u91 91),Z1346,Z1346⟩,⟨Z2258,(R (R Z6626 u64 64) u128 128),Z2258,Z2258⟩,⟨Z3415,(R (R Z7781 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4817 u43 43) u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1637 96),(R (R Z5710 u39 39) u48 48),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2662,(R (R Z6916 u64 64) u128 128),Z2662,Z2662⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4194 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5264 u39 39),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1919 u109 109),(R Z5871 u63 63),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2897,Z7193,Z2897,Z2897⟩⟩,⟨⟨(R Z333 u79 79),Z4414,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u96 Z1216 96),Z5408,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2112 121),Z6310,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3078 u64 64),(R (R Z7473 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4704,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1431 96),(R (R Z5539 u39 39) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2294 u124 124),(R (R Z6730 u64 64) u128 128),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3500⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R (R (R Z4853 u39 39) u78 78) u114 114),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u65 Z1689 65),(R (R (R Z5742 u39 39) u63 63) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6969,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4248,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1114 86),(R (R Z5302 u63 63) u114 114),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1967,Z6040,Z1967,Z1967⟩,⟨(R u57 Z2928 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4538 u39 39),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R (R Z5445 u43 43) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2166,Z6410,Z2166,Z2166⟩,⟨Z3209,Z7588,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z589 68),(R Z4770 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,(R Z5570 u48 48),Z1496,Z1496⟩,⟨(R (R Z2501 u111 111) u128 128),Z6783,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3579⟩,⟨⟨(R u65 Z840 65),(R (R Z4872 u43 43) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,(R Z5775 u114 114),Z1760,Z1760⟩,⟨(R u117 Z2738 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4302 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,(R (R Z5326 u63 63) u91 91),Z1134,Z1134⟩,⟨(R Z2024 u111 111),Z6142,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2945 121),Z7353,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4587 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,(R (R Z5476 u43 43) u91 91),Z1316,Z1316⟩,⟨Z2188,Z6494,Z2188,Z2188⟩,⟨Z3351,(R (R Z7696 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4795 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u86 Z1535 86),Z5668,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2581,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2581,Z2581⟩,Z3621⟩,⟨⟨Z935,(R (R Z4898 u78 78) u124 124),Z935,Z935⟩,⟨Z1816,(R (R (R Z5806 u43 43) u63 63) u114 114),Z1816,Z1816⟩,⟨(R u53 Z2755 53),Z7076,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4029 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z5224 u39 39),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),(R Z5858 u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2844 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4367 u63 63) u91 91),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1178,(R Z5379 u124 124),Z1178,Z1178⟩,⟨Z2070,Z6272,Z2070,Z2070⟩,⟨(R u121 Z3036 121),Z7434,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4686 u114 114),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1358,(R (R Z5508 u63 63) u91 91),Z1358,Z1358⟩,⟨Z2269,Z6646,Z2269,Z2269⟩,⟨Z3422,(R (R Z7796 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R (R Z4823 u78 78) u124 124),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u96 Z1644 96),(R (R Z5716 u39 39) u63 63),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2668,Z6923,Z2668,Z2668⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4214,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5271 u114 114),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1945 u46 46),Z5970,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2908,Z7217,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z341 4),(R Z4470 u39 39),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z5416 u63 63) u124 124),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u121 Z2125 121),(R Z6334 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3158,(R (R Z7488 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z560 4),(R Z4708 u63 63),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1450,Z5547,Z1450,Z1450⟩,⟨Z2388,Z6738,Z2388,Z2388⟩,Z3540⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R (R Z4857 u39 39) u78 78),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1712,(R (R Z5747 u39 39) u124 124),Z1712,Z1712⟩,⟨(R Z2717 u124 124),(R (R Z6981 u64 64) u128 128),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4258,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1119 86),(R Z5309 u63 63),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1972,Z6082,Z1972,Z1972⟩,⟨(R u121 Z2932 121),Z7298,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4551 u39 39) u63 63),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R (R (R Z5455 u39 39) u43 43) u91 91),Z1288,Z1288⟩,⟨Z2175,Z6430,Z2175,Z2175⟩,⟨(R (R Z3260 u111 111) u128 128),Z7610,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z599,(R (R Z4775 u43 43) u78 78),Z599,Z599⟩,⟨Z1500,(R Z5575 u114 114),Z1500,Z1500⟩,⟨(R (R Z2505 u111 111) u128 128),Z6809,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3586⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4883 u48 48) u78 78) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u114 114),(R Z5780 u124 124),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2742 117),Z7042,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4309 u63 63),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1146,Z5336,Z1146,Z1146⟩,⟨(R Z2028 u111 111),(R (R Z6166 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2949 57),(R (R Z7361 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z440,(R (R Z4609 u43 43) u124 124),Z440,Z440⟩,⟨Z1326,(R (R (R Z5480 u43 43) u63 63) u91 91),Z1326,Z1326⟩,⟨Z2224,Z6514,Z2224,Z2224⟩,⟨Z3357,(R (R Z7732 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z654,(R (R Z4801 u78 78) u91 91),Z654,Z654⟩,⟨Z1553,(R (R Z5677 u43 43) u124 124),Z1553,Z1553⟩,⟨Z2618,Z6888,Z2618,Z2618⟩,Z3642⟩,⟨⟨(R Z967 u91 91),(R (R Z4903 u63 63) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1825 4),(R (R Z5814 u43 43) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2761 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25700 ok25700)
