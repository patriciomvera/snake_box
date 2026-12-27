import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s28274 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506535) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 117653784674350) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131406606491847) (lf 1022425976594284558) (lf 131406606491847) (lf 131406606491847)) (node (lf 7315693645) (lf 14496825432) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835723) (lf 8926216238) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819308723) (lf 9371972909123995729972) (lf 12819308723) (lf 12819308723)) (node (lf 119311441649815) (lf 16845865020) (lf 119311441649815) (lf 119311441649815)) (lf 2007219)) (node (node (lf 5972893717) (lf 1144027564110495822) (lf 5972893717) (lf 5972893717)) (node (lf 499757) (lf 9298167931624653324364) (lf 499757) (lf 499757)) (node (lf 6510338127) (lf 738678309348737038) (lf 6510338127) (lf 6510338127)) (lf 2056315)) (node (node (lf 125906229436579) (lf 1135001672419229740) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 1144046255204073556) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 122055723565076) (lf 131407277777063) (lf 131407277777063)) (lf 3408175))) (node (node (node (lf 106501) (lf 3252619) (lf 106501) (lf 106501)) (node (lf 7583703087) (lf 1117018059967332398) (lf 7583703087) (lf 7583703087)) (node (lf 101553310987325458780586000) (lf 16845553686) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523751535) (lf 103365233573926) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 963869285229969460) (lf 1187857) (lf 1187857)) (node (lf 1107989974287270038) (lf 9298086856935755857978) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426882133) (lf 15235481688) (lf 66526426882133) (lf 66526426882133)) (lf 8121131061)) (node (node (lf 6107389979) (lf 117656670388310) (lf 6107389979) (lf 6107389979)) (node (lf 4228341807) (lf 8265105228598277226574) (lf 4228341807) (lf 4228341807)) (node (lf 123160269340878) (lf 7305766415188206534670) (lf 123160269340878) (lf 123160269340878)) (lf 14093884496544902529118)) (node (node (lf 3288670247) (lf 1080958476085788716) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 9372081014206750490710) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404901) (lf 127553416003606) (lf 132506789404901) (lf 132506789404901)) (lf 3350935))) (node (node (node (lf 598057) (lf 3383707) (lf 598057) (lf 598057)) (node (lf 1482931) (lf 918833286070501428) (lf 1482931) (lf 1482931)) (node (lf 8265082710607389065360) (lf 124809469231198) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1974385) (lf 127555160834096) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 102263507599418) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 1135009369000984634) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570648) (lf 792721504743063564) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 8121147479)) (node (node (lf 499725) (lf 1026943869269082208) (lf 499725) (lf 499725)) (node (lf 1441185969646010416) (lf 9372062995410194464846) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 123709957996704) (lf 84672327663636) (lf 123709957996704) (lf 123709957996704)) (lf 3178761)) (node (node (lf 15637815465) (lf 9298239971626505338924) (lf 15637815465) (lf 15637815465)) (node (lf 5167996941) (lf 1144050653250650202) (lf 5167996941) (lf 5167996941)) (node (lf 9150666052578913616040) (lf 114359544709146) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211601))) (node (node (node (lf 1646761) (lf 1080958477495304236) (lf 1646761) (lf 1646761)) (node (lf 93091568025198314593337364) (lf 1135006070466052148) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704818709) (lf 15235153968) (lf 5704818709) (lf 5704818709)) (node (lf 1085498367919390896) (lf 122058542137406) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 810731505810817156) (lf 1026932874152804428) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224218816401005428890) (lf 1026932871938080844) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389402709) (lf 107761535320076) (lf 8389402709) (lf 8389402709)) (lf 13872496543863466164312)) (node (node (lf 15033704592) (lf 1135033558861054054) (lf 15033704592) (lf 15033704592)) (node (lf 918844288368394372) (lf 1035951066443415636) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076771388835266596) (lf 6789194534027151147028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408159)) (node (node (lf 33538124849165) (lf 112156226453550) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784583) (lf 9372063008604333998182) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958115) (lf 1044936279357980728) (lf 1958115) (lf 1958115)) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 1144031961552699438) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781587041621250719886) (lf 124805308383252) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315497005) (lf 6789194542823244169252) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 131950321729582) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16577454265) (lf 9372062981116543303732) (lf 16577454265) (lf 16577454265)) (node (lf 118211661586583) (lf 16845881406) (lf 118211661586583) (lf 118211661586583)) (lf 2023603)) (node (node (lf 12416393367) (lf 123154362794068) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810925) (lf 9298239989218691383372) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376087639) (lf 882793497424855054) (lf 6376087639) (lf 6376087639)) (lf 1007675)) (node (node (lf 6641602578041397330052) (lf 8855247897879028072492) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 1008923970718351446) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 84672461881366) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522863))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 132503030833321) (lf 1135033558256893998) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085573321) (lf 1130525562596212762) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449927759) (lf 101166881374256) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 1026919677798285319) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 1008908577555513402) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 16846225512) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 7852564565)) (node (node (lf 12483518602) (lf 1144031962157006934) (lf 12483518602) (lf 12483518602)) (node (lf 8523341871) (lf 1026933971449757774) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 108861181181966) (lf 1843297) (lf 1843297)) (lf 115457101795695841518534718)) (node (node (lf 3825541157) (lf 963864884297777196) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 1117015860944044122) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404841) (lf 855771900465889306) (lf 132506789404841) (lf 132506789404841)) (lf 3473729))) (node (node (node (lf 1253511) (lf 3506559) (lf 1253511) (lf 1253511)) (node (lf 1532083) (lf 9371864822732938641460) (lf 1532083) (lf 1532083)) (node (lf 8855446076609772716176) (lf 1022408385884373028) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510795824) (lf 108863999754296) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 1035930177937129530) (lf 10403094675) (lf 10403094675)) (node (lf 94905178115550791936065562) (lf 9371954898024021098554) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825607806998102042) (lf 10738565132) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17114800375)) (node (node (lf 4228079631) (lf 1035953267547095140) (lf 4228079631) (lf 4228079631)) (node (lf 1597507) (lf 1080981565829988436) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 882793497827508244) (lf 843875) (lf 843875)) (lf 3293449)) (node (node (lf 3959791659) (lf 98961684070446) (lf 3959791659) (lf 3959791659)) (node (lf 5167947789) (lf 9298240000213807661152) (lf 5167947789) (lf 5167947789)) (node (lf 909411) (lf 792723705108496420) (lf 909411) (lf 909411)) (lf 3375445))) (node (node (node (lf 9597722763) (lf 1144008872278605868) (lf 9597722763) (lf 9597722763)) (node (lf 103915996995749) (lf 8855401024664405458996) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775720983) (lf 15235219512) (lf 52232775720983) (lf 52232775720983)) (node (lf 958547) (lf 114362363281476) (lf 958547) (lf 958547))) (node (node (lf 98966248267908) (lf 1135019265209892940) (lf 98966248267908) (lf 98966248267908)) (node (lf 4094124077) (lf 1135019264605585484) (lf 4094124077) (lf 4094124077)) (node (lf 1024097) (lf 127552744914956) (lf 1024097) (lf 1024097)) (lf 136905775456441)) (node (node (lf 11208532131) (lf 1135039056419192944) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878649892996) (lf 1144037459110920276) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108474179749) (lf 8560081965106489327636) (lf 128108474179749) (lf 128108474179749)) (lf 3195173)) (node (node (lf 97318390292645) (lf 963883575726948398) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104534031) (lf 9372081032898448162936) (lf 52232104534031) (lf 52232104534031)) (node (lf 1859787) (lf 999902482107449404) (lf 1859787) (lf 1859787)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 91276186993368266130636814) (lf 131948912263214) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712209) (lf 124805308399638) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 96768029491236) (lf 16175177901) (lf 16175177901))) (node (node (lf 43433863536651) (lf 139647037456430) (lf 43433863536651) (lf 43433863536651)) (node (lf 12819259543) (lf 8265060181606887161914) (lf 12819259543) (lf 12819259543)) (node (lf 9076798002144061571270) (lf 1022435875957178438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1859795)) (node (node (lf 14563877013) (lf 136348368306260) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021037) (lf 963883575726997582) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418639) (lf 90169483231246) (lf 69825364418639) (lf 69825364418639)) (lf 2072701)) (node (node (lf 1368103) (lf 9371783753541599313964) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1117010363385856086) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 10738647062) (lf 66527500755045) (lf 66527500755045)) (lf 3473717))) (node (node (node (lf 122887) (lf 3375485) (lf 122887) (lf 122887)) (node (lf 1080961228892078224) (lf 7527109350565335220276) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595473) (lf 124806919094328) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449731119) (lf 104465416306736) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715087) (lf 1116991671687872519) (lf 10805715087) (lf 10805715087)) (node (lf 11511308765289616048152) (lf 1135009369000935482) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 7674512144379207122956) (lf 136904298930391) (lf 136904298930391)) (lf 16712114405)) (node (node (lf 4093861909) (lf 126452763508826) (lf 4093861909) (lf 4093861909)) (node (lf 8523341883) (lf 1135020364117262414) (lf 8523341883) (lf 8523341883)) (node (lf 6510288977) (lf 122055320911886) (lf 6510288977) (lf 6510288977)) (lf 1148555360443678910)) (node (node (lf 11342766245) (lf 1026915279752085548) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 1135032458745249882) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 90170288537626) (lf 136904835899561) (lf 136904835899561)) (lf 3195205))) (node (node (node (lf 1253509) (lf 810742499852582956) (lf 1253509) (lf 1253509)) (node (lf 12550824083) (lf 8855364995867386429492) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 15235055652) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 107764756545596) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 1135009369739460666) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 9372062984415078187066) (lf 105016045559963) (lf 105016045559963)) (node (lf 794715) (lf 7231916387398939181068) (lf 794715) (lf 794715)) (lf 17114783975)) (node (node (lf 6375530511) (lf 1135032459349426276) (lf 6375530511) (lf 6375530511)) (node (lf 14161584323) (lf 123151745499220) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1044923084413141012) (lf 1859747) (lf 1859747)) (lf 3244301)) (node (node (lf 12550774955) (lf 1135006070465789998) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 9298240002412830916708) (lf 130306155323533) (lf 130306155323533)) (node (lf 811051) (lf 846773497706807344) (lf 811051) (lf 811051)) (lf 3490135))) (node (node (node (lf 10403045515) (lf 112159112134702) (lf 10403045515) (lf 10403045515)) (node (lf 134702591025301) (lf 1080962874132348980) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 1130512370738184252) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974899) (lf 127556503011396) (lf 974899) (lf 974899))) (node (node (lf 14429659287) (lf 113258623877198) (lf 14429659287) (lf 14429659287)) (node (lf 4094124085) (lf 9150548943038434689100) (lf 4094124085) (lf 4094124085)) (node (lf 1024077) (lf 6936651389728249266190) (lf 1024077) (lf 1024077)) (lf 136905641107641)) (node (node (lf 8338730055520019054755) (lf 1144052852743716988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393167559) (lf 1135032458745249876) (lf 118211393167559) (lf 118211393167559)) (node (lf 8707908163813707907236) (lf 101165002326036) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227943)) (node (node (lf 103915728511141) (lf 117653516222510) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 1044959917515800588) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1663147) (lf 999903581619077182) (lf 1663147) (lf 1663147)) (lf 3391845)))) (node (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (node (lf 91277957943849737030778894) (lf 1080987063388209198) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192781) (lf 1022435872735952918) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484301) (lf 127554355527716) (lf 16980484301) (lf 16980484301))) (node (node (lf 927820697673220230) (lf 927840488210939956) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16577454231) (lf 9298077849736501100602) (lf 16577454231) (lf 16577454231)) (node (lf 9076798002144061472918) (lf 1022439175163199568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2007157)) (node (node (lf 1269787) (lf 138546787287047) (lf 1269787) (lf 1269787)) (node (lf 138551150198964) (lf 1117005965339295822) (lf 138551150198964) (lf 138551150198964)) (node (lf 123710025162959) (lf 96766553096206) (lf 123710025162959) (lf 123710025162959)) (lf 139105000128700)) (node (node (lf 15503515811) (lf 9371864818334892130348) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 9371954913417183887446) (lf 14027399365) (lf 14027399365)) (node (lf 66527500754985) (lf 104463671476246) (lf 66527500754985) (lf 66527500754985)) (lf 3440955))) (node (node (node (lf 1171591) (lf 3473789) (lf 1171591) (lf 1171591)) (node (lf 1466419) (lf 8855274923874838855732) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 107762877947972) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718439) (lf 108863462883376) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 1144013270459334708) (lf 11879456909) (lf 11879456909)) (node (lf 16711622825) (lf 1008908577555562554) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930377) (lf 720660612170072076) (lf 136904298930377) (lf 136904298930377)) (lf 16443547829)) (node (node (lf 499739) (lf 138547391594586) (lf 499739) (lf 499739)) (node (lf 4228358193) (lf 9371954909019137376334) (lf 4228358193) (lf 4228358193)) (node (lf 123710025113761) (lf 82473304375316) (lf 123710025113761) (lf 123710025113761)) (lf 3416479)) (node (node (lf 11879653541) (lf 1144008871808548908) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 1117024657037197402) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 101165404979226) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408207))) (node (node (node (lf 1384593) (lf 94566926155820) (lf 1384593) (lf 1384593)) (node (lf 33538930286613) (lf 1008905279020630068) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972369429) (lf 15235072038) (lf 48933972369429) (lf 48933972369429)) (node (lf 132506789224625) (lf 122058407919676) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7748434236364146507923) (lf 112159112200268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 8855365009061525962828) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389353549) (lf 101164465455116) (lf 8389353549) (lf 8389353549)) (lf 2023655)) (node (node (lf 10551960982613441822734) (lf 1144039658134208519) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 8338874188302428700867) (lf 136347495645268) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 64328208785445) (lf 7231862348601457147924) (lf 64328208785445) (lf 64328208785445)) (lf 3326229)) (node (node (lf 837764100167843978) (lf 1008908577555300398) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062963875027697804) (lf 9372081021903331885156) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941731) (lf 11812470832) (lf 1941731) (lf 1941731)) (lf 3277145))) (node (node (node (lf 13624369291) (lf 113258757996590) (lf 13624369291) (lf 13624369291)) (node (lf 9002857885867424759956) (lf 8486511179185817124916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 1130525564877914172) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023669) (lf 127556637229126) (lf 2023669) (lf 2023669))) (node (node (lf 1677910037) (lf 1080977169192976462) (lf 1677910037) (lf 1677910037)) (node (lf 8389107771) (lf 1135019264605634636) (lf 8389107771) (lf 8389107771)) (node (lf 6510338139) (lf 6789095451536813932558) (lf 6510338139) (lf 6510338139)) (lf 1121531563521802424)) (node (node (lf 88253503491431971867082756) (lf 927836086473179180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 1135033558256894036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 107762072190996) (lf 57731273252903) (lf 57731273252903)) (lf 3440941)) (node (node (lf 130304812916909) (lf 131948912214062) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858267791) (lf 124805308334094) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389533805) (lf 972891879459455056) (lf 8389533805) (lf 8389533805)) (lf 3359079))))) (node (node (node (node (node (lf 1138821) (lf 3211625) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486564) (lf 1008923970718318638) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609439662223) (lf 1130525561790906382) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693613) (lf 14899478622) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552868493) (lf 123154228576302) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416606359) (lf 8855473082258443518004) (lf 12416606359) (lf 12416606359)) (node (lf 135804250415255) (lf 1130525565012131902) (lf 135804250415255) (lf 135804250415255)) (lf 2056439)) (node (node (lf 5973155865) (lf 117656670355540) (lf 5973155865) (lf 5973155865)) (node (lf 8389107757) (lf 9371954907919625748556) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 792721504877281294) (lf 8523620447) (lf 8523620447)) (lf 1024123)) (node (node (lf 99517413531813) (lf 6862999537914772619308) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 1135043453861691476) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 127553281785876) (lf 128108608413863) (lf 128108608413863)) (lf 3440943))) (node (node (node (lf 172037) (lf 3375481) (lf 172037) (lf 172037)) (node (lf 7583703085) (lf 1144039658134208558) (lf 7583703085) (lf 7583703085)) (node (lf 101553901350691461164236816) (lf 124805308432410) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211023) (lf 107763280150566) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973581) (lf 98964972716084) (lf 1140973581) (lf 1140973581)) (node (lf 1107986675349635222) (lf 9371873833230728282170) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769431) (lf 16846094424) (lf 66526963769431) (lf 66526963769431)) (lf 8389566565)) (node (node (lf 102264984453258) (lf 1008923973201428566) (lf 102264984453258) (lf 102264984453258)) (node (lf 516155) (lf 9298122896727891165262) (lf 516155) (lf 516155)) (node (lf 139653010940118) (lf 7674701296663068655630) (lf 139653010940118) (lf 139653010940118)) (lf 14093884496544902529086)) (node (node (lf 3825541159) (lf 1116987273641623596) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 1026943867054456922) (lf 15638143177) (lf 15638143177)) (node (lf 136904835916005) (lf 792721505682587674) (lf 136904835916005) (lf 136904835916005)) (lf 3375425))) (node (node (node (lf 79791760605869320014184452) (lf 3408255) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550840499) (lf 8265060178308352278580) (lf 12550840499) (lf 12550840499)) (node (lf 8855378520966094717072) (lf 127558583844968) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129454063665) (lf 103366441533496) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7674638256168252850316) (lf 1026922978548154426) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 94905178124558541550665770) (lf 1144016568389943354) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117012018962432152) (lf 828750301762093068) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 8523800679)) (node (node (lf 1812127759) (lf 1080987064797626464) (lf 1812127759) (lf 1812127759)) (node (lf 175926021685304) (lf 9372081009808703979598) (lf 175926021685304) (lf 175926021685304)) (node (lf 1013431976446263456) (lf 792721505279934484) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211529)) (node (node (lf 15637881001) (lf 9372026947921477763116) (lf 15637881001) (lf 15637881001)) (node (lf 5436448837) (lf 1144052852273938522) (lf 5436448837) (lf 5436448837)) (node (lf 909421) (lf 118757591285786) (lf 909421) (lf 909421)) (lf 3244369))) (node (node (node (lf 7379454317793767374980) (lf 1116987274514333740) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 93091568025196665124454420) (lf 1144013269855010868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974708232082422267924) (lf 16845766704) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1085498367650955440) (lf 127556100358206) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 83572884127876) (lf 1035940073407561804) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227823600260169882) (lf 1035940071327039564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794709) (lf 8191291194421656813580) (lf 794709) (lf 794709)) (lf 13872496543863466164280)) (node (node (lf 123156108083344) (lf 1135033558995271782) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412634141899923931268) (lf 1080987063388209236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132901) (lf 7010555462912068419604) (lf 130307766132901) (lf 130307766132901)) (lf 3490079)) (node (node (lf 90673421238059478307651620) (lf 1080976068271767598) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 9372081023002843512934) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056431) (lf 12349341752) (lf 2056431) (lf 2056431)) (lf 3473755)))) (node (node (node (node (lf 1138823) (lf 3539307) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488437388) (lf 123151745499182) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297806) (lf 1044959918052671508) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177957) (lf 6936768495413189017636) (lf 16175177957) (lf 16175177957))) (node (node (lf 918828891648401540) (lf 136348368306222) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416508055) (lf 9372080995515052818484) (lf 12416508055) (lf 12416508055)) (node (lf 135804653068487) (lf 15235317828) (lf 135804653068487) (lf 135804653068487)) (lf 2056419)) (node (node (lf 14563877015) (lf 125353251864660) (lf 14563877015) (lf 14563877015)) (node (lf 8389107757) (lf 9372026965513663807564) (lf 8389107757) (lf 8389107757)) (node (lf 69825364451407) (lf 999887087736700942) (lf 69825364451407) (lf 69825364451407)) (lf 2072827)) (node (node (lf 8412490009117514285188) (lf 9297969755648862617644) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 1026938369496268886) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 846764700942696470) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375413))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (node (lf 132503030833297) (lf 1135039055815114798) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595529) (lf 16845586458) (lf 132505178595529) (lf 132505178595529)) (node (lf 7449927727) (lf 103365904662576) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 1035926879268028468) (lf 5435957261) (lf 5435957261)) (node (lf 8120639541) (lf 1035930175722389562) (lf 8120639541) (lf 8120639541)) (node (lf 103972048106303450790821912) (lf 720654015100207116) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 7852564533)) (node (node (lf 102264984453258) (lf 123154228576346) (lf 102264984453258) (lf 102264984453258)) (node (lf 1040447) (lf 1035941170838716494) (lf 1040447) (lf 1040447)) (node (lf 6510338137) (lf 114358739402766) (lf 6510338137) (lf 6510338137)) (lf 140204310257855)) (node (node (lf 7046766629) (lf 9298122878036193493036) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 1135030259721961562) (lf 6107553867) (lf 6107553867)) (node (lf 136904835915977) (lf 882793498230161434) (lf 136904835915977) (lf 136904835915977)) (lf 3506497))) (node (node (node (lf 1384583) (lf 3539327) (lf 1384583) (lf 1384583)) (node (lf 1466531) (lf 927840484922605620) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 1022420480512458788) (lf 1728595) (lf 1728595)) (node (lf 13577312604388730732592) (lf 118759604551736) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013707411) (lf 1080966174076698682) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124557991190806554) (lf 9298185936127558189114) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510305365) (lf 6936714439023520940044) (lf 6510305365) (lf 6510305365)) (lf 16712130791)) (node (node (lf 6375563279) (lf 1080989263820882020) (lf 6375563279) (lf 6375563279)) (node (lf 4765294659) (lf 1117010363385823316) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 936836693356052500) (lf 1876195) (lf 1876195)) (lf 3326217)) (node (node (lf 3959808043) (lf 98962086723630) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 9372026976508780085344) (lf 114912724082829) (lf 114912724082829)) (node (lf 909387) (lf 828752502127525924) (lf 909387) (lf 909387)) (lf 3424597))) (node (node (node (lf 10403029131) (lf 1144008872412823596) (lf 10403029131) (lf 10403029131)) (node (lf 103916265447589) (lf 9150548929844295155764) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 16845832248) (lf 48934106488855) (lf 48934106488855)) (node (lf 958515) (lf 8191327254005001420868) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 1144026464464650316) (lf 1237015) (lf 1237015)) (node (lf 499771) (lf 1144026463994544204) (lf 499771) (lf 499771)) (node (lf 8389304397) (lf 720657313769357326) (lf 8389304397) (lf 8389304397)) (lf 136905775325369)) (node (node (lf 11476967587) (lf 1144046255673950320) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1035953265466703956) (lf 1630279) (lf 1630279)) (node (lf 134705543946405) (lf 96766955749396) (lf 134705543946405) (lf 134705543946405)) (lf 3227941)) (node (node (lf 97318390292621) (lf 113255738097710) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104501263) (lf 124805308317708) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859755) (lf 1044938478381236284) (lf 1859755) (lf 1859755)) (lf 3375457)))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169894) (lf 136347495645230) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 1022420479572934678) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484325) (lf 101166076067876) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301985295) (lf 837768495663366196) (lf 5301985295) (lf 5301985295)) (node (lf 12013854871) (lf 8412634134196832010298) (lf 12013854871) (lf 12013854871)) (node (lf 8191327264458147414166) (lf 1022439174492110918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1859763)) (node (node (lf 12416458905) (lf 136347495596039) (lf 12416458905) (lf 12416458905)) (node (lf 139100905971885) (lf 113255738146894) (lf 139100905971885) (lf 139100905971885)) (node (lf 6376054863) (lf 91268994875406) (lf 6376054863) (lf 6376054863)) (lf 14020088513050675347516)) (node (node (lf 56628003282983) (lf 918828887621337132) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399367) (lf 1135024762163773526) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498697) (lf 96767089967126) (lf 57731273498697) (lf 57731273498697)) (lf 3309881))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 131953275011216) (lf 837768492375031860) (lf 131953275011216) (lf 131953275011216)) (node (lf 132505178579145) (lf 124807187529788) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 7305793455477668479024) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456911) (lf 1135006071070359604) (lf 11879456911) (lf 11879456911)) (node (lf 12416622761) (lf 1144016568389894202) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509721) (lf 8191020978444014092300) (lf 123709622509721) (lf 123709622509721)) (lf 16712114357)) (node (node (lf 221205) (lf 131950321729626) (lf 221205) (lf 221205)) (node (lf 8523341871) (lf 1144027563506221134) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457315920) (lf 127552879132686) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148555360443547838)) (node (node (lf 11879653543) (lf 1080958476085837868) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 1144039658134208602) (lf 13893198019) (lf 13893198019)) (node (lf 136905372803273) (lf 91269800181786) (lf 136905372803273) (lf 136905372803273)) (lf 3342661))) (node (node (node (lf 1384581) (lf 837764097616855084) (lf 1384581) (lf 1384581)) (node (lf 1482805) (lf 9298086853637220974644) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 16845668388) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 108864268189756) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 1144016568860000314) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 9372080998813587701818) (lf 103916399648939) (lf 103916399648939)) (node (lf 6107603021) (lf 8191147079233580695564) (lf 6107603021) (lf 6107603021)) (lf 17114783959)) (node (node (lf 6375858199) (lf 1135032459483644004) (lf 6375858199) (lf 6375858199)) (node (lf 13624729795) (lf 125351037190228) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 10738630676) (lf 1876069) (lf 1876069)) (lf 3162383)) (node (node (lf 11611234443) (lf 918836583665713198) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027697860) (lf 9372026978707803340900) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 614443) (lf 855780696961564720) (lf 614443) (lf 614443)) (lf 3178841))) (node (node (node (lf 11476787339) (lf 113254932529157) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 1116991671688183860) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110882003) (lf 1022431477239513148) (lf 122610110882003) (lf 122610110882003)) (node (lf 811059) (lf 8560226107782356140102) (lf 811059) (lf 811059))) (node (node (lf 14429642899) (lf 1008919575154917454) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860085) (lf 1008918473160212556) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 82472901722126) (lf 1826911) (lf 1826911)) (lf 136904835801273)) (node (node (lf 1351717) (lf 1144052852877934716) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 1144039658134208596) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003056068993060733092) (lf 103364025614356) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309863)) (node (node (lf 97318390243469) (lf 6040485934) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300615) (lf 15234859020) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224444023323630321834) (lf 1044939577892864062) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424613)))) (node (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 1135030259721961518) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 1022439171270885398) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980484269) (lf 8560081975002093977638) (lf 16980484269) (lf 16980484269))) (node (node (lf 927820697673220230) (lf 98961684070405) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16577257623) (lf 9371864826031473524794) (lf 16577257623) (lf 16577257623)) (node (lf 9076798001593970114710) (lf 15235416144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389599349)) (node (node (lf 483355) (lf 138547525812308) (lf 483355) (lf 483355)) (node (lf 138551150198956) (lf 1135020364117213262) (lf 138551150198956) (lf 138551150198956)) (node (lf 140202833862871) (lf 101164599672846) (lf 140202833862871) (lf 140202833862871)) (lf 139105000063164)) (node (node (lf 1035920284480454790) (lf 94564040474668) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 9150621006130030886998) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642341) (lf 114359276273686) (lf 66528037642341) (lf 66528037642341)) (lf 3473723))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (node (lf 3959857203) (lf 9297996781644673400884) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353737) (lf 124807858618438) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040911055) (lf 114361021104176) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 918836587491065914) (lf 14026940557) (lf 14026940557)) (node (lf 16711622809) (lf 1035930175722438714) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930329) (lf 6936669403027247153164) (lf 136904298930329) (lf 136904298930329)) (lf 2023543)) (node (node (lf 4093812749) (lf 138546787336199) (lf 4093812749) (lf 4093812749)) (node (lf 4228325425) (lf 9298194954321929224270) (lf 4228325425) (lf 4228325425)) (node (lf 123709622460577) (lf 720660612706942996) (lf 123709622460577) (lf 123709622460577)) (lf 3514795)) (node (node (lf 12416524453) (lf 9298185928430976794668) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 1135039055815114842) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855486620552901755048) (lf 103364428267546) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440975))) (node (node (node (lf 1646737) (lf 94566926204972) (lf 1646737) (lf 1646737)) (node (lf 31339638464533) (lf 1026919677798547508) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385285) (lf 16845684774) (lf 5973385285) (lf 5973385285)) (node (lf 1085498367919587536) (lf 127555966140476) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5704687637) (lf 963882479369502796) (lf 5704687637) (lf 5704687637)) (node (lf 105015911211163) (lf 963882476215369804) (lf 105015911211163) (lf 105015911211163)) (node (lf 745549) (lf 103363488743436) (lf 745549) (lf 745549)) (lf 2023639)) (node (node (lf 10805772432) (lf 1144039658738401380) (lf 10805772432) (lf 10805772432)) (node (lf 1613893) (lf 138546787336276) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 7305649324896429572116) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162391)) (node (node (lf 1417261) (lf 1144016568389681198) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 9298240003512342544486) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056429) (lf 855785095008075832) (lf 2056429) (lf 2056429)) (lf 3342681))) (node (node (node (lf 7453250302387237781643) (lf 8926167086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 8486529193584326639668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653084887) (lf 1044959920737026108) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056437) (lf 122059750096976) (lf 2056437) (lf 2056437))) (node (node (lf 3825410071) (lf 1117005966212005966) (lf 3825410071) (lf 3825410071)) (node (lf 4094074925) (lf 1144026463994593356) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701911) (lf 6936669404126758780942) (lf 69825498701911) (lf 69825498701911)) (lf 9187586568371679461560)) (node (node (lf 88255274378863047984037892) (lf 94563637510188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 1144040757645852756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 108861583835156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457325)) (node (node (lf 130304007577741) (lf 136347495596078) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606508239) (lf 87970460688398) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584194637) (lf 999913477223727184) (lf 7584194637) (lf 7584194637)) (lf 3408231))))) (node (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (node (lf 8707655931444491223180) (lf 1080981565829988398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 15234875406) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389501005) (lf 15570567272) (lf 8389501005) (lf 8389501005))) (node (node (lf 774698310208405636) (lf 125353251864622) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819308711) (lf 9371981916323250487348) (lf 12819308711) (lf 12819308711)) (node (lf 122609976631495) (lf 1044959920871243838) (lf 122609976631495) (lf 122609976631495)) (lf 2023651)) (node (node (lf 10268893333) (lf 8926216276) (lf 10268893333) (lf 10268893333)) (node (lf 1024061) (lf 8486529206778466173004) (lf 1024061) (lf 1024061)) (node (lf 52232909938767) (lf 846764700405825550) (lf 52232909938767) (lf 52232909938767)) (lf 1040507)) (node (node (lf 125905692598437) (lf 810742496966901804) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 1144050653250650196) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 720660612841160726) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457327))) (node (node (node (lf 303109) (lf 3408249) (lf 303109) (lf 303109)) (node (lf 7583703081) (lf 1080990361923141678) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573325) (lf 137999447965722) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584210991) (lf 127554489745446) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473615) (lf 1008905281503756340) (lf 3288473615) (lf 3288473615)) (node (lf 1107989974287171734) (lf 963872580610719802) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526963769429) (lf 15235530846) (lf 66526963769429) (lf 66526963769429)) (lf 8389566549)) (node (node (lf 10403070090) (lf 1117010364258517078) (lf 10403070090) (lf 10403070090)) (node (lf 8523341883) (lf 9371909873022863589454) (lf 8523341883) (lf 8523341883)) (node (lf 139653010940110) (lf 104463134605326) (lf 139653010940110) (lf 139653010940110)) (lf 14093884496544902398014)) (node (node (lf 7046766631) (lf 1135001672419541036) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1035951066443415642) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 828750302701617178) (lf 136905372803303) (lf 136905372803303)) (lf 3408193))) (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 12148170915) (lf 8412634130898297126964) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906966672) (lf 1859744) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992464) (lf 7969876246530466807864) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 1026922978682372154) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 8855446063959214129210) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150593986187843141784) (lf 846764700271607820) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 8523800663)) (node (node (lf 4228079639) (lf 1117015861816655968) (lf 4228079639) (lf 4228079639)) (node (lf 175926021685296) (lf 117653784674388) (lf 175926021685296) (lf 175926021685296)) (node (lf 123709555343520) (lf 828750302298963988) (lf 123709555343520) (lf 123709555343520)) (lf 3227913)) (node (node (lf 1400875) (lf 9372062976718496792620) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9371972933313251541088) (lf 44535388872717) (lf 44535388872717)) (node (lf 893003) (lf 122056126218266) (lf 893003) (lf 893003)) (lf 3260753))) (node (node (node (lf 1138699) (lf 1135001673023848492) (lf 1138699) (lf 1138699)) (node (lf 103916265447603) (lf 963869282344288308) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 1022420481854636088) (lf 1761367) (lf 1761367)) (node (lf 1085497268139327664) (lf 8191291225207982391364) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 810731505810817156) (lf 1080976069681348684) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548349) (lf 1080976068271833164) (lf 1548349) (lf 1548349)) (node (lf 8389402701) (lf 114358605185036) (lf 8389402701) (lf 8389402701)) (lf 13872496543863466033208)) (node (node (lf 123156108083344) (lf 1144040758115811430) (lf 123156108083344) (lf 123156108083344)) (node (lf 1026930679425286276) (lf 1117015860944044116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644037) (lf 7231916391796985692180) (lf 134705812644037) (lf 134705812644037)) (lf 3522847)) (node (node (lf 90673421238059478307651596) (lf 1144026463994478638) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232238784527) (lf 9298276037806919712880) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958091) (lf 936852087324147772) (lf 1958091) (lf 1958091)) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 125351037190190) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 15234924564) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980517101) (lf 7010555471708161441828) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 138547391594542) (lf 1171471) (lf 1171471)) (node (lf 16577405079) (lf 918836584202731578) (lf 16577405079) (lf 16577405079)) (node (lf 122609976533143) (lf 16845930564) (lf 122609976533143) (lf 122609976533143)) (lf 2056403)) (node (node (lf 10805780629) (lf 126452763508820) (lf 10805780629) (lf 10805780629)) (node (lf 103916399665325) (lf 9372062994310682837068) (lf 103916399665325) (lf 103916399665325)) (node (lf 6376087631) (lf 10738581518) (lf 6376087631) (lf 6376087631)) (lf 2089211)) (node (node (lf 8412526037914533249156) (lf 8412553061706957799468) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 1035945568885227606) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 855771900197453846) (lf 1908841) (lf 1908841)) (lf 3391797))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 97318323159184) (lf 1135043453861691438) (lf 97318323159184) (lf 97318323159184)) (node (lf 132506252353743) (lf 124805576917028) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523735119) (lf 7969849220534656024624) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436219409) (lf 1080962875541815348) (lf 5436219409) (lf 5436219409)) (node (lf 8120639529) (lf 1080966172667183162) (lf 8120639529) (lf 8120639529)) (node (lf 103972048137830297449857048) (lf 720657313635139596) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 7852433461)) (node (node (lf 102264984453258) (lf 125353251864666) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228341807) (lf 1080977167783510094) (lf 4228341807) (lf 4228341807)) (node (lf 6510338129) (lf 8191327224318187470862) (lf 6510338129) (lf 6510338129)) (lf 140203773386943)) (node (node (lf 3825606697) (lf 9371909854331165917228) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 1144037459110920282) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803301) (lf 999887088542007322) (lf 136905372803301) (lf 136905372803301)) (lf 3522881))) (node (node (node (lf 1646727) (lf 138547391594503) (lf 1646727) (lf 1646727)) (node (lf 1466515) (lf 927840485325258804) (lf 1466515) (lf 1466515)) (node (lf 5839167571) (lf 1022424878559035428) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 122058139484216) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161191059) (lf 1116994971095728186) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559987) (lf 9298239979323086733370) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510305357) (lf 7674584201973245181964) (lf 6510305357) (lf 6510305357)) (lf 16712130775)) (node (node (lf 6375858203) (lf 1117018060839911524) (lf 6375858203) (lf 6375858203)) (node (lf 13356277955) (lf 1135024762163740756) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 972865490375082004) (lf 1892579) (lf 1892579)) (lf 3178765)) (node (node (lf 3959775267) (lf 1008905279020367918) (lf 3959775267) (lf 3959775267)) (node (lf 112713566560397) (lf 9298194966416557129828) (lf 112713566560397) (lf 112713566560397)) (node (lf 909355) (lf 11007164452) (lf 909355) (lf 909355)) (lf 3424599))) (node (node (node (lf 11476770955) (lf 98964972404782) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 1008905279020679220) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 1130507972691607612) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 118760409858116) (lf 974947) (lf 974947))) (node (node (lf 10256777027746147745798) (lf 113258623828046) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8389107771) (lf 963882476483821644) (lf 8389107771) (lf 8389107771)) (node (lf 696397) (lf 81373390077966) (lf 696397) (lf 696397)) (lf 136905641238745)) (node (node (lf 12013838499) (lf 1135043454465704056) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 1080989262411497556) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 7231952420594004721684) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309861)) (node (node (lf 95119232770189) (lf 1117005965339246638) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 1022420478901846028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056395) (lf 12617777212) (lf 2056395) (lf 2056395)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169870) (lf 138546787336238) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 1130507970141470742) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906676941) (lf 103365099356196) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723237347941498886) (lf 837768495797583924) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12819161239) (lf 8855355991966666555450) (lf 12819161239) (lf 12819161239)) (node (lf 9076798002144061571222) (lf 15235334214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1728691)) (node (node (lf 14563942553) (lf 138546787287045) (lf 14563942553) (lf 14563942553)) (node (lf 103916332548268) (lf 1008919572671791182) (lf 103916332548268) (lf 103916332548268)) (node (lf 8523604055) (lf 7010555459613533536270) (lf 8523604055) (lf 8523604055)) (lf 139105000128748)) (node (node (lf 10846892702916925472774) (lf 8265060173910305767468) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270279) (lf 1144031961552732246) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642343) (lf 101165136543766) (lf 66528037642343) (lf 66528037642343)) (lf 3359035))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 131953274978448) (lf 837768492777685044) (lf 131953274978448) (lf 131953274978448)) (node (lf 132506252353741) (lf 138001327063100) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114734831) (lf 7674728336952530599984) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940559) (lf 1135006071204577332) (lf 14026940559) (lf 14026940559)) (node (lf 12416622745) (lf 963872580879171642) (lf 12416622745) (lf 12416622745)) (node (lf 136903762043081) (lf 81373255860236) (lf 136903762043081) (lf 136903762043081)) (lf 16980549861)) (node (node (lf 4093861901) (lf 136348368306266) (lf 4093861901) (lf 4093861901)) (node (lf 17114325179) (lf 8855446074954330406990) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179345) (lf 720658413683654676) (lf 123710025179345) (lf 123710025179345)) (lf 9408965512754617893054)) (node (node (lf 12416524455) (lf 1116987273641672748) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 1080990361923141722) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803241) (lf 8191147086930162090010) (lf 136905372803241) (lf 136905372803241)) (lf 3227975))) (node (node (node (lf 1646725) (lf 837764097751072812) (lf 1646725) (lf 1646725)) (node (lf 29140480991253) (lf 963869282075836468) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 1130506871703568422) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 114361826410556) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013756563) (lf 1144016568994218042) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 927853679062138956) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389353557) (lf 8560081960708442816524) (lf 8389353557) (lf 8389353557)) (lf 2089207)) (node (node (lf 6375858191) (lf 1144039658134208517) (lf 6375858191) (lf 6375858191)) (node (lf 14161600707) (lf 126450683035732) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 6125057704176870785044) (lf 57731139018789) (lf 57731139018789)) (lf 3195157)) (node (node (lf 12550758563) (lf 102260219002926) (lf 12550758563) (lf 12550758563)) (node (lf 936861435992506508) (lf 9298276031209849946212) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 109412288176133264657432618) (lf 972874287273410608) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3211609))) (node (node (node (lf 13624270987) (lf 113258623778862) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 1135006070466101300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 1022435875286089788) (lf 119311441748167) (lf 119311441748167)) (node (lf 679987) (lf 114362497499206) (lf 679987) (lf 679987))) (node (node (lf 963853893275631750) (lf 1026933973664432206) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124077) (lf 1080976068271882316) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034767) (lf 720660612304289806) (lf 53332690034767) (lf 53332690034767)) (lf 1121531563521933528)) (node (node (lf 55528894308389) (lf 810742494416715820) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 1080990361923141716) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 104463537258516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375405)) (node (node (lf 130304007577765) (lf 123151745450030) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609573945547) (lf 16845471756) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941613) (lf 12751994942) (lf 1941613) (lf 1941613)) (lf 3457381)))) (node (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719405) (lf 1035953265466703918) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192777) (lf 1130525562327777302) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906480301) (lf 96768163708966) (lf 15906480301) (lf 15906480301))) (node (node (lf 113259362508934) (lf 98964972666932) (lf 113259362508934) (lf 113259362508934)) (node (lf 855785096216887446) (lf 927843783457488954) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1777753) (lf 16846028880) (lf 1777753) (lf 1777753)) (lf 8121131109)) (node (node (lf 745499) (lf 139646903238740) (lf 745499) (lf 745499)) (node (lf 138551150149804) (lf 1144027563506171982) (lf 138551150149804) (lf 138551150149804)) (node (lf 140202833862863) (lf 103363622961166) (lf 140202833862863) (lf 140202833862863)) (lf 1139548161054703804)) (node (node (lf 1384489) (lf 1008900880974118956) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 9298239994716249522262) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642313) (lf 118757322850326) (lf 66528037642313) (lf 66528037642313)) (lf 3506491))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (node (lf 3959840803) (lf 9371783757939645825076) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353681) (lf 124808529707088) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718415) (lf 118759067680816) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879587985) (lf 927843786745823290) (lf 11879587985) (lf 11879587985)) (node (lf 136901614280857) (lf 1080966172667232314) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117015867454570696) (lf 8191048000041778364428) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 8523817079)) (node (node (lf 172045) (lf 138547525812314) (lf 172045) (lf 172045)) (node (lf 4094107697) (lf 9298239990318203011150) (lf 4094107697) (lf 4094107697)) (node (lf 123709958062288) (lf 6936669407425293664276) (lf 123709958062288) (lf 123709958062288)) (lf 3547567)) (node (node (lf 15637749925) (lf 9371972904725949218860) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921869) (lf 1144046255204073562) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150634525732254580904) (lf 7674701303260138422298) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457359))) (node (node (node (lf 1384601) (lf 1026915281966759980) (lf 1384601) (lf 1384601)) (node (lf 33538661720085) (lf 1080962874132299828) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973385237) (lf 1022420481317765168) (lf 5973385237) (lf 5973385237)) (node (lf 1085498367919587504) (lf 107764890763326) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 83418980840614172431630340) (lf 112159112249420) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150620029098) (lf 112156226519116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1024091) (lf 104463000387596) (lf 1024091) (lf 1024091)) (lf 2039929)) (node (node (lf 123156108083344) (lf 1080990363332509798) (lf 123156108083344) (lf 123156108083344)) (node (lf 55531042086981) (lf 139646433181780) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 8560027921910960783380) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211543)) (node (node (lf 26941055082509) (lf 927853678659469358) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 9372026979807314968678) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941707) (lf 882806692772347960) (lf 1941707) (lf 1941707)) (lf 3359067))) (node (node (node (lf 5167751181) (lf 117656670355502) (lf 5167751181) (lf 5167751181)) (node (lf 9002857884217955877012) (lf 8855464075059188760628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 1130531062436134972) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007267) (lf 122060286967896) (lf 2007267) (lf 2007267))) (node (node (lf 5972893719) (lf 1135020364721520718) (lf 5972893719) (lf 5972893719)) (node (lf 499765) (lf 8412724216084984234060) (lf 499765) (lf 499765)) (node (lf 6510338135) (lf 7969687072256372719630) (lf 6510338135) (lf 6510338135)) (lf 1121531562716496056)) (node (node (lf 88255274414891845003001860) (lf 94564040163372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 1117024657037197396) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 114359142055956) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522861)) (node (node (lf 103915460010125) (lf 138546787287086) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945487) (lf 1022420479036063758) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584194605) (lf 13959954512) (lf 7584194605) (lf 7584194605)) (lf 3424615))))) (node (node (node (node (node (lf 1335429) (lf 3391851) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486540) (lf 1135024762163740718) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8191291231262545068174) (lf 16845488142) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389500973) (lf 7674593222366639472676) (lf 8389500973) (lf 8389500973))) (node (node (lf 918813498284261508) (lf 126452763508782) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819308695) (lf 9372026952319524274228) (lf 12819308695) (lf 12819308695)) (node (lf 122609976631447) (lf 15235268670) (lf 122609976631447) (lf 122609976631447)) (lf 2023635)) (node (node (lf 10805780631) (lf 123154228576340) (lf 10805780631) (lf 10805780631)) (node (lf 4094074925) (lf 9371972922318135263308) (lf 4094074925) (lf 4094074925)) (node (lf 69825364451415) (lf 855771899660582926) (lf 69825364451415) (lf 69825364451415)) (lf 1007707)) (node (node (lf 125906229502117) (lf 8264952087519248678956) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 1144052852273938516) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 6936669408524805292054) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506479))) (node (node (node (lf 565253) (lf 3424633) (lf 565253) (lf 565253)) (node (lf 7583703057) (lf 1117019159478976558) (lf 7583703057) (lf 7583703057)) (node (lf 132505178595533) (lf 1130507970409906202) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735143) (lf 7231952435987167510576) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 1026919680013271092) (lf 5435957263) (lf 5435957263)) (node (lf 1107989973884518550) (lf 102260621869114) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526426865737) (lf 15571116136) (lf 66526426865737) (lf 66526426865737)) (lf 8389566517)) (node (node (lf 12483518610) (lf 1135024762768031830) (lf 12483518610) (lf 12483518610)) (node (lf 516143) (lf 1008919572671840334) (lf 516143) (lf 516143)) (node (lf 139652943757518) (lf 107761669537806) (lf 139652943757518) (lf 139652943757518)) (lf 14093884496544365527102)) (node (node (lf 3288670245) (lf 1144008871808499756) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 1080987063388209242) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404873) (lf 846764701211131930) (lf 132506789404873) (lf 132506789404873)) (lf 3440961))) (node (node (node (lf 1187975) (lf 3473791) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 8855355988668131672116) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906933904) (lf 2056352) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510992432) (lf 107764488110136) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10134659219) (lf 1035930177802911802) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 9298167921729048674362) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454455960) (lf 999887087602483212) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 7986798679)) (node (node (lf 6375563287) (lf 1135030260326170720) (lf 6375563287) (lf 6375563287)) (node (lf 175925887434800) (lf 1008923970718318676) (lf 175925887434800) (lf 175925887434800)) (node (lf 827491) (lf 846764700808478740) (lf 827491) (lf 827491)) (lf 3260681)) (node (node (lf 3154485291) (lf 9372080991117006307372) (lf 3154485291) (lf 3154485291)) (node (lf 5436448781) (lf 9371981940512506298464) (lf 5436448781) (lf 5436448781)) (node (lf 892971) (lf 127553684439066) (lf 892971) (lf 892971)) (lf 3342673))) (node (node (node (lf 1006739467) (lf 1135001673158066220) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 8265105214304626065460) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 1022435875017654328) (lf 52232775721031) (lf 52232775721031)) (node (lf 974965) (lf 8560226106682844512324) (lf 974965) (lf 974965))) (node (node (lf 98966046916740) (lf 1117004866700378188) (lf 98966046916740) (lf 98966046916740)) (node (lf 4094124085) (lf 1117004865827668044) (lf 4094124085) (lf 4094124085)) (node (lf 794701) (lf 118756651761676) (lf 794701) (lf 794701)) (lf 136905775456473)) (node (node (lf 2617548835) (lf 1144040758250029158) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 1135030259721961556) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134705812644005) (lf 8191147083631627206676) (lf 134705812644005) (lf 134705812644005)) (lf 3178789)) (node (node (lf 90673421238057828838834188) (lf 113255335444526) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 43435743043599) (lf 9372081028500401651824) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958059) (lf 972880884343177276) (lf 1958059) (lf 1958059)) (lf 3539291)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 34637770711055) (lf 126450683035694) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092016033906830) (lf 1130488178931875862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177933) (lf 8560081973902582349860) (lf 16175177933) (lf 16175177933))) (node (node (lf 3154255887) (lf 139646903238702) (lf 3154255887) (lf 3154255887)) (node (lf 12819259559) (lf 918836584605384762) (lf 12819259559) (lf 12819259559)) (node (lf 135804116066455) (lf 1022431477910601798) (lf 135804116066455) (lf 135804116066455)) (lf 2056371)) (node (node (lf 12416393365) (lf 131950321729620) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 9372081008709192351820) (lf 139100906021045) (lf 139100906021045)) (node (lf 8523604059) (lf 6493992582353198022670) (lf 8523604059) (lf 8523604059)) (lf 2056379)) (node (node (lf 8412526040113757855876) (lf 9297996777246626889772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047159881) (lf 1080981565830021206) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243941) (lf 999887088273571862) (lf 62129454243941) (lf 62129454243941)) (lf 3424565))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 131953275011240) (lf 1144052852273938478) (lf 131953275011240) (lf 131953275011240)) (node (lf 123709085573265) (lf 124806382223408) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735087) (lf 8560145030894435418160) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 1116991672560844852) (lf 9731956877) (lf 9731956877)) (node (lf 8120639513) (lf 1116994970223018042) (lf 8120639513) (lf 8120639513)) (node (lf 123709622509769) (lf 6936642381429482881036) (lf 123709622509769) (lf 123709622509769)) (lf 16980582645)) (node (node (lf 1812111373) (lf 125353386082394) (lf 1812111373) (lf 1812111373)) (node (lf 69823216705583) (lf 1117005965339344974) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 118756785979406) (lf 53332690018385) (lf 53332690018385)) (lf 1148555360443678942)) (node (node (lf 7046897705) (lf 1008900880974168108) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 1117018059967332442) (lf 13758980291) (lf 13758980291)) (node (lf 136904835899593) (lf 10738679834) (lf 136904835899593) (lf 136904835899593)) (lf 3547567))) (node (node (node (lf 1187973) (lf 94566925844524) (lf 1187973) (lf 1187973)) (node (lf 12550824099) (lf 8265069185507607035956) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 1044959919126413348) (lf 6107603027) (lf 6107603027)) (node (lf 132507192074417) (lf 127555697705016) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403111059) (lf 1135009369605242938) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559979) (lf 9298276008120105762874) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389402715) (lf 6789194529629104635916) (lf 8389402715) (lf 8389402715)) (lf 2040055)) (node (node (lf 4228046863) (lf 1117018059967332359) (lf 4228046863) (lf 4228046863)) (node (lf 13624713411) (lf 1144031961552699476) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 999887088139354132) (lf 1859779) (lf 1859779)) (lf 3195149)) (node (node (lf 11611234467) (lf 1080962874132037678) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 9371981942711529554020) (lf 114912724033677) (lf 114912724033677)) (node (lf 811083) (lf 11141382182) (lf 811083) (lf 811083)) (lf 3473751))) (node (node (node (lf 13624254603) (lf 102263507337262) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 1026919677798596660) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1022424880169648188) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974931) (lf 122058944790596) (lf 974931) (lf 974931))) (node (node (lf 118207768879251) (lf 963883579015348302) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064504365) (lf 8265105227498765598796) (lf 33539064504365) (lf 33539064504365)) (node (lf 1024085) (lf 720658413281001486) (lf 1024085) (lf 1024085)) (lf 136905641238713)) (node (node (lf 11476983971) (lf 1144050653720461432) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 1117018059967332436) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074085041039229092) (lf 7969822183543728963604) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162407)) (node (node (lf 103915460059277) (lf 1135020364117164078) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 1022431474018287628) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056363) (lf 882809991307231294) (lf 2056363) (lf 2056363)) (lf 3375461)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122137102) (lf 139646433181742) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192783) (lf 1022425977131155478) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676909) (lf 107763145932836) (lf 15906676909) (lf 15906676909))) (node (node (lf 79174434898054) (lf 918833288956182580) (lf 79174434898054) (lf 79174434898054)) (node (lf 16577454247) (lf 9150503897146556252218) (lf 16577454247) (lf 16577454247)) (node (lf 9076770979996205891734) (lf 16845946950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9224480056518695862450)) (node (node (lf 14564139161) (lf 138547391594580) (lf 14564139161) (lf 14564139161)) (node (lf 1135011022429913260) (lf 1080977167783460942) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8523604047) (lf 8560081961807954444302) (lf 8523604047) (lf 8523604047)) (lf 1139548161054703804)) (node (node (lf 10847144904496058220550) (lf 8855355984270085161004) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012103) (lf 8855446079352376918102) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755017) (lf 103364159832086) (lf 66527500755017) (lf 66527500755017)) (lf 3391803))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (node (lf 1080961228892078224) (lf 8412553066105004310580) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123709085556881) (lf 124807321747518) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194319) (lf 107763951239216) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715085) (lf 1144013270325116980) (lf 10805715085) (lf 10805715085)) (node (lf 16711622837) (lf 9298122885732774887482) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043033) (lf 720658413146783756) (lf 136903762043033) (lf 136903762043033)) (lf 16980549813)) (node (node (lf 221197) (lf 138546787336197) (lf 221197) (lf 221197)) (node (lf 17047216314) (lf 9298167932724164952142) (lf 17047216314) (lf 17047216314)) (node (lf 123710025179297) (lf 6789077440436839301140) (lf 123710025179297) (lf 123710025179297)) (lf 3162371)) (node (node (lf 15637749927) (lf 1135001672419590188) (lf 15637749927) (lf 15637749927)) (node (lf 927853687049044106) (lf 1135033558256894042) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9150666052579048063176) (lf 96767358402586) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359055))) (node (node (node (lf 1253521) (lf 918828890909671468) (lf 1253521) (lf 1253521)) (node (lf 33538930286629) (lf 98962086985780) (lf 33538930286629) (lf 33538930286629)) (node (lf 117661905731730) (lf 1044959919260631078) (lf 117661905731730) (lf 117661905731730)) (node (lf 132507057660081) (lf 118759872987196) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161240211) (lf 927853682350473292) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 927853679464792140) (lf 103916399583387) (lf 103916399583387)) (node (lf 745557) (lf 96766418878476) (lf 745557) (lf 745557)) (lf 16577781975)) (node (node (lf 1288081174635429902) (lf 1144039658604183652) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 14161633475) (lf 131948912263252) (lf 14161633475) (lf 14161633475)) (node (lf 59930162274341) (lf 6936714443421567451156) (lf 59930162274341) (lf 59930162274341)) (lf 3277077)) (node (node (lf 12550758539) (lf 102260621656110) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 9372063007504822370404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958125) (lf 999895885037682736) (lf 1958125) (lf 1958125)) (lf 3227993))) (node (node (node (lf 11476885643) (lf 113254932529159) (lf 11476885643) (lf 11476885643)) (node (lf 9002857885867424759972) (lf 1144013269855060020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 1022439173821022268) (lf 119311441748119) (lf 119311441748119)) (node (lf 111830139851395718072385586) (lf 118760544075846) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 1026933973798649934) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 1117004865827717196) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701915) (lf 6493947546356924235790) (lf 69825498701915) (lf 69825498701915)) (lf 1121531563521933496)) (node (node (lf 55528894341157) (lf 918828887084220460) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 1117019159478976596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 7969876226739257507860) (lf 1892455) (lf 1892455)) (lf 3391789)) (node (node (lf 103915728511117) (lf 126450682986542) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609573945543) (lf 1130488178395004942) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194661) (lf 13288865862) (lf 7584194661) (lf 7584194661)) (lf 3539301)))) (node (node (node (node (lf 1089541) (lf 3539315) (lf 1089541) (lf 1089541)) (node (lf 62125695688749) (lf 1080989262411497518) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192721) (lf 15234940950) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 101166210285606) (lf 1957999) (lf 1957999))) (node (node (lf 113259295359110) (lf 98961684070407) (lf 113259295359110) (lf 113259295359110)) (node (lf 1107989974287270054) (lf 927843783860142138) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332287348821) (lf 1022439175700070488) (lf 53332287348821) (lf 53332287348821)) (lf 8121131093)) (node (node (lf 6107389979) (lf 139647037456468) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 963883575995449422) (lf 1564735) (lf 1564735)) (node (lf 140202699579599) (lf 7231979438893234110478) (lf 140202699579599) (lf 140202699579599)) (lf 2089087)) (node (node (lf 2751782949) (lf 1026915279752036396) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 9372026971011221946454) (lf 14564335817) (lf 14564335817)) (node (lf 108807751488355205353373736) (lf 122055857782806) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522875))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 3959840787) (lf 918833285667848244) (lf 3959840787) (lf 3959840787)) (node (lf 8855446076609906966728) (lf 124809066578008) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144046262788341966) (lf 122057602613296) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 14027071633) (lf 102263507550266) (lf 14027071633) (lf 14027071633)) (node (lf 1116994424494424216) (lf 1116994970223067194) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1008925627905540248) (lf 84671790792716) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8121147495)) (node (node (lf 499733) (lf 139646903238746) (lf 499733) (lf 499733)) (node (lf 1441185969646010416) (lf 9298276019115222040654) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 123709958062240) (lf 8191048004439824875540) (lf 123709958062240) (lf 123709958062240)) (lf 3383707)) (node (node (lf 12416589993) (lf 9371981911925203976236) (lf 12416589993) (lf 12416589993)) (node (lf 42336231399437) (lf 1135043453861691482) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579047833768) (lf 104463939911706) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490127))) (node (node (node (lf 1646745) (lf 1035922481221517356) (lf 1646745) (lf 1646745)) (node (lf 93091568025198314593337380) (lf 1116991671688134708) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 11811971120) (lf 48933972254741) (lf 48933972254741)) (node (lf 8892402629997261095088) (lf 8191291221909447508030) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 99516071190675) (lf 1008918475643289676) (lf 99516071190675) (lf 99516071190675)) (node (lf 9224227824150620029082) (lf 1008918473160163404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510256205) (lf 8191237151226128269324) (lf 6510256205) (lf 6510256205)) (lf 66527500640313)) (node (node (lf 15033704600) (lf 1117019160351539302) (lf 15033704600) (lf 15033704600)) (node (lf 97926090784102505085681668) (lf 1026943867054456916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678058756990325784612) (lf 90169885884436) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3293463)) (node (node (lf 33538393350157) (lf 112155823800366) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 9298276032309361573990) (lf 1695823) (lf 1695823)) (node (lf 1941675) (lf 972878685319921720) (lf 1941675) (lf 1941675)) (lf 3391835))) (node (node (node (lf 81000834017446539126980612) (lf 117656804573230) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424645268) (lf 9298185932829023305780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 15235252284) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007251) (lf 127558247841886) (lf 2007251) (lf 2007251))) (node (node (lf 3825410069) (lf 1144027563976278094) (lf 3825410069) (lf 3825410069)) (node (lf 8389107765) (lf 8855446073854818779212) (lf 8389107765) (lf 8389107765)) (node (lf 69825498701903) (lf 84671925010446) (lf 69825498701903) (lf 69825498701903)) (lf 1121530463204868280)) (node (node (lf 99517413499043) (lf 1008900880973807660) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 1135039055815114836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 118757188632596) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359023)) (node (node (lf 130304812884109) (lf 139646433132590) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439695047) (lf 1130507969604599822) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389501029) (lf 999917875270238296) (lf 8389501029) (lf 8389501029)) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p28274 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc2b781bf018200bc031848b10ce1c3c640830305fe0bb442a81871129219e2f1868b0d06161c01f870f12c6234446282e905ce219c0c388b4918b31f462a857918e10e2e4c685e3071623140df85b50cb9263634185e30cf616cc32d8953873e1bd2462c92f070e17bc2f1870f131a19844628acb12a2254c03180bb040e26ea462c70f19020bb446288c3188e28de05f8062931b24bc1c3870f146e320418182ed131a23144618768946f24bc1c3870f159625444a98063045626ee4dd82e919010e2e49783870d0619ec37b85b50b663204635833d188e318c32c838a925f0e1c341870f0cf6167c640892f11ee1be2497c5ad057a24bc56582e714fd24be15e85ad05fe0bb451b459f8d0619ec37a81170ded0e1e341867b070e1be42cf88f7822a311a2cfc67b0d060e1c37b85b30b6a3dd47bc8c470b3e0e2e2f685e30cc232741c580bd00c63b4401c8c970812301c1f188f68b3f167c26a84e1160a24bc4968062960b10e421e8afd09b22e8a1c3cf751ef2178c1c3866109de167e5a984cf0b3d2a4e256874780861d1c3ec459f96a62d7c26c843515c10e1e3878f771eea0e1c32c838b043616942d982a905ca17b42cf83d906d1200e3eb88210f851da611580628b3f2fd464e870d0bda1c3c1eb8c8d078a2c145498b07064a3df4794438b993a17b4017802907ae32345fa83c511c10e1e7ba870d0d06178c33d86410dba197432d86f5037e03041cf81171f0232a47c181db03ee07c45fa8c53004206ac1c3859f100620bc3b4817b02ce316c142848b19120ca44424387870e0e2c64b8c8d007e00bc0314f838e1e0c6a3b5c8210ed53e064ab895b00c53dd634585e30e1e19ec2d68f750cba15bc0f883169eff02d40314f7d9d0e0d027bdc11700c53de65d8870f1596047c61581298e1e049e0948011024d3dde0fb831a9eeb1a2c34186b30b5a1bdc135856e9ee7072417b82c69edb0b1c7b684c89ee30a9c14f80cf021203d20d3c1a702f13dbe05f816300be111a7b6c79f0f5e1f9a7b5c70d0da218e439841cd839207340bc4f6990521f323dfc7ed0f7d3d9e08b81bf1ecb03040314f638f5e1e7a3ffc8170ffd3bee2ea8efb0f353d8610e82149ebf0dd42c24f5d907e1e54391c7050e4619c41614f5b9d6620c27acc061046d3d5e1918e8a9eab1c3c188871a8f6f21043db4f5386da15ea7a8c58f0c8d3d3e0df82be9e9b21043d14f4b86063d2610e83449e8f0eb41e948078e8e010a3dcc807106a1ee23c9c7e90f253d162c185bc8e7f1cfc3ba4f438c1e196a7a0c6210e413cfe40485d49e7b18d43974f3b8da61cba79cc7030d8a1c9239cc73910653cde39f88310e253cd63d183448fbb21043ee47278e0a1c9a799c05b00be0572798c62d0e4d13060af8e02897b20cc41a87a4846712f402f84c0845f08cc02c822e89331c3c19a8e808927126434384929e5f18dc2f94f2d876a0ecc00e4f2b8f123ca638286c30c4e1c8a2bfc5490afd3c9e2a6863b06ea1b5c2c54f25875a3c2a791c1b7036215ba790c54d0aa2066a402c73f100a17523f2c5d510622104402473b8e761f9277acef514e53c7e41a87de9e3b0ec41d7801c888b11143ef4f1b803204921abc07906ae035c00e4f198622186c1014f178446191a3fec7fd10893c562a7855100393c4e30c871a9e2320cc41a88109e1f3a144074f0d8efe21044074f0b8c3a3b5a784c6211e0f1c143914f058a961ad4309856e8f133bc441f473d8e7a1e2277ec7051df91ff641487fc9e07072c1094e919d221752780c7ff102e1f3a77fc209017208d277ec1c706520874775c7291dd6084a77dc81710113be62e983ee9def113423747218e0a1c8277ac4d714bd3bce0e5822104253bc642088309ddf205c3c24eed8e0a072c19782190e523bae3c28817108d1d1e40687469dd3093434b80d305413b9e1a683789dcb00f42c0819a84ff00b40d88169031909d613a868104fd3b8e05e8164810b00a40fb8084819b033406586969dc3090c16e4edf84820a8276ec02b0d6603a276dc5390cc111ee239847b0d2d3b660b4818a9d0700fc1a983ad06ed0ffe1ff8e8306fa0dec1fb834d07a53a0e1c8839307a50ffe1ff8e829daf1c3c0e885f29dab18ec1d685f2891700f40da806281c3032407044858916121434b4ed38226056a768c03f072e018a767ce050c8637f2766c54d0e1a1b4434b4ecb83fa3b02764c0c904de0382763cec1010e3b1630e82029d8702dc0ad4ec18052021275fc82f0ed13af608981628f2f1e5c41a87609d770cb404981568e2f1c2c30986b50e2d3ae61d080629d6f031c0734eb580ae12fa759c8410f29111639c8842887f10fc02d844482c308740b04eb18e0a0cbc31781cb0e4e3a741634eaf848609f2756c54b0ad90bd6382833102360bd40e482c69d57212c1a28ea98e7a1eb2753c39b0de93a9609082ca9d47092434b4ea18d4e181c18487129d3f1c3c12482dc9d2b0b143358e949d3b210c74dc8350f2d3a6611d82c28e3b1c2c38e4e9785560d0a74ac2c70b8e1c4a749c7050c5e071c39185d510863a4641a88069d1f1a6c30287129d1b0d341c886b106c93a2e3838121058d3a2610e862f06520d043918e878f463a16420883e82c30c041a2415f82be015c0b04e8386a60dfa740c6d50e6916e602b805d046d16de2db80610b71) (q (ReplayFast.packedGroup 6 0x3bbc3cd4c39805e26344a8809b103a3424459817710ca13fc014802d0cb2081410581d11a120c6240ec02f131a2544359891711660d740bb88e910ca00bc01483dd09fe00a40168659040a082c0e8831881370e1c4468ef700a6011427f85a5000e066c4b0802f131a254400480550136372c6f0881d0cc2388c31b820d11fa0de471a83e31c652076446804f00a6086c1168d09103a1aac459481d8b1a151c015802f0d9e34244598f751a9230e46f78c5b192e095414089710f4e1a5c3618829089620727bacd090d9e1be44598547005200b40178e1704720924467870903960b9c161879510821fbc2ad860111d20f5c2f88f018632082270bc051000a011434b82a308ee03d26f0cdcb005e26344a88d0911661aac017888d131a25440bb8de110c9372e6e584fe9bc30e1c77b84ff0b1a00bc4c689510a8e00a40168659040a082c0e281d105ca233c384823b05861e5442087ef0ab618044748ddd884e357604988fc8137026c48b4d09805600b4684409b805e26344a886a91aba026a684c2411bc1026e02780450052000c01784ed11d20f5c68483ad0135372e35986ef116600ac0178d4904b637726aec387111a3bdc27f85a512c218ac2c6802f131a254432c8dcb1aba385a77bc3291aaa1b244b84e178a8e385c4328603043a071c2ad82150fde39ae420877e9c2f00ac014802d040a082c0e281d105ca233c38482c3047208ec4598de1856e09ea6aec547009e000c022802f1ab9372e27f8659111a1634017898d12a2151c02780290006011401683870cf21acc6aa88b302ee2194102820b038a074417288cf0e1208ec1618d5d8f2a21043f7855b0c0223a4213809b1a4d13fe27f802d18a213fc017898d12a2322c2aa8ca69ab7067c62b44ff9aae13fa6acc637085a196a6abc051009e056a64bc25b04ba0cfa62ac02d005e385a43fc04f00a608b227fcc9710fe258427f86b31166245c017898d12a200ac0228009005a015406d8d571ab231541ae837911d218dc213865a9aaf00ac0178d490aaa35426aac31f065225c4654c6350e61328e014802d0cba32762f38204992f21fc022800700a6066a644c02b005a036c18e8d5690ff13fc48b8679005e26344a8805100aa0e1c31985850cb621fc1fb8427085a0dd479e88e9128e249c25f897106ba13ec24f8e6a90ff13fc33c8c7d0c66196c2c28917005e26344a8804f000601140048055070e23f404d837719121104646887f12e1323679e8f6b08f20a1437e4c89911a00bc21a84b111d21bf41ae82851ed625c419480931a3d31f6319858698e3393c70985551c8d31ae016802f1b9637842aa8ddc89ff0e1c27f89710d9218d437b865d0e62086c62dc31f05520cd415b88cf111a22cc38481cb04760b9c19f82c30f9b3acc3d14511838e084a27fc4ff11fa18dc32d842d084e23a44a384df122d13fe3e684ff0a22251c493883f8d9a12c437a47cd907e251c316870518d618cc4b0888d0d860ca4394884510521f3436786f50962316c6384c6b907e251c316865b082210d447483a718d60fb43dd88290f9a31c436786f498e312742588927122e1b1477b4c6b86d631c437a8585096231aa638c6cb0d9a31ae4b08c5b86da249a41fc88d18b614a41ef8705005200b436786f705520ca4798883f10821e8c635865b0cca179c10d820905ca0d02635c04f00aa21fc2204c5b809e014c4328c5b12c218cc116865c98b7223436186cf18b61bdc17d82b71165316e38286cf0dee0aa47444c55805600b46ae8d5b0af235524c6c54b1319314e124829e90ff251c21388fd09fe1c7c43f498d8d6216b42b6487f80a2013c0b185251c050e1e1c38029005e17b41ed898d10fe308649c84d3122d21fe275887e9597205c3fa498d91d2237426a887f91b21d1626c89048d1f189c2bd468390421d1402143878cf61a0c4c683870b6a178c43f86610d1e311c2cfc7010b3e1be247bc7d30eb720b43ad48ef8976018a2cfc1130b3d1a3e2f185ed007200fc204868f0de623dc56588ee903720d440d86769597327464b83e3180d23be346803b007e1a0c24b88ef194611ac64b48f78076308243fc387131a2b2c341867b11ee1be432c85b510fe2c1615d806290ff328c631868d0d0600ec01c803d007e30846038c5b192e125c106846b10fd1d56417875496030e2425648f791ee2b2e05f8c469377133c4dd48f78de616d434788f700c529fe5a884eb15e526ee26c84d515bd1a3e01e803b0d061a3c151496392c626ec58084d316cd26ee26584cd15d1262e386870f066d258e5d58af909be2d6a497c37b081d234621e8062919300ec01e82a6918b0bf4180898a916b1aac44ac829103b207433b478d906a1e323ebc8210fad1d4e416875290cf1b0c313840b081213cc1b587290ffa15ea3e0c6c708de3c042bd474f8f8220bc3a74855866e0a7a380c1150b3f02f4031448b863e0a7a1c5c03b007a0a8a1c3c387131a1a2c34185e30cf6197432d86f70b3e06fc060870110aa018c245803f0b0e0e2c4b147018e022156016802f1952314c2aa8c8c8e03030433d86830dee06fc10d859f00c6122c2f1868b0d06161c01f86a30bfe19ec37b82a90e1a1c04387838b1192259c1768325068212f4389438b9952316c2bc8c96870f263434586830bc619ec1c3892f071616b432e865b0ada) (ReplayFast.packedGroup 6 0x22a072c02b01c93e3e01580e88adf152c2b745738a9615ca2c4c54d0b11161e2a685868b0b15342c24189805a06220c7c02d031d0636016818c86c700bc1b14361805e0d821b3c02f06cd0d96017836486d300bc1b442dd8e1e0b7216fc70f05bd0b8638782e09d431c0c75045718a9615c22bac54b0ae91c6e385871a8e2b1c2c38a4f218e063e3a4c6c60b13193a3601e8f208f7300bc74647378f721752000c73700013e6604b807300ea17ca4e0ce411c7a1b7c7144981938208841118980938328ac10e89c086ab0dec2a783550d2d075e2f581d703aa1a5c7cbc45308aa00727cac6270af90d4e1a983789f2719f434286f49f2301d404c4f8f8e0e1c245604f8d8d6216b437a4f8b8c0605dc0f14f898a06143c5d54f5f8d9a18dc2a685a51ebd3e1e01f84929f0b15442f5818d0409104e1d3841307dd38ce1158e329def0aec77b4ea7857603c4151456d8d623a9c2b64f2b81e23caa497c6cd092a19fc37c46ff802a0ed449746fd8dfa19e437f4f7991de15127bac11502c923be25c88ee9cbb397457484d715f13d7608581090df13d3625b84969e6f18dc1d6840a9e5712dc2494efb9192005c067819b054d3bde15c80629de31b3c2da82b90ded3a6667a8cab025e33aa72ec4ed09b62d6a71ac637084e1982719c637086219826d1c6a31aaf072c684c32f0c5e1e563818d088e7f1cfc3ca425f8a8e1fbc3c5855d04be163415486f69aab1a8c2ff87138e061c4a61bc54d186d325e0e88204991b1b24654477b902e1dea463ce151ae6096c72143f3805200bc21a83dc841b21ec26a88808137026c6ab8c448137026c017898d070e231c10683f30a22340438188a710da224c2ff86a30c5e0bb46aa4785805600b43598eae87e70834381802f131a013c014802d00a61b3c28888a710da17fc35183290c5e323445585a50c66161c6f085850cb6064410d822d03a23b5c10483f305ca22643898839102e1e140498216991b0834288886d065200bc4c688a70d4617fc18284fe8eff0cfc7a6877e9067368c6a1812f19810836017898d0d9e144445388b70bfe1a8c6548c97063e20cc6ab820c906718d43678f3d008a002402a85a50b0e161432d8c8d07ee0dda106c89305da000c0278045012e21b4381800700a6066c3898d0d106620d43d28dcf041a0d12711ce870685385e0e58e989bdf354c0978cc8986f16943658c7c918f355c367809b0d4e1c0c017898d009e014c1c388c7110a0bfc61b89570652385c4618def045a21746f0860709fe252270bc62f005e26340e5823b05861e6c3cf88170f5e1e144258f291292169463e8de10322086c1094def805200b40e882091bea00ac01482d11b97354c664812f1b5d30de17f8703005600b46548c97063e230c0e5823b05861e5442087a31aa60d0c12d8dcc918f1b3c04d8253009e014c1c385ff118e08b46f08dcb062e30dc2ff8547005a37bc18481771c2937be003800303b21c0c4348853109e217c31a82ed039608ec190862b0be60b0c1d28efa9b9717fc64b8dcb186f37bc0bb8c369be718dc21686609bdf1a9c427885f05fe0ca427f4de18b4a3776319865c9b97013c029822d005a223c434821d02ee384264bc3351951231e4638c37805a3732463c09b070e231c64b8c369aab072c684c7131de23d7261bc6cf195230dc2d28965110e0ca46fa4c37805e30dc1958e630aaa397261bcca9186d1ef640b87bc992f0bfc3678ca90d4e325a680c329064a21ba64bc5ff18aa137449f4c55865613fa61cc5070e4130de4478327186e15546f94c37805e37ba463c09b0bfe1a9c381831f186e169461c888705fe325c62a88c6992f0bfc18f86a70e0600a401681d1040a086c3898833106a1e941a24c39863e026c2ff86a704a60bfc27f8c3906320bfc0158d47000a000c09182ff0052316e662812f1b4d30e6014802d03a20cd410482d1187200ac69d811d127d30e606d891c986f026c61c85551946086c18f85ff00560bfc3538703186e360a62ac1cb04760b0c79b87949873328c10d831f0bfe00ac01782ff0d4e1c0c6bc8c378e26096c5f7c83d10133aa41a044ff8e063cac38943bb88ea1a5a04dc09b0d0a13fc2d289610b1a00bc4c68951070e22346aa851111660eec432877982ee1de21ddc88d0c5617a42f5858d0a8e00a4016802f040a082432c82e507ae23a41dd88cf1aae30e461b43bb8c021aac2a38709039608ec16187950f36210440b87ef1012156c2ea83bf07762fba61cc88d0bc217a40278003008a0cd44b880970e0a219c47e809317f11fd611d825e8137355c04d479184be1fd440b879097f70c6c13e47798d56151c301821d038e0bec2ae81e30ab31fcc41487788137026c5fd855918a92fee0278003008a00b404b8d00903b22cc288c6b31a11095610e8510813709542ac809a8f5b179c3304559911a00bc4c689510052245c1ae88e90ab237741eb4559875a357212ac09b103a00bc4c68951005200b468488b302ee219461c8255193a198212ac02f131a254404d881d1a1222cc2ac8387111a3bdc27f85a512c218ac0298045000e066c2a3821b1b9637846fa86cf111a18ac68488b31b961a5c225804f0056000c0228c5b012e25c46758bfb0d86325c12a87ad0cee1ebc40f4de18d9e385c37c4dcb84720924467870903960b9c16182151a93))) (q (q (ReplayFast.packedGroup 6 0x262c744508f9f2e1252347c6c31e521ff4347508d8d2a1252845c1cb04293b1e1c88ec6a1131f6c422508782ce05e2842c1f30315302e605825d189d420e059822ca1030c0c17682ff130541fe017802907ad41f619681cb1d761e5c163507b85fa0d0a83bc1d120ee414283cc1111f1d41de34082e0a0eb0cac798425184a20b82839c33d1bc541c605b808aa0df02c404e506d8c7606642c5506b8c7617ca834c06b0249419e0388124a0cb050c68350638d6e0c3c121871d0bbe0b82830c7770f49417e06d8260a0bb0924150503f84920cd481f9042a0b7092419a82dea0b308ec17382c491ef015c11a44ab91ee12aa82bc6bd0e49415606b8457002a0492829c6af0de9414630d83110e39409636790248e9f02ac211874f00fd413e06780f4919323240cd80130249413619381c720153eb615b8faca0970484191903ca093072c7ab504782be049c6d750458c7a410e36a9041866a1cc281fc5e705c540f6176882ea077186c38e50258d66409274ac62f1d2940e60b9855ca06f18ec36b83750b0940d61d185c0a06705dc355855ca0630ccc392502d866640b2817c2f3101940b631787269f5b09047d6502b8d6e1c72814c6af0df1409e125819a903f0cb40e5881ea04b0adc37c502388220f5a810c18704f9407e1d5863107e1407616a86968e7b3cb42f945d58e7a17527d7c6b91f5d406e0eb82e0a03310941d68fe18c763f8280bc0931a623ec46e250158d921cca809c6cb0b1540460c3856ea01f16342c3500d87560ea456c500b812618c410a50098be2081a803c6150315401602c900380ba0572800c115098e016c0b14fff8ba613227fec05708913fee12182789ff337a46f88dad1fef0b440934ff5830e3fce30b85749fe318541b24fef85d207241634fed83a20b727f5c2430d2d3fa61918fca9fcf01cc04f4fe583a23b827f1c06d1d813f861ba84049fbf0d441b04fdd8da218e43974fdb8c0e0c0c3894fd982be37d27ebc58d06d61612724ce4908d636527eac49d0dc13f4e3c487129fa305b40c44fcf84760bcc7e54fcd869a0dda7e5c7131eb60b127e4c2ab1f8f024c68d4fc58c721b447e1c58b0b0a06dc2e045ab897216ac37a4fc188be36023d0c35f0f42010a7dfc6130d6a1c523e2c8290dc216be3e288228adb16bc2b64fa98c263ea27dec071012d3eee39c88249f73200437a4fb7822e131a400c1c30b751fee34e85910dc51f461d584510ff6200478f87bf0fa213241f8814308e13ed63a4877303293ece08780e48f3f0cc43cf87de9f6301c404f4f3f8c023cfa7d7c18704ed3b267648e7e9f5b1acc13c4fab81da1d6c3a04fa98d6a3ab27a6c6cd00ba12dc37e8f4d0df13e9e1d383f09f4b186438a4fa380e202627d0c6c90e5d3e7e11d82ca9f3b02d404e4f9b8f7a1f8a7ccc6190e393e5631e8f3a9f0b128c73e4f73817e05727b8c63d0a3a1cba0c7c1b9031d3db635786f69ea707042dd4f4d8d6216ea79fc35d0ab53bf60e582ca9df71b24776c63d0e5d3bae059809c880f17942034ec99c9a1b7c73e4ec7869a0dea753c4a10dc1097e355825e90cf1c144334c8984a63222752c7091ed93a563828eea9d1300e47cc4e178a963e1237fc00b0dfd23261268efa8f8315243e0484191923dc241ac0291d8d20be3818e94905b1c14744456d8a9615b2414c6c71ea5209e3178efc904318bc77643ff807e0ffa40fc7091d49205e2a48f94902b1b34753480d8e12385a347c5490d1d202e3668f4c839b00940e647f98e123dca0d3c025034d03a601480e88fe3043c76442c78e120b1a2adc5470ab515ee2a4857a82f700940bd417d804a05f20bcc02502f10d7e013835e80ff008403f40ed806603b206ec02301b902560188094832f00d40cb4195806a06521b7c03706dd1c9638287248afb15242be4777906a1dda3f6c8350fe11f1642087f88f6b20343e2477190421dc23d7c8210f691df63d7877c8ecb1ebc3b247d18fda1f423b1c7ed0ec51fce40b8f3e8fd3205c40a47db9052209a3c7c8290f1d1f2e41487ca8f6720a43f947a18f421eca3e3c7a10fb51ec63d087c68ee71fa43b9476d8fd21db23b7c82f0f61000641680008e9720b43b74677903e19da2eac80b0ba9010e3a580428e931d2402147438e86010a3a0c74100851e7e3cf87af10961ca23efc50f0662048416286750e0a0b1c2e986710b9a1ca442188350fbe1322798c7051e610b0e38482c285971c2416542c58e120b12164c70905913a3e3818e8e8e531c1439444c98e0e13222aec5470ab9157e2a3855e8ac3151c2b04353807e0d4a7c8c0391f2138ce3088e32991b1c346464ca98e1a32a263ec54d18f93cde2138f369c6b183c71a43f38c1e0fca1c3c70b070d3cf63868f3c9e771c3479d4ee583663b92042c0b901093c8e2a58f229dcf00fc7734f1983a23c62789c70b1e253b863878ee09db306c476c40e1805603820cdc03d03350dee01f837a86ff00fc1bf4379807e0de21bbc03f06ed0df601f837c8e671c3439947318e1a1cc2397c70d0e5d1cd638687349d031c34740418b805a062a171c70f05c51c663858718811300a404440878052021a0b8c55102e10d662a7835881cf00ac07340e38056038a04fc039013d162e2a6858a9d6f00ac75b40f5807603d204ec0390139025e01c8096813300e404c408b8052) (ReplayFast.packedGroup 6 0xa4c01b8d290aca117c69383910911159601a8d13113e096c688827f0ace1ac469986df1225122675b8ced052600dc69487b9069a123c2b284891a6522c60db8f4491531b7c2aa894e891f0d341b24489852600d4689828b1a361b7c48988b108be096c6938d110ad60d9214dcd1104b6155445442939a1a041c01a8d13006e34a46038c05052a0a6c149828b1dd203d4244848f0d2d44de0b48188a26b02e4760513384921b6415051318c3a0822869c69d21a544be05c80c107ad44b60588fbca257195c32885f2a25302f47ba50758a2e41d2893c3ad084e3f82892c6af0e2943f661b8de1224606cc87e50518d5e4142891c6330b4a196a890c32b20ad447e306911d861e40aa88dc6cf054119967e987208cc719942eb8662a233183c21a865a9053152441451178a42411429151158c6a410a889c10701e944463f48f169f2b147c7ca510f8e724342886cfdb1e223c5a885c6d30e651f1631185490b2a1f12884c63d1d01441e1ba86d7092130e63628c38a20b1b3c75151038c2e081a7e0c59b0dc13b562a68ed49cdf39bc7e08e7c9d471c3c75151019ec6212c78350ff83360a7a86bc603055605dc86b45af837208b22bdc6e10b5e15ea87ec0c104591b9678385cd058511663c787db112a098422c86e4a1f7088c0f147f585561fd287cc31f1d3d3c5e2fe8f16a1ef183438a50f58b4218cc32d50f38daa3cf2878c6351e750f061e081e4a1df14747ee50ed8a3a3bea875c621064a42ba874c7cd0681439e38686d5218143960e482c29e9b188435e859b1e9a3c1a7a3c4251e8d400e8018846a1c70cac7558f06a1c313bc86fc4dd13e543761218eaf04ee043c07147ed8fda204284fd09f1089436e2cd90d78aba41ac37150d38b36156a835c7ed104940e65659038a02704547b950119d0a3c1a801c7e90c8d3ed635382f30e253dbe30b90109e9b3c3c3224b9b9736042c07a8477052227b275fc5b50136018a6e7c43f089202d42074b9b81a2034c4f6415d817e14ec0ae49ed8dda1b9c34b40ef802e0044077908e93d30dec1bb8e8320d5277606980d10d2d23de03480af012d21e6058815a90ef031406e48738bae17941eb47af8b76404c2e043dd87ba17741ea4771849e0754170476b821a038a3a9c5df0be20f623a6c3a10892194c32685f28833182c2de440d8d7215d21afc45f06960d7a203c407081901fe31c87348043065c701802100fe088436a8eed0a021d3203fc1970c8201fc1dc84190ed637f429487531bb11dae02d8061046a37623a9c0c108911d0602b84c480ff065c010864100fe14a46ec80b90e8237f42978e01046a1d46030805d097d1d0662280b90e1a08bc11a90d303d6018431e841f87a2112203fc19700423f74320852900fe028420f8dd9199237f40518d0d046a434c030805d038206cc0df8efb07f213147028dcf1bc637dc3a08e0080ff065c010864121ae01fc686814b02a236bc6c880cf01ea05ee02e88f680ff065c66480b30c8208d40d981b90382067411781db032e38146e68dcf02f61d4403f8065012d05ee3b5877102ce05ea3a6c4fd13d11d0e11a81bf03821bf23a0c4670dbe15e45cd46838bae17941ec441d8daa3bb2010c021032f14a40af40959d66019e3d18342804300847ca8067032e02521b7c6431cfd065e02e8227044a08846fe8ecf082e10740e181b7037a21cc43b8de31b9e37340b390db1f690256033802104423e547ee8641012a37f47018ecf082e14bc43a88791c020e8c0cb80631e9a16fa04ac0670042088c1108f3b0bca179c2eb8f951fba016c10d86411bfa3b3c20b84190b7625e44ee808307ae15a410240678042088c11382210da61ccc7ca86410a5210fc1dc8e0306de111c05a80bb1a1a3324033807f0e9a1d4c280809486df380c1d08393073e38142488e01092619fc37a82871bc61b7c50984f513d9065e37985be80433e5432085290042434c7b740218c8214a486b8021083e065a010d0d706de190429480210832065a1b7c6410a52105c0cbd0031bf9008686b86d30e66190429490031c0637f42948641200608bc0ed8465083a14bc7008197046a015c05c80b319923434010803100ce01fc3a8874d0f5e1d4c04a81511b2212046fb8287052a0dbc6f18dcf0326436c341419780ba06740df81c1037206cc6f18e051b9a373c0128167006a436c3a187411d7e1d2c0bdc17b0b1e065a86dc0ff01f6354c6c890d9818e038a801c0bd200608d286bc52921ab057c6ec4f6f8a523dbc6ec50d38182111c0308234a1a317e435382ff0e25433e12090a2a19b1b5439950cb8fd21ea2864c61b20550f461e583d10be50a960d48025006603ec403429d854a1a2414e50c783860e8c37985c0a18b035403582d50255430e06a8696a183090434b50bf8ace0632146c0c901c50a0e14682830d2d42f62b48364a17701ac04350b980ee049285bc24d003902560338094a16b01a405780988e473a147598722a1671e943d18e9b1d0a1c8a858c6930d0a0a8a857c7090cda1fcc3cd88470e4519b63368673215b3c1c855ce9d058542a60dc818ca14f3cb483550a58376062a851c6cf053d42860b3817d032e154c2bb85bca13f1f6c371509d8b863c1a830d0610681426e33882c2a1330a241428c7ca12f043c13682bea12b1b642c550938c5e072c3ca50918166)) (q (ReplayFast.packedGroup 6 0x88487451f785fe08845f790d0a1f30cd474f4247848e47da3fac6a10fe936ae6d58b630bf22d9c2fb8fbf16bd43a619090e9230540ae3648f3c9b5748849138aa91b56047c5a84daba45a1ad45af902b14b21a649138aa90d5e2d9490f90f916d248942e3823b0c6a19e4398831f05861e643c787f50aae0aac1308eb30f46180456f85f5027a0cfc10d815f024e19846d583cf197148b62fa8714a057487c2fa922b16ce0c4c815522b8e224882914c3351919489e87c911516d143e690f90f9244b0c1417e8b6714fe296287cc5c30b8e43e455492250ce244045a85225864a170c2fa85c70586486c3cd86bd0d863bbc5b28b61186e06444fa821304363782911d1b70b0943e687c9221a39e2d4287cd21f03a2170c188905116ca43e435e8f0710963aa453f8e9714b14406192811f22020b1a90fc99d0c062d7c3038fbf16cd487636a8730a437170c2e390ac87e3024c31883330a2e1ca44238eef0f7a08642e983f0a4330e8c2634f7b837e3dea90bc3a10cb207042e04271821e09c28e6c361239a0d9290ac0bb0115484e1cf84c2a3e70b9c8f9521187260fdc1be51c5873a4712138c271233d483e030805b04694836030805b0459482e358856ea413018402d86370469481e05a83fd1f4548162ee840aa40715a40c65201817247628ffc0b31f7947f60078364a3f7175c2f38202a3f300bc05d83cf00c6003c1b14eb983823ae203bc07900ee17ca8e4c0bb239147de122801ca3eb18dc1d6860f0be547ce11d9183229a098251bc107146d3fae3878feaa3e30bfc1558d551f761fea8f7c0b31d1147b61118fdb1e2219228f5c2210c8d47a63578fa4a3cf19fc34386f8964b479c592850d1729479e289850916654796086815a8e83016c3a042158c4a08528f1ce59027e36028f0c84b0e4d3fc67f883d887ab0f541ec8615091d158641c8acb0ac147768ee8156a3bf02c47d151dd8ec621228edc0b723b301ac76051cf89a2473a8ebcb5109de2eaa3e2c6c709421f128eac5f91f69474e27884ef15bd1f061b6858f0f8147460bb8e0aa39f137426b8b669d07123407a424d880e3b1c8db8e830c76102a06cc24d01b146461bb919106f5430e06b90c2a39b18542b751cb873e018a201c403216947261e780868417194c2e042018402177c10551c7803242f28e2c5690b79470e0088ec0a34f045c8d351c1873a0d928dfc39706f546f608b86f30746130a8ddc0b7010d46e605b8ec0a36f0d341c88360a36b0e6c25f451f8da6147c39a51b38386018a8d8c1150162058a8d7c5ad0c1619728d6c9dd01e902be03480af010d46ae06380f4a3530a241408696a34f070c15f51a580d620d28bac0c922e9468e002800d00c54686001800b00c53b7676e80e2a33f0334071519d80ae016c263519b93ba45e28ccc34f06c5465e0728edd9dba0332133c267031946560e185bca32710bc47751918c76161a8c7c42504653ece1368fb280db01b403785f2a31b11f48c4518b8ad20d8a85ec39d217944de0d89136a28318448a051898216413a8c3c0af1d81461601480b700c51cd631e8734a3070b9c190880ca3031a6c38950c9864a07243914a7f862643224ddc9bb14fd45fe3058d5894ff258c53f84e109ca2b724ddc9bb12c5397672e917d89de13742788adca2f7017402f85830b7d45e6085847d01e945de24380d301e945d608880e29d6b016c75a51738336004c04b417d833e059c0be517188063e8a220c4470882183c1ed4eb981823ae2138c2711dd145be35b86b5031945b610182090172021a8b5c2b71dd1356e15b894e96d716545b541a5834a356c6275169805a00a410451678a96154485450d98222131a626c0e304f1312608290d883570b8419b41a5835606946244025804e00946265165821e0a328b1c01101c545860598234a2bf30fc620852f18790b263f9879b0591457602c8057057d456e02f8061057d3d362fb8f4ca2b3041c0ad4565809e15928abc10d1f1d2dbe5b7858f16ed455633e8714950729f42c88a82a2a703240735151873244fa8a7c54b0a9a070c2de805f057d253e2a58551129d4536759878aa2970aac84f8f28a293042434286910a9a153c24b849507ee0de28a3cca10dbe31a28a2c3a30b79450e645845f194145061158660a27f152c2a78364a27b02ec330513b8b1e329a89cc67d1eeb186c38a4f6f82362afa1c5c6850d260e2a3a3c02b0e8d3d16027805102c93ba60878f8e9c2f152c2a68b731702163c5bd4d2990863a6c1624d278a96153c689c39b06c934467ba86f8993f0a1437b4c318176110260dc19b0545301e2d9865a92a71a1433e83a112a5253e0dd818c92273e3c60648b1986230b412d8c089153324c64f846b18351ee608e8ab88e8f03240358f148acf152c2a6805f00ba16ea2b2c059017a02dc70b44ab82364162244c6210d7a3c1a14dc6b91edd0a4e1cb88b085170afc36e84ab01d900d6019803519e509ce3a384a8806b00d468980371a520a4c1458d1b05361acc35c84891a5e15941cb83911a6609cc69345658d721acc01a8d13006e34a42478d27116234cc139c6df1152244c688845f04e633b2244c10b09020e54261429b806a344c1458d1b052600dc6948eb719da1224697810b09020e5426187b90d621bb4693827f053634ca244ceb719da00d4689828b1a36) (ReplayFast.packedGroup 6 0x48ea97cc21d25314bde13b827104f94bd603b928ea5e704ec65c46ad94da0aac11d83230d593fb6124833506223fb292ac4d709da2bca90cc30f0e2e29fc35b830f04861c742ef92548f230aac3c847b3a4320e8c3d952f18c721612937c22124dd4bbe1cd8368a5db0c8417382ab012a460a975c32110323aa44e752e784424b9a974c2ab243d4b9e3128648a4db00bc01685748f230bec3c8456fa4da15ba7dbd15b1f6d4b9608d92ae9d33024c74c41e58c0e3f6c10e81c703ca20e22adc6e108b6156a971c5a105354b8636d81d68c13071c10e8608a5bf074418e52dd8b4640da96dc5d10ce60b0a96cc6cf0d660adc37d52d781b622da96ac9bd0b1e26fa969c41123d54b4631887f2a59f088c1a252cd807a00fc2c552bfa57e22124e7c221068926264e7821d131126ce4d9821d14214b2e35c8feaa5930c9c80552c7864e0d02962c16903354b0e1109286a5830cd47f252bf8c2e15c295ec30506854aee30a8570a5730c9c8fb527b849249ea740c3351d014ade0e890f8a567046c95952b5824249f2959c32320b14ac606680e6a55f0c840e582c690531ffc41452ad8c06156a955c5490c521fca94cc1cb06424a62753c69f1d4d4aa619183408b131b642c452a786ba434a952c6c10dc54a8e035812aa1b70d941ee477d8b361df2753c6c11d4d1fde02f87b380ba17023bec5fd0aba1fdc3d9877d1026078c2e6864683cb1dec0f247918bfa05dc2cd90db0aba19c43c8500f851209c22e7c5cf1129084e77787e90426191c0c8900ea5430644122c2a9053d073e12281cea53f18e43688586a50318f41ea42cb8e121f843f388951ec6174416544598d3e1162924c39b06c11f461b687d110511e363c692808e6b147439a41cf839e4922852c5dd0be208221eac3ad21490e461ee839107a94a7692b812ca53700b40148200a533046c94c5297877a19222b7c40d252e15ba948c01525214a661638eb30f464a1a94bc39d06c14a562129293875a0f62948c01902594a3e861812ca0431ae4810528da36e15c2945c6d718f94a268ae8ed2a50f0c9c1a2460980fa18240f2528580ba015c1165283812614340ab4e45837e08b21dbcd051b1605446f4434f869e0eda3c6c45d08c23912356c6ad01b60bf43c652819ada116c6b74d359a6a353c0a88cea996f331c6558151196d49fe0e88243061a0b827f2c30d1fc949f6227850d07561322852c42508152f961d590a497a32f945e8859117b52f7e2cd8bdea14b071c2fe8625214949ee19a82e30bce126293cc17b24c5436e2fb90daa4ef01b4043527583a248d28b6d16d00d608223f6c5f70b36434c3f68646a4e702e404552718bae17941e95255a4aa0b82937c6250c8d49b60c0801c9e37005478d47b1874a17ca021c0430f621082935c05b1c5b017c0ad4d639ac61174716478d84c20d0c3c687a4a3a30bec8e841b5836a066a852c595214949a605d91d8a4cf312413d5265821603d2931c0bd02b549862ca8bcea4bf093c91982e2a4bb130c085811705393c8e791819a9d033a7c2f38e80a4b717f40f2525987ba0f640178f1c8aff18a41b687d10afd495e00a84568f8b1a7c3e24b4b8d7a1b145a54f398656145479c448f8c1e18dc1d68f37080a01a424783d6a4ab48cc626525380d60222852cf17100a203a325c59b0bee2b2c3bd87e921a607941e2864aa073166c34e85f72006122410d88472072080a626c243189a032475790a504f1313612190dd031601740dd8c4ca4a31844330524f8b1a191a926c22120051756318821d038e1752925c59b2191427635e869b0f4a1e8c39c8e85213a1c4a864c625219149260bf8170a48f17dc2cd8acb0fd2434c1e18644a48b400c35e833d213d17561d585d52015490e0e88202a29b48cc3b8509f8b36427c24442c9839618ac38482c8a00718842fb84890b36400a3fac2e702ee42848a687f4a1f70b9c2fb90fb0e7e4282920c2fb043a071c7c5523fa086179c87c523d8d921cc287dc177039243ea91dc1d11d3d3a9628781210e4e1c942e685cb0cde3a9291cc39706ed3d461108f50a46f18ac2c790c8a3bb18bc28b809323ba1ca291ac24905c142a630e91312152081a919c013002e0492918c62f04423aac393522f8bae19e43984ccb80fa0c1c665522da1121222913c309038e087c7508f8b0efa20f28f6c6fd0a76198a7e9cfd31e0d234621d88d0a1cb143c5ab502f9f6a3d6c81750a184760bbc8724b6b8b362daa0cfc19f214144061759100883f02ec20f4ebf8b663afa853c54d214d406e387901a90cf152443350d78d56435a3e8c50d0fa1075e38781d686ab00fc1aa50e985ce43a28f5c5f923d943262fc91ea8cdb0ba486440ef80a203ba2e4c5c90cd91e7e287879ea3f30e648fc4a37807628da0aec10d02b90d7e1c2835e8b571b2c2d547fb8d7e1fea912c39b098547160de91c487fb0ff47ce5203837a480a85fc1bd217d099e0dd8266a35704148d5518b873a462a843c19f210d15962ec8564a1a717dc86950cf856e433a414c629105143d630590f4a0ef0c4483b506d8db241b2842c1b92109205e3618816a30f06cc0cd40e9821a03a23f8c02b0fe101a60349186806b04341464031806200d2247c391091d01fe368807e9feb1ae47fa4fcd87223f321c3c5db070d3b9e1c88ee69db300b476c521f85ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1f6c41c87ff0d7e1a6434086790afa4a84371539b85da1f7a9ccc397037a17029cbc6550be54e560af8e00a72712f495e528389de2dc25bad2551d3a4aba5b8c6b70d722dc426b8bb0939b0c9c9414813908e211456587db13991fb62fb859b0c8e1fb4409845b0fb63f025b7cb6d16fa16445ba4b6b96d62dba9c8cb7f1706166c5b8538f90721fa4864538d8d721acc34c84dd16ae2d645a985f9060a166c38988390fd243244f94bd58b2a163c5ea538b80be01742dd86fc8adb1ac42b64abb8b5a198a2b6c6350d9215b24e6c6bd13992aae55d84d7155546be31e84049ecf0aac9c5456d8c1616b48d78f8d0ada196c7b386f6a7170cac7119056a7131884111830121c54e1e1558340a70b145c7985383812608846988eeb1c7d46ce1d091b2a703143c08e8dc4a6ff0aac35086e2a4630ca4918537d8d9e1bea9bdc6c524a94de67429254a6ef07dc90040e1821a03829bac75701b94dce23f8406a0bf0bf482f53718022015c0725365884e18dc7a153318fd21e6a989c60f26c91f7e19887dea597152c998527d8e164c4a304c3010c11497e0ea925ea49b0ca492640ef809203ba220c3f308813cfe2a592ca8d53183c93e42678d523cfa0b6c16d04cd0a2e07e828aa6df01642e0506b8c1e1972819c6030b2240cc83587faa6db281c514836d13dd331e6a7813d198d3cee2eb8f3aa6d7146c79d536981b647ca978c6d125e14d9e21a83d907ba1a0c1d791c122314d9621a8660a6c7109c202536189da135c520535f89ae2e4a9aec4d7178529f62ca859114f94d6e309926ca6b316842b847bf88b635e239bc3a70e6d1e1e3df87868fd739ac3f550f18a3643c29abc1cb05854d1e36b9346a6ab183438d535396a2128c5a24649882e19229a8c6210c891fce3f98ae88e7b18dc39e47f38a8e18043f9534f8bca0f6a3f9c7090c5e072c3f94fc18d3a3f02752c5190a791f7e3ef8e9d1d494d3628a8b92a6973d8c425879d0e76114428387290b97172c26453498c1a37ca9a3c37509354d1629f92130a8107d60f481f50be54d0e21a8662a68310d42a050198a324062881c1d122054cfe049901ea67b0744116456f8c161ae42b7521ba4363f4a130c0db05e209824e6c69f13994cee308865ca65718cc99544418c1e110286ec63308dd1106017802924fa11021b9c24304fa032486e435986e60d6299cc02f00520f6a99bc67919514cd630686b502f14cce1848fd2a657182c995532983964ca27a0c6bd1e81123e213848ea66315342db8ca6a65f3b6415145598bee087c81985591f1546ee03591ba9e473c8c15150ad865e18bc0e590aca65b01dc09145cf82360cc46948f0685970484384881f05961e642e784c8a657168432e53298c620e9c40252d187564b42993c7310e6618f429053258daa32a2991c5e7040d4c8611d85c8a63f184410246e59d0a3acc3724fd78b22205a7b4c611040d342617b81c90c0e3422237c6c1094211347b487db08de3f5c75350b781620262125c24b216d4c7672b8e5b0dbe390a7dec0b51f794c6e90a92730cc14c663368774a0c30aac35e90608adf49b42b7426984d21a5a98bc6bd24a94c56016802b04f94c4e35b90c0a4ab0ca4501504d843a41320bcc63302f1488e35b8718847f168481b41798b42488c7564001847e08f4000876702f12e2628a8b888ba3174492a53098732196a564c0b71d79172638285c8940718bc78345d18ba22b249848a030942057c533c6dd04663802501c6bd14ce0aac17e832b06861e8c7428f070c5e280a980c2ab05fe434e84e92bca0f7152c35a8ea2974b18842fc8fd2939b166c869845b0dc11e9e155907a8d5b036c6a945d18d5a273430c85d1174a447498087a726230aac17e832b1c4612225d2d30925f20cac56486ad09ae29b415582fd06861e8c7428ba4a0c30bec4164ac98ba24c444e6489585f6490410e90608ba327342e8931308b219dc3d3c4d714d919de30c930e8ba31ab45644459864a1af438284588b93172433b88951ec621143724459855608ec17387a708b217262e885c88f4f0b9c15583250f4e0d0a989c4d715712e9682b8f2909e62ce48938ba49593049c0af930b15914c26356930189ae2eb259ccb390a2e143c5934b39975a143459c4bc9974e13545e44be59cae394422f8d7294f30e5c2494a4f892a124c229837893b306cc11649cd89de4c024c3c4a11add1ab698484ef13b21ab497c9317239e1c1c9898fed208608bc4bf86390c7a317c98a80db139a261c53c8be5149d4c5e97c8bab14da2ae406d8fed135e088c98ad03f045e454c6b546ad93b2135c35652f989ae2e9a4ecc4ef26124be44ec531382be4356093811d1b5d276698a9313239e186488e86b713b21c741108313045e435298acbab26222ae2989cbc9158a4c4630c911ca5f3135c2778bab14fe0bac97c530f8d6e1c52984d30909ae445455c530d823641f2985c11b1b5d4c260af82c1024e4c2c98486aca617057c160812709de183c98086b70e3a0b9418992f9261304846d752f994164be44d75307855647ca982ce591a3a05446cb530381263472980d1cf17554b7e96f82e2a0ff0b5c2f9444180aa00bc014804f088241fa97fc60f084e4a4a93ec427075a0f5a3b2c12124fa14343f387651d754bf61cc8368a5330bac94c497f844608844bf52fb8622) (ReplayFast.packedGroup 6 0x18d47a141598b4e05640e7c4e9245505660ac87ab154e1eac5c185a70cf62dc42ff808f0a8e0bb48c0883910623bbc3f189f316ae072c30f863515ba073c96447e390721fa43d58b830b4e2dc492589f28f5713742d3479f88a20484264467b8cf6023c33c8f71162519ee3d5879f024219ec4f3479f8f5605644ea467b96e2169c2ff808f170619f433d86790c7a1cd418f879f05da46044188eb31eae071426c89df075a17cc30e897a8f57056404786790f563dc454e47ab96e2169c2ff8b8302424a0a3cfc2f70ff23d6c6aa47619fba39fa39ec50d0e6f04841d592d10f361f8c392881e8b4f1adc4fe815915620cb42d3808f0cf21cdc79e8b5b1ee213cc3908b1a8e6f1adc4fe815915622dc435c86b316fe4e442fb926f05d64baa300c32d0a021c82209c5470c021cdc20947258cea1322390c12107563aec3b08f1f1d36132433a8efc8b4f1adc9d543398d820db43148338897b3f6c25e8f4a82b3169c0ac872109ba2d5a390d115011d1a3e3b187aa8b4f023c35b8159222a2dfa0acc08f17062dc435b85f70b36169c347926f0442206475492c102b22692347c6412719169e86f86b713f9023e04785a716ba023c2d386b70ccb13745c3461f8e124ca22d4c2a92579169e35b808f09de4d722bece370aaa38422bdc5011665157e7dd91808ab74674800809d1a15123e6ff906f1a590fc631c9042855b146c39742458d7a0fc2047c08f0a1e023c2798b830d7a2dc435b86990cfe19e41228f89127224f428a851706562e4c598848f055a2eda122c4ef0489123e33f8fc3085a4e821f8d22d1f810ce62c8857a85eb0c7c2be42c78bfe1af4310859b058e35543f6833924890b1e31086bd107220dc41887e90fb63a1432386e306761222122c6b7048a3972156c5910d1e3ca41b5884509221f6c7ea42938a1e14545a24245811e1adc122850f16b509d631b8404848b023c5c186bd16e21a642ff8245011e13cc35c867d04ea0cac14942758c5a18bc13a89e685272dc42ff8b830d7a1a641828fd284eb187c31793b1091e2752122c4f305da0c946ab8fd309fe27cc31693b113ee141c4f3912713e1073625285d082b30c04943408fa75e2e0c0ac8b710d6e091404782931775023e9d78b8302b21af4047872109ae1adc3178a14811f21143ed88470ffe2b2c0e693af1706056435e8b710d6e1a6434086790526023c2c887fb1fae1b842ad82a90322116c30182a30abe31240b98275061a26da047c15909da0a4c0e688450fb6211c7778acb275e2e0c9d685d10d7a1adc33c8af9127624dc5db832b21ba28545c9808f203226dc598927f02324772149c4d702b107369d781cd02b21adc26b8ac0848b204c7a0423d8c664a2c2c2819107e107365c186bd16e20bac0e6823d17061adc35e82eb0f3e046c7588a14847b2e0c17583250b9a415c0d3c8431d36046c163419f83964b220accb830d7a2dc40cf8159039a067c1768159833e056418281a6839b35544188e852751069e5c18b710bfe1af434c86650c5e27520cfc1590d6e2ac40cf86b717060cc44d286bd0e4a210c74d82f4833f1adc0ac8ab106622e0c48a89190d7a2dc435c86b304a61a640ed819f16fe4e447a085f72112400c84f8f4d108e210c081838d035a02b45658e9b0e9215743b681cd067a069c11e82c2833f1adc5c1815915624eb45b386bd16e21ae4359861113fa40c442287db033e0a4c5bc859117061af438f86990d0219e412242938d6e1acc35c8b7117064eb45b38159156218444fe819f0d7a40c442287db0cf231f42c686bd0e3e1a643408245866e0914371419f8d7a40c442387ff03960cc40c88fd710423a545bc808d0126086c3198b1b085a197c1498409074a0eb43f941598d6e4ebc5b88b8302b207441868fe5063e067c5bf82ad17061af47f2831f24fe04640e886b70cfa19ec8fa8b1b23ba27f2156c6b71cb9067e7a086212072211c30e924715d105669d78b830d721acc35b89a502b22dfc9c88f410c42444442341598d6e4ebc9d68b6702b2067c5bc4159a24221243b188450fb6211c3ff8eef02b1067e35b93af134a448442287db108e3bbc5658915123227f4047c32b17062dc430186bd0d66094c34c86790c5e071c4138f610322023c63e858d0b52169c37186e1255a15740cf8103055a0e243a441cf84364c4a0acc6b717062dc44fe924d16fe0cac48d89170d7a1a0433e867b0cf216447eb87fb03220aa415180eb10ce269493f81d10c22073c08c80cf0e7a05640498b1a90cf18bc19585470c063a4c0e3821d074a3d84805808d163618dc2168866a763188431789f8a75f2dc489088430e720c146aa53ad89d2138c35b85292757473c5ad50898d7a3d048448fc087e30dac1f85121a2422e0a9d4c3250e494e9e281909b864a426a9d2c50320591e263c48726a747049c85d81d1040d4e861ba93471fc241b40798f2c891f3c94247509b8e4e1c942e6909aa5a3072c968477389f236b20cfc7730eda067a9cfc50b1e612e0e5c186b3273e2d627e5c2f902363f4c3388fcaa73f13bc5c186b30d6e2efa73fc5b71cfd3f0e31d86b90d6619fc33c8519220e0dd42578fc297071acc35b84d709ba2e0a9cec6210e4d1f4636387d09ccf163c73352afa41e4a860608442a5070bb49578f5b23012dc635c928316e213745a9457d906e)) (q (ReplayFast.packedGroup 6 0x2714458c22b1d6e45644584b058aca1a4c33e926696031a1434982291d1a21524b2c35512a615944b28107188925967718c4492a7254c012495b92ca16444b749538b1a0e4e2ec85e10cb90d562c680250bc2176432e856706aa00942c685d90bc2196c1c9868b860a31fa1c9ca8718a215548a88c8a86ab00942c685d90bc2196c0df854b0a9a15445e78355192a15e40cd8c5886ab152c4ad8957018206fc34286930d16153433e83931f023dec8a483549227086c41e8ea9060a0d1a3d7c54b043600941158a23137a3f6c181883d1d524b1a3b7cbef1aa9159e2c680250d0a17842a585d90a9a19f45ec897312e22f8c2c88be90cb6197477886f712a6030458245658a9a15448c390b0883717ac2ec820504523a321afcbd902ee271a0bac3a30f5d00962b2854b0a9a32945e28529178e16dc2b388010de61b7415b8d5b07020e841cb839d004a244c6288ca11936325464580371f1e3034080845f1602298c3ea87d902ea1dbc403841b06bd244e5e38ca50a961534400839d0b6e0adc37985670a962dcc6508c8b08be244a5e3cca5178e2f142b286850cfa318437a8f61194d318615c86850d261a2c2a5854d0cfa2f3c6538f93097212c41aa8c950af23a3462c4bc79e9615925e2cca5178a3d6c7aa4bc58aca152c2a68c61178a44ec5e34c61994a15946538f4105723e4c70b8f470446318411b80bd1889385e2b2854b1ec244e45ec84e11c2d3d867a08d5b18a215546938c8a9eab3af46224ca59eaa159c7ad8ca502c63112652c54d0a9e152c2db86850cfa1be425891bf1ec217842f48c450a6e10145928ca49ec3152c2a685b70d0a19f437c853b18893d6e2a5854d1eaf016c02c85ba9eab1594342867d0dee3d2e9658f418a9a3d027a3c54b0a9a4b527a0cf410b36163c5f04f418a9615349308bd69dfb190c6304c69816e47925eec6930cfa09ec2a5854d194e31446348c0d04b62a02543c54b0aa207c44e1c1b90315159677e8565150e152c5e9854d17ba0adc7a0456584a63bf44a789c3188a159476949c38a962f4c4e1817718a13bf62a586850a9a19f477e85b70ace3d1c37c4efd8a962f4c2a68bdd0d0a19f477e4f47874616ec622805902b53d0e2f4854b0bb2153c1cc83d906cd3d0610b859125953c3637c83a31ea53bf637b82170b22329a762c3a30b7530062a6854f07be024c1b6837f18012a261cf8446950b3a543b047338db60cd43994559838e15623f9c3a10fe52a065448a810b222a12758c4b120a53a562e88b689d2736bc09b8cc897532ea46a94e7f817a391273ac39f11a2131a6e6c39f1efd355e27491cf09c62d6a696cdcd199207746ec4bb98ba21d825d4c13d19912e36303918097070ca41108e3096fb4b7c16f4b71803606641bc4b658bae481255bc17701b6357a483c5d1120d27de30b85a3241527c610e82231111279e9bc8822935716cc2da8062934b1094203493b87d639d20acc22102b24b9a3b2c3290ec924e63579104926f0aac95e491b8c3a3d1a48cc6d51ee12456043808b0c2201b2433c5f10bbe4ce2415c4f90a062f0239fc109209d17368c1873f2481085e5be84d71771084610b85cd04211c86191850d0e41209e17b81c9065e20863178794903f1b149a548198c0e4cca40bc61b1ea91ff636a87338a361cca394cf290ffa205a2e4c6c50a2a1ca2226c44d0d8a1722409c19921291ffe0e5900b1a923a2a3f2c5470bfe1f946aa47f9a3064cc493747f38a9a152c2de42cb88a20b2a3f6c1c905ee0c943cac7950fda19ac85547ed9e0e199c3ca47e38bf21c4a3ddc73b10921f9c7b1909a8f5701b404247658c5e3d2c25e87a30cce40423b0c7611751172e74287dd08a2141c2e58c388ec3135c5b2473d86221c5a128c0e722a6094239bc4dd17511ade186927f048640848b28fae8d6701ac00e467b8662145c394458785d60c145694577811e00b4015827a8673023c97b42198b164e642c34159a1960d12047c15909ae0ce410c808f0d6e19e433d8f71166108660ac84ef04320ce62bb8b8302b21acc232823309424e5210cc08f0e6e1a645b88b8302b215dc25083390d6e19e45db851321ba1e0c3dd8ca9063e18d488a8ac1142a072c31880932016086410d81912626162c57c836b1f4d1cde5b88b8302b215dc25086c10d6e2eec2cd85f71f8220ac3f4926f14291cd61d693628d7307441868ec48aef15dc33dc4ef02b115de2bb808f0cf60cd418f8b8302b24eb42e88b710d6e19e435c87351726023c5c18b710d6e146c8788fdd17b6166c39e47358a8e1d9428d90f11fba2f6c5148aab0bee1cd235ccf7116462cec31c82ac8aef023c33d8335170605649d685d116e21ae435986b70cf215dc2c88f710e6e1d845918aa1024243c42db81271b8d1d863b2851b21e214343b04765956e1d945034737970605649d685d116e21644047867b066a0c7c35b873717261cf60478b710d6e43c45dd8a15158217dc110926f03963c348054737811e19e47b886b716611cd6384873c8cf719e40478b8302b24eb42e88ca90e6a2dc435c86b30e663dac28d85b70cf62c7c5008b8d012616446998e631f620cb481f8ab48cf719ec26a81588cf7023c5c18159275a174433c87330a3613cc654873516e2151c35b8a0717262e7459187070bee1cdc55b92c11356175619385d48b4f) (ReplayFast.packedGroup 6 0xb842c34167871600940b381dd034a080c2f085d92611080e89f8166834b152c2a681c3034907760b380c7071600942a5854f05720aec8fc81dd06be47042af41dd8bc21764330419586be19720b3c1670abe031c1c5802506be0e4a0b3c0c7071600942f085eb0d2617640ca81dd1d3e0b840b382870b661bcc2c982030cc1164e37980250b660aec0e180290d0a17842f486910a9a02e432c91ff1dee3b4420489671122125c4808c01125107761c580c7004a17842ec81dd0b661bcc101866106bf02e40fb8e4484070e2c063802901763bdc20d891e83bb06541c581c3004a17842a585d90a9a453c2de87f3061a016c7228660832b0e2c0e180c7004a17842ec819503ba1fcc7bb866083bb06541c582b7063106561c580c7004a059c2d9819501721b7a0cac38b1ab6031c01480250bc217ac2ec82030cc2165c05d8c5d1dee166410e889082cf070c2f086930a9617642a8867d229e1fcc13e90850cc1031e1c5854d03ba164c1af82b302ce09bc06391c50329031e063838b03ba164c1af816704d6157e03281e1860a31ea0cac54b0a9a06542de40c783ba164c0b380650a9a2b4c517832103c2471406341e1866e3212063c1dd0aa2152c1c5859306be0acc0b3818b004a09ac2ec85eb040e0ad44b980c704de06563f983a30329059e1c581dd0b260d7c15980650bd2152c2ec854d02ce157c84b81e10b7a1fcc1ce83d70d16271c5698b0f05d22fb463783c518e51a2e63f859785da0c0c4c841e197e2313c63d81e1138e0bb44c8455f82ce07742c9835f0d2619f45fd41a5873a16f20cac5e90bb20f5c64d8bf31916106c2af4167871607742c9835f056600942f485eb0a9617642a6820502ce16f41ce865907ae06540d28321066e321a20dd1431819069651789e509d627fa0cacad3153613ac5594167804a07742c9835f0716106c0ed825300ca313c62b81a5210e059c3b3874b032a165c14383271909165e3428693066e0a9a1afc38b00ca17ac2ec894f229e3c0418b859706bd164e0ee838b00ca00942a585d91ab60ae415b82bb0b261a2c0ed831706be0c0c63d8c4b0b66077c7c0817711711b7e1c582b700ca009434285e10bd21a442ec854d0de6077c32c803b007200fc45c89671122235420484972306240449488290f351a2e0ee838b056e17642f58d5b004a164c780859987160adc03280250bb221ac18b89c703be165e8408c7a8b2717ac2ec85930b2e081418b89c7210231fa2cbc0bd04560c5c4e390811865164e0ed831706be0c0c63f455f878a2baa0efc2bb1d7d07761c58065004a152c2a685510abe076c0ee805b00b2062c0ef9195056e0c742c98beb1866078461645938bc2176473f8565817e19820efc5e10bb2310c73f80bf0cbd07760ed8e4503be0c741358ed317d630bc0ee8c2c83bf3b4c5f58c3303be30ba2afc38b0bd617642af82e5060a0bf44e38a8b0412081c1378567181204ec5f5455f871617ac2a585d90aa215942b3855f129e06ec0c5826b040d159e08992628abf0e2c01285e10bd61a4c2ec82050abe3a7c170815f050e44b476d8c1317fa054463b4565871601942f5854b0bb215446218c330386157c186914f0aca0634102456587160aec0328c43038600942f085e90bb208ac32c809b13563b4401c889108122fe404989008abf0e2c15480650a96153418e89bd137e271c15b85ff0d46271435f855f0dc50e2e1c58c448ac31afc8f8448b836e066a1afc54b138e2a2c56982e906be312a1c5c38b0aca041c931438b8716009434285e10d26176433080bf09164564151448b8bb2178432e866107421a142a5854d0cfa122c0db81150df216f2245c5e10a9617642a686610cba0e8405f81b71d7e16f21aac5ff205d078e29d901280cb1a1433e858d06aa1bdc032417d879e0d8a063c54b0aa200b40dc8769031501962c680250726159c2a5806517ae0d54063848b0a9601941aa8bd70ace15440c58561063a159c1aa854b00ca2f5c2a8848b031615345e785970b3205f434d89bd1fb6078c2b286930cfa09ec48981050dbe056c61f448b8ace0c140f1854b00ca00941aa8bd70aca122c36f8c65150e2c0418688b0891700942a5854d18ce31d41558b01061a2a020bec54b004a1a14349817c83c7152c0328bd70a9a00942c683550aca2f3c2cc85970ace1a14349810b018e078c7c0817d845626f41818e8d091605f20f1c5e10bb20e7c32d417d8a9a152c5e78a230c56086c34d895912aa26f411686071fb6071c05087af10720abc155877b1dde1d240f182550eda05f2063c54b0d3600943428693045206cc4de8a23053e0c7c25e406586aa159c34286930a9a17fc4a9821b00ca2f84063856105ca460441e8ea90b2606cc14f831f0689164e2a6806517c200942c6835512b6254c2b3838b0aca031c2f085d90cb62f748a380c1020a472a2b0c6930a96153433e827715020aac17f8c64818f2a1c345406586aa254c2b2854d12b6159c35185ff0716009432086930a96154433e859312ca14a45e28b0522ce2a1c84281b904f2062c063810503b63c544688065060a2fb46398d550e9e0f142b04b05978a15342b383550d26152c33e8b0504ee312c17f8a80960b0d544a98565004a2c14458c54d0a962a04458831c978b0d544a985910aca00940b98b0502e615342a58a8102ee))) (q (q (ReplayFast.packedGroup 6 0xa401688b083cf08342778859008a13bc485830b088201f46aa88390ef611040e3860509de079c0bb889c808b083422083b9008a2a7c388874e808b01140028003001215ba54fc4ef10f6090c2bb82a9011e00ac0168eaf05ca110454f885d105a01f433381e4953f0ca412185770552023c015802d1d5e0b94277876f043a2162106c02b005a08340478a9f061a3aba54fc20d005e3fd4220860514462a7c43788c30c5e0ca43518fd30d7a14444664a9f888218142778d01104221ea511c2e50bd50836220860509de288c1068ab7153e0bb48494a9f8c222a7c172916903a20bfc4494a9f89de2adc106862f1446110430287131fa620e4418883d0d7a1dec7548b01153e2332580c611005200b40e8820504364a1a55bc6a71139288e2778ab6888313bc5118b01160a236442c8441156f0ca443d4441938a00b401784410bfe2274353890b131a15c44e389110b1a243435e914a88832274014802d0d4e2c3c55b88430e721c4c17290a508812c3e38886bd138a026c4884b01944613bc582802d005e271420688590bd60b941868b010bfe242a580c87b1216368c45f482183962082511c4ef1446023c46c896712161a8c43d8303043a0ca4684876f117e0aa412185769447181c2778b0510f6227431786a706120ca47ed8fd310622c043628e851446240a582c4ef121d2c0644e8ea110623a14488931710f52b4e30589c6956f00a40178a031e0e21c431686a910e92a7e68087110c5e2a7c0e582ed0e452a7e017898d1186224c9208a8110a52a1e437845910d92a06308809a9447288c3619254944740b4287851712623d7c47849c7805a00bc9ac49c58c1e184442b49bf81b6225a4dec94b11ca1ac44b349919d663a149d3497390ca1a4442e4967805a00bc30a857492cb036c456495b8c42191a4acc61b22492556015802d156d254e1ae8e36929f183489249299c6e0f1466b491f8c423c5a3d7c02d005e1eba489c02f12a226344b449018c1615c246ac4d510b522e648884d7126922d62f588968feb0c943fa48b1863a332a454cea10e260bdc449489180663eaa3b6c76d07b521ae2a388b49053052c0a18d8e904b342c0a38cee900b34346c881431b5d200e6d490651b191fce469802b000a000c3ebc11f025635023e1c91d09da47a447547af8d623fca3c6c61d04091e161ae807d19a11db61d684468ed30c3c3c2476785561e323a7c31b0bd51d2e4618691119d1d2612085768e8f25bc48e805100a622dc15f92d705560144027802b02b6351236fc547100a1dd47c546b3805a00bc30a926d0ae21ac42df4693882a399a348c6b526b51a2e198823b05e6486a2f5c08f04824c522ccc2e7264106ce0d991608aa30cac19189da8a9f41e4047919e8a871c2c38783188937057c622446d9aae473c8eb446783ee0c720cac3a1032910861c68421100612a21ccc32b09190d9e55687df16ad0d8e277935e804b00946228c8b180a0e6443c41a5817e056a0cac54b0a9a19647a9417d8c8216ea046c0b706c500960468c8b0bc217a42a5854d032a0d9c611846702fa30f409c8133186630246938c3f0a6211b42048c3b07c6052c6208149023604740d28a9f164e2ca45958eb723560c3c28d8025166212362ff86a309fd11b604685e10bd215347738ec7081612340d24467984604dc5f5436799160d9c23643eb994e3bf464d436786ce322a1ccc05f227d0d9e05b8e2d227d0d8e08a815a82fb152c2a7839902f906560468c8b0bc217a42a6819506c6150c03591c908163b9c1f586850a860d9c348854d191617842f4808d00d647242058ee70936476c89c85510a9a322c7738d2708cd15462f085e9011a102c58f84dd1645150e645846d9e8644fa1f5c3eb19320f8c6494467915211b42338469182d11b6648846d18310e06083904e86c706542cc808d19161a142f085e90d2215346208c0906c6102c61e8ee707ca30ec6938c3f22be1244233854316410d9e01d80cf0aa10d8e2a5854f07320d8c1e78366832b322c8a8819486cf04f45f541959916153462281951dce3b1c28c815e832b065489f804d1e8615440678c1e832b17a42f0808d08121a14348854b0a9e03ac89f83671a4e0e0479983b9092e14a40ca8c951936029c1f184210f861f5c65080fd08d612a42778b228b33322c064913f00be038a1f5c3e507d6323a2cbcaf902422a622c9c0110ed5161e8b18ec08aa315442a780290d65157e41286e0883702dc769439381623b4a1c5ceab1e510d7e2c8858f042d0aee3238f110fc5080e342854b0a9a19f478686f683bf01740ad41dd816247920d2cc1102862fe20cac54b0a9e19f47d2836682cf468476040c78bb24552012c5d922aa0092032c2ab21d100960128065194d00960128167018e0e2c2a5854d038616f40d283a3032a106c5c3419592e61d1c84b86930bd60b842c38c7e804b059c4b980c7071600942f085d9032a077c05c913c832b059c1c582b71516356c0638065004a17842ec81dd1816065463d41dd82ce0e2c15b8a8b05760ae44b980c700ca00942f085d90e8e07747d9835f0022197c0f080bb2345078602d8433010d07762f5869318f60b841738ad282cf0e2c0128065018e059c8b5854b0a9a07840e185bd212e01340ee8c7e83c317842ec81e1037e19720f0d09703c107762f586930e8e) (ReplayFast.packedGroup 6 0x22cc423808f0fd21b7a0d3c04512da0144029929b034e233c18688b3057e1d9e1558e288e470194027805304691b7e016802f24da15cc2fa924e889b023c7574257805600b412b82591abd0b3e015802d1c2609746b84255847642b20ecc261038e18bc44b88bb1f160cbc391877480cb01941808261065201940ec86bd24aa087475541d984aa0984032832903b249544258ea9059e22bc2f583e585ca3d22167c04504c209541948065043a076492a82cf10963aa437182e50689076612a804503b20b3e40e896c83b31b0c12a806503b618340ec90fd0a2222aa0ecc60d0d221c2c12a8261065201940e381db0c5e000c003894d12be22bc301854d0c6617ac18782e5119a07643d890ae84ab01940ed887f04c2087419481c70c5e0114382802d05f641841f286c304aa1c2c348860d089a25344af86030b9a05dc2a686330dbe23347058e0d074a0b3c2f9444d8c1a1a440ed887f005a43f4708817712910956320896d12c2244c61b924103221dd4735825487cb098403282fb061308741948eab24a901961308045089a1d9c032860d0bd60f94184929b22d2086c0e888cd11261af419482ab24aa212c75482fd06810c26226804504c21d9c03285eb0c1a25cc42888630d3a1af443f830887cb113413087670bd60f94428886304761af417890ac87cb113494d821b04c20cbc31780450ece01942f583e5115e1af492a88471dde3c0c0c880511e9e0b04306871f0e3a19e4340885487cb086c130832f089a01143b380650d2218bc11d90e905ce460c15590ad0f363d8c35d86c50d863bbc425892512be422c7818727032231f4793921711f60f9472a406590ca25b494d8611043645a42f581d1116601944674767889a01143718a8110c91b8e306856f8d5e1c72226c045089a2194308856f013625b22b7c61105ca09840228029005a1af40d388cf03a20c3410288b30652495410d82ab1ef9069e35e82e504c20cbc0e581a714051136226856f129e1b8a37dc05300a20afc015802f119a224c3b388be8dc70c4417282610dc6086c37d88cd11261af415583291efa280a37dc21b04c218bc19781cb21664a1a371c60d0d2209843178029005a081465181c50bce163437186fb115e1af488088a28df70984317832f005600a4016802f047642b435e894d0df6357c65a8d791aa6155c7a290af26260efc47346fb81b62442371c261008a23343a588930d7a1a7415589e70dc515be306856f224a218a2b7c26110fe01144b9844d10a21aac30686bd06130aac92a88450fb60c22226c60d05ca0984317804506260c3c43f89731a02214c0e5872310460904288857710c60aa435e869d06131b8c3fd858d1bba217a130c045111a09842f58313109e0c240ed887f089a01144468029005e18b443a93490d52118e44184e710e1113613082410aee0aa4022888d061e21bc0e48d01144642cc1a1430984c201144468691110a222417a884f06120c3c437832513e2400c288888a861317ac13042f5809e014c189823525350986022888d10da0984444860d06120c1c17a884e861321b4015830910f6036c6b9430990da01144468309109e21ec348895511090c26022888d062221ec437886d0056001400180db0fae2202130c26110f50bd617282f122d2074443742618c8221b4022888d0d222214027802d00a608d4130884f02ee088c708426190da013c0298641046a01144468691110a17dc31086ab005200b4017861b1e324a6c102886f1a022a1c17281c50be208ec161844d11161c8c7b1887d0d5e1fbc3c587c9101e098406d884b0db60aa41318f090cde0b1c1339351204621c2163c58d0aaa1bec24e8462808b011432086210ade22c4163882105ea21ec3ca886d109e0c24388910d0b1a1d14442817719111e563208821109e023c2888967111622142cd910c85eb0b1c12480450ade22c417a85eb0aee0b9415487e3107a0ca411088088e8b00b401792ba85eb15bc022862105ea22c4014802f25a60f7217ac0450c8215bc163882110a20bd4887884285eb0114320856f058e208442d850f20590b1e16380450bf20bd417b88bf09aa2302345c61d005200b4017868a85eb0b1c17a84ef11391a2e85283da85ef0bcc10642c785ee15bc45880450c4200bc437884f058e22143d78ff5111621b435e868a858f21ec2b788b1008a1d144368511058e222a3a2c86f008a47544188eb304760bcc2b782f7109e1874320804f005200b4029832b058607143a242f7808a17e431088a910de0bdc0e48d010f2922a62b788b1008a17e4310802d005e342410f82f5112622a4913883911861fa430a924f0ae122c634c86a50d46259c4854821809e00a401680530c3a07443a2c235040915be2b7832910421d1427588219042271c02285f90c42239c35e84891fa6210c17288b11169271e34d86a51221208602285111042225c4588843273a143c46e48b1a21e0112410c4eb0e8915be438844189d621ea185c2ed04190bd602285f90c4214442f582e5041a22fc46686a51a021af47e9420d865e20820f3c5f9005600b43228d831c32204412e87390fc5011658284410c0a13bc016802f041a011455b81e7131a182c2b889c7113a244443d88590aea163448683091d421af431782f51fa5079e022820d0882079c436884f110a05dc427886d0e22)) (q (ReplayFast.packedGroup 6 0xfc426688db0242128c6e1446380ca118a2c5c1c51ed60c7c1bb805300a20b1c15f82e5000a000c09683bd0b1621b44378881055604846dc458b800a000c096804f012e10444498fc911791046028804f00ca058c001809707e6229449588f3055604840498cf887e70fc482486011d6622643d18e9687e3228c1f2c2ab1bc50ef6032888b119a1d8447d860112690e9602a869100a616f4442888b110e1644727437780a6014416382bf038a001c36a904304920cd431c90fe858f071416383f1058e071419a800700a6066c0e286c90d5e1a443858055191a405439885bb0bc21bd48cd835d84920a9a17ac02b005220ca163c6af051f3dd418a42318396072442741c5808a0194028804f00a607144b78231116e0afc155826182ca378a118c04514fe21a40328051009e00a4016887f02ca34b20e2c0450f850196032894f04c201948f486af0d220114027800900a601540e2891d11b2243c3648f71051e23b4221890d06f216ec20a858f1d6239cc1b68902838b098403291e9008a013c02982c7111e23ac4b582f510d208c410f81c485eb0114163893f00ca0bd482892d70fe50b1e03291e90d923dc41ae82c710e2134c440435d91ae134c47842c780a61a4402a80650d5e1b2414785bb009e47a47b8844304c200bc31882c711ba24cc498835d0d250a3e7b880050012015431c8fdd1ed6146c22b83771d9a0a3c2c542c7889e0194364826123d21abc34880050012014c02a85bb0dea3ac424e8457058e13cc26988e511b61f0447142c78d923db4357870b0e5e40542f091a884c31a44032890b23d22384269892c8427023c873406580ca1a4449684d712150196032888109ae21ea032c06511710716014802f0f0901960228051009e00ac0298055038a08d443f83f314fe0afc10988eb11b2225c03290f10556130c4c388da8427071443f8a7f2272013c02982350c1a0114014802d04260984269891d117e18d418890a51dad098e022874684c30114482835d0e8e2414028802b005e01541304213838a21fc53f804f00a608d434e8051005600bc02a84db120a0d741098261a1e2228c261892101b612846bb4213808a22dc96b9306838b1a740e28221043a09841f9821311b2136c4824213838a088410e869d04c2183438d83f304260c44276885684271a740e28221043a098430680550d22014c10985bd0c6619840288715011e0afc1f983a5058e098a1d2c04500a2234c37d90f124250b1e276806484c71a740158029005e098c1558d79196a0f2444b4263805600bc6b691f306ba225a130c02d10c20bd478c88ad1196243c15593688427011432e8ca30c6a21a20ecc60d0c6a19720e2c69100a200ac014802f00a6071430683f30e2a023c15f81d919a204f46b241d983b20aac44b835d1139076601580291ac2333c1e48064838b0114004805300aa17040d3896b038a16444ae92f121de3f7428d8376838b00ac0148cd5027a35a20d3c59b1c8101964df88d8808b013c0298065046a0984317832904c608840e281cb008a4a6c17290b30689011613081c504c608841f2804f00a6019411a8045005a00bc28881a712e621442fb857d0ff1069e13081c503960b041318221034e1a4431785fd05d219b48758775101e0e9492d92e7077a104410981d911c1084e014802f0c320f5a0e2c3e50a220984131822106520f94027805300ca08d40d3862f008a00a401682c70c364a6c78c820505ca1d2c0e285e70e0a17dc55586cf04261ea41a242c7858e0984131822107ca013c0298065046a069c022802f12e647a442c895310ad0b1e180826304c20884027805300ca08d4715826104c60884027805300ca08d4022802b00521b7c163866f0e951b7e13082630442013c0298065046a00ac01488930cdf35ac66b8b83025e0b446db42c784c60984110804f00a6019411a802d005e15f43bc426387ca013c0298065046a069c3488261005a00bc4a5826311961da478c88ad10c21de4133c9f10af9098e0d3869100ca252c1f286af04c21b7c45686ab23060b9c11d879b0f32095456587cb0f1e19bc35d890f12ca417c13182a9058e099c8f488e48dbf14441f2c1a700ca098439186bd0f2a212c75483290f621e2c36f82f50bd60f94430478b8f621c8c027805300ca08d40d38261005a3c6443090610f1622b23d8c723009e014c0328235034e1a441308045005a49343d8874b1e322174830878b114d1ec61308723249a0ca435e879510963aa40d3869100ca4ba445382f50bd6217417292ce8f2b4954130472380a6019402a81a70d2217041308217129a0ca4382895f0e4649549ce86c5124a40dc47d850b12691e2e18785ea8e47019410b82610442069c348894d009e014c11a802d005e17dc42387e90afa49ba382c5f7065218bc7a88f0f1e511b7e35e806504c2232c45682f104a9069e0d38065009e00b402986df046a384236fc04500ca25a41108260834f0114032896904c20884022806512d20984027802b005a00bc02981a7046a0ca46b5851111661b7c12e825b10ca0d043d787a912a21fa42fb857d12b51b7e0d3804500ca25a4130862f0e0a013c014802f00a6076c0e385fd02ee08c44a88e3719ae317c35886df12ce204447483bf1d21069e022896d0e46069c43286bd008a01944b482610c5e4934830925512a2) (ReplayFast.packedGroup 6 0x114447806512e2434441c87e9219208840b1c02d005e15f2096c06502c604b4446888b21da220c2678880825b0984110812c82c7097c36e812d04c2086c0f2806500a2014c11082cb05560afc44682ff21a220f4754816310de0c8c1a1416380a2013c0298055074a056c30b85c118d62212096c2610436097c0f2806512d204b410b816313e20bfc1558861068e232c41088e527263a3a1a3c25f03ca01944b48889005200b481785f50c0a081443388e482c707941938888825b0794444832703ca43b4032896904c20144027800500060d1c28f80f5012e058c49984d913e223944308803104204b21a3c1e500ca25a4444826104be27c443087af129617fc8178335119509860f28065068e25a4446804f00a608d431e825f00a200ac0148003005a00bc04b832704c2147487683d5057e25b447482ab0bf638246b08e27199e09741e2815884c3013c0f28260868f097c1df90d1107a3aa41bb90ed05fe013c02981e5046a0144015802d02c6350c6e4825b068d0efe1bb90ed04be0bfc0f2888912860fc419383be87e307940278053046a097c028802b005a058c6a1825b1b910efe3b784e513790dde12f804f00a6079411a8051057e0ddc1dec767042d0dde0298051057e097c02781e5046a0ddc3b3888a86ef097c86888311d66460c95c863d04be0aac82188cc84bf0794456886d0442013c02982350006025c12f8899059f024c68c425f808a22dc167851d04be3bb2167c04f03ca22b4436822104c3014c11a805102c6376212fc0450daa22da0f2c2cf00ca097c459870310da00bc13088af131a1694453809b11561a8c30786110caa18ac44b8851038e087418181e50fca0efc71b4261859e097c03288b3005200bc1de865904c218141ee889684c3097c1bb889300ca22cc1769181113a019412f88b30d36098441b87db10da0ddc449832105da20c475993570ce21b8402288b71d4e073487888a0877b0ddc03283bd07cb0c6494d43bd84be21b41bb889306420194459869b097a21421bbc25f008a445445b42cf84c2014402782cf02c63812167c06504be22cc02288b70c6a446445184d9112d098612f886d00ca00b4017858d059e229c13088af0136184443f8851043a15f2130c06504be22cc2c682cf114e011445b863510da014402986dd0b220afc45586d125e209846aa88311d660ddc449904911450dde028800506ed098612f8065060a22ca12fc04504be09843a343a5805200b464b4377866a12641248e8305410b3e016802f12010b1e36a833518a5098612f805300a20afc163826111160bfc167894d1aaa20c47599183222a2332167c051000a001c016802f00a6182c56985751222066c33c8681054603d487884e10e6d098617f805300aa0aac1308553059e16f46aa883d1d523dac18f8342859f0984155802d005e31c2130c02d005e0984480826105560bfc167888500a2013c0b183271bb60d0c3d28e9b23060cd446142cf855618d4014802f2232391c66c83c911c10986155804f0006014c02a826121e20b3c44285bd21de02647e388f4859f00ac6b8802f1c8e0144002800900aa2b4c261837b1c96117c07a8e49120509861558051009e0982163c05300a2097c15f8065009e0014003802d005e01544b682ab058e25443058ad3122e15d40cd86790d020a8c07a90f102c6131c0e68dde858f097c032896d055622340298051057e0b1c4328611222a233c1678ca3043643a2167c25f00ca25b40298051057e223488a88cf05ce460c3cc858d06ee0b3c49343778fb61a8415592a4859f0194446832100a2013c8788f95128e058c1f942c7805a076c10e817710fe382212fc065008a00bc4c6825f12e222344a88c8d0136184443285cd066a233a12fc065008a097c48e84eb11d6183c04d425f805e263412f890b09aa24b212fc25f0882019404d8611191a0b1c46a8858858f17342758335117d097e032809b0c1e3234017898d138a238443885cd066a22ea12bd0a102ee3acc12f41c5986e16943678c9f191901960328053038a013c16382350bd6014437182bf005600b44638257059d01960278053058e08d40e280650dc60ddc0288055098e17ac0158029115e22742528e571afe04ec67342c7858e07140328051009e058c1808dec858f0714014802d0402014402982c710c21b8c2f58863057e214415582cf1c850b1e0e28029005a0804427802b044238ac6b5813b19ad071616381c486ef241c4a241c580ca014402781c502ca0c4c43f830f000a000c4378853043a04ac17a42cb93e2088442742c780ca0714002830f000604ac027805102ca4c2a14fcf6b253e0a143a441c5800e014c1f2819b06ee0b1c172806500a2015426386fb05960a3c0e28f95000e014c0cd86d500a20afc00280030d020a7c18f812d077a104443682ab07490b2e0e286d500a6014415f800505961c5434080f505450b2e0e286d5000a000c2eb86190e621cbc231831f09e604b416543e5838a0f947ca858a87cb0ddc163806507ca07147b5831f1fba13cc0028003025a14841f882cb08c50fc60e28691005200bc02a86190d520eb47e283f707ad0f96028804f02c6014c15f88cd07ca224a165c05100ca0154262804f02c61a441f889451282229449589230d3a08ec36082ca87e3014c02882bf07e224d426688e687e3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c7fd4341811e3faa13bc08f04ed09f6047827c84f3023c13c42f5811e42fa167c10f02221bf2165c32d139d0b260478c4c858701dc09242b98c1e4d9a156c69d0ef90a7e38385d484f707349a94267811e0dca0bcc60b02f10986350879084bf04744e6425d8d7a427a11cc00107460704380423186a2470210fc1f32401083e6fa8e0302aa34320f3c7391d3608ec7da85c7058507962288471203e1ef43e741a7a04a418c18791751f59064e2eb85dd0811058e2988dfa825b4d9471a81c1084e183c31b83ad25fe0f4c05c835b004a3c94116409b85221a5a048c08f04f5019608491770505015600091b280a70ae48514051a42a021c0fd806c809f016c02c85be808b0a7481382a0805f1a6c3528b58805b04442a7402b856e023c1248fad04f60c3476c4029817e479200fcb730b9a27fa004cdf50676378a003c00101823ae47bd86f6800b182c2d6920a8007461c15140018002000c003886f05da04b4120857705521444445801f000a22149c98d54800b000400f8003000e21bc176812d005a00bc2068ff50bea182c0048231000a460200fc003000e0c8c4374007864e007c001802f025a001c4298ff5118600042f582e51aaa20f475482410b5215da00fc001025a0c8417682410aee0aa495e87cd25c9001e0ed8003025a01943a74005825a20c441e8eb31d520b0c1a08239055215da001c001008a001400184f111d5000e0018045025a0014447808f005600b4757830d10d2087443f800100a2013c014802f00a601544b386a91f0225ac35186250afa4432001c045000a23fc001804f013204b4447808f005600b4757830d10d2087443f805102b6024c6814005825a013c028808f005600b4757815b003e0c3443f80050006001a00fc12d011e00ac0168eaf061a4454004c9f105962182003c12505e900060328001184223a2000c065025a023c4b3816312d2069c014802f0d5223f4001804f013222341678065025a023c4b3816312d2183c04d8001005200bc90b83dc80030194096808f12ce2544022897102c625a4307809b12da0a7c4b08591005200bc354805500120de40038053033618d432e88fd0006013c04c8547109a2234129802b003e00b42f5887f1ce238646998e7919d2360c71282e5061a076c2ab809106960f9c0c988cf000204bc164409b80ca026a0d3c029005e0194096808f12ce058c4b486a9005a086c446821d10ca1ae430782050be20f5c21a8f4500ca23f4001804f013222340158029000a048c74c416380ca2234110806512a21904027805300aa058c4b685c1046a069a0b1c511025b01940278003005a014c0f2825f025a026412e823503ce16340b1888d12d223f4474874506d608844a8886502ee024c687416383ce1634027805303ca08d412e8261025a097c028802d005e0154107887111ca235c11090d10bf220e43f492e7082e237c0b188e10ae615c433c86b10bae0ab415f88e7098627020b1c25d041e079447288710442079c0278053046a058a107c1e70b1a013c02981e5046a00b4017874506d6083c430884f10ba08842be420f83ce16343a2804f00a6079411a802d005e083c1338884841f079c2c6874504be083c10f81c7025a434441c92271dde4b2447a420f86d6079c2c68745009e014c0f2823504be0194016894b13e20c748e841e7809e014c0f2823504ba097c028820f03ce23941b588610ef227c44de82bf0779079e10781e7009e014c0f2823504ba097c032805100aa08841a388e906d621943bc89510d66168c15f876712d90dae027805303ca08d4032882107c90d1e9c790d083cf0d1c0f3831f009e014c0f28235000604b404c825f00ca00ac01682211a2e35a4707825b23ee35721a3c04f00a6079411a825d04be00a401688e50e8a252c3bc88610c3a219c102420f83ca0974096825f00ca2234444887510e21a9c311910d109e208418c868a83cf0984001804f025a026412f81e500ca002402a8f6b06f2083c446888910ea1a9c3118d3303ce0f8c73c420f868e001c02982611ed6066c1b5804f03ca08d4001812d01320ddc1108d171c5e083c70d4377809e014c0f2823504ba098412f8029005a23944a582170ef21b2443087310c3a32721a3c00700a609847b5819b06d6000c027812d01320ddc1a38d3286ef097c032888d110e1584442436b805a00bc2b9922f0ae10d1e731820f1c4909760f2804f005200bc029834704ba08d4494425d825a09740f288f9044221d21a3c12d04ba079447c88750442013c0f28053046a04b40f2804f00aa0ee42218e3a84bb0d1c0f288890c46097c032888d0d4e105412e91eb109d09760f28347111210543118065111a18141d3804f00aa04b41dc844304c2097c003802d00a60ddc27983bf04ba20e43de87e907da19141b5858d074a4bc40cd88870af2381a1dfc02f1cd1097630286a70e260f2412e43a5805a00bc2c68555257d0dde0f28347111210540278055025a0ee4221826100123f741bc8377127639ea1bbc003009e04b404c8d2a868f0794032834712d213644994347809e01540f2812d0772110c20a81e5009e014c11a82211c7509760158029005a32c412e8ccc84c717c41eb412d825a098602281e512d601944b8888f04be434441c87e9219216340278053046a00b4017826112ae15cc358826284c3) (ReplayFast.packedGroup 6 0x14dc43144c5873e14d41f5c6590989080e6c186431af902663c786c901321c3432083eb0d921c34016820304da219204cc78f0d921c3404c853513760fae89285d9005902663c783eb0a3a14dc8d586c90e1a0262071cadd15aa2b6c1b58ae2813304443208f8f01c63b743a880111eb6026440243eb8f1e1b2438683ea8ea3023c13686f687d71d441f5802c90b744944dd478f90b6147429b8e5d0d5e44942ec878f10db2ea485a880490d307dc939485b8c821d4475a82350c823ad443686c90ea226ec35791251f7e21a430d885a90db0e7c2244215844208521f5c6410a9a152c76283ea90d345e4085878f23460e8c1f5485b90b640fc18a485b856e216a433c641063a0c6c79f8341048615341f581c30b75219681f831890c73b3c6ec48618a3a442242fc31d05c121766e881411981098e2ef826290b719c4120932e90b3349c426485787ba00541d88ff090ab0ec403d48538272050465c485185d60c14180898e909f0c74740484d8bb217a41e94823904637aa41bc2d1063520ce1208278904b474c4b1406180c22092414c05b00ae130a413c3a30b7e209602e84c287af2a241eb476d8eda0f723c7c10b104904d63c7813525e634ea0fdc1eb03f617ca412c70d01ea1b544ee48239ba2190c6f248218bba402240dc5d726450e561ca813f028232b22afc6a11036157a1caccc5027a351a1bec39506f9207630e83d8901b09040484809866a4172401c223044225d23ffc64114fa166c53d47f99b7a397c0a58d228fe72f545ef8bcc8fdf07c411740b38166025c04e801500ea0dec8d7440587da10123b6c39f0ed91f9620383950c7a0ece205840707660dea3c5c8030f1633d40a78d848fbb352c6a186431aa11f5e68c8db70286364a1d2c3a51be91c4e01c87128fa32464837468d8d9e1a3215dc5f90d360aea3e7c1471c7d1f36111822112f91db63b684488f97176c2f683d88f93088c11089788f8708844bb47c1a0e637b23dec3cf23151ee606280ec8f6302ec22447a18d623ab2013c0270f411ebe08a91b48af713e42bd47958e1a148a0d0ce1f034238a2275c24909d51e466828da70286362a09ac131026a32b23c7cc5b1a8d1e2e4018149028a33ba04dc47701351e263c4882910491e2667a8d8502a236b23c2cebd1a211df60af86c90d5e1c5438c85d70c3648f439785370df20adc3be476f8ede0f1c1e18ce08efb0cd418a476f9cd20f2467243e39a320f8c71c4769828233223b3c1331aa51d3e09087dd1d663ffc745474b844625ea003c6cb000d0f9e1f38f0a8e930c447894055822602fc02a4269811e09a23a3c607104d1d160649068800300e4000464587361bac378816d0c8a1a5a12cc0fb018a096406e41f582d23b9401e839d0ad23b640fa83e723311cde4ee911284170c84173820a8e4712ac74e85c88dc341e43704559961627944cc8a490ab22c1a256c38d09591c4e05980628dbf046c3dc46b38d661b7c5cc850917591c1e3838cb3026632f2383c137027a34fa382c03b007a0a72381c03d036e018a380c6cb0df11bee0c78cca8d531aa449746e1a5623ba47c786cb27150bbe11d825785de095a217c6af0e310dc6366837506e23ee2214c42f0852018a354c6cd09261aa437a837510011b7e2878b888d7336dc6e086431b8d007e53189a7003e2aca359c50309fa13e45ca46a98d9a29e437a412ba342468c095469d8652388c92a4693a19e3b643384691812a4162346c08f056e1bda345c335219919ee4d884d7133d19d63578f9886730ce4047805d0376467c13c42c9a29a0b22338c241056e0242337c6210392088c19282e90cda1734857880f252d196602f8ffc838706f40e180908c8b0d441b24629837e06ec10045af817a07c42d74601816245c20f3c2f303cd17d6111821d13c517c62a586b10d2d058674381608bd7185c90545d5848209da2d2c1b904ed162e36585a308131ac437b40078d5e16946f09123259a3db437a839f022e001a162c67505890b4e188870f0c6e0eb421393651c6a0704116805b016644bc2c58f37081244fc8fa82d3090917360e4862104464c6492d459f8bae1cba2a7c66b0fc506c60d892c4876b1c2c319860d0be5082e1a287cd1019066636c863b259a3c9c1ba9037033206dc248868d08820ed47f0840f074202d403980631d121d3479586150415124681b8f27036e06641ba86d90c764b342a78491268e03cc08583ed0002103a165c83d1d520b2a2c5c3ad225e02cc76384088afb16b432d45798d921be22bbc43d0456198a2bac6cf056e09040c382a3189202422b9c5ad22fd15b660381c107e515863098714800300046e64557800239d22aac0011355153e00093a08a2300042b6424b8002092a275c00125c1139600088d089b3000451b42478002091a266c0011ef512f6000919288e3000475c44638002429a22fc0012035114e000908e888300047cb41d78002075a1abc00106ad10560008f788823000477b440d800223ba1f9c0010b3d0fc6000870087db000479643e780023c7200ec0010039018e000806283a7081c0e981d102450f96168831887ab1e243f143c58c72066a1dfd16f0e390ef6000839f1ec90e96686814f1b210de607e846b07c610821bbc32d0ffd0dce316867a86d718a43e8425d8d3a09721acc30317190d2e2298358868f)) (q (ReplayFast.packedGroup 6 0xe7c86c815f1fee1d9a125c24b0541026e369870d01350f5631083d48cdf143499f45618d5e1582003c60d000d17ee2fd866e8aff1b1c2bf463d81f221da2d8c51d250111d607c87b8876b1b54404434b8de6469a132c54d076908f631b873482df16c40b741938dae08f2057c3311f9502467188db7029a38fa03dc46d00f61bcc0578091011a218a048c07b015e1b3404887c8815f1b3403d86f123d244942ee85d7018e1c2c25a8641015e1a5c132910501a502be23984751b9d01ee366807b08da024638580c7005901ee048807b10f6494c0ff888a80f721ec4dd887b03260244046807b0d9a190438586af018e44947b680af0bae07fc3a0872f100a11dc8828b9b0aa21fe43d78dd2832711cc04886cd0326431437f846c832701ec048847908fa11b404691e9224a02bc0c9886c812302441a589ba8af718f4093434b8e161abc06386cd048e430c0af8127024a18f4168807108ee0e92123c15f0ecd03d659c85030af502468f4807b07ba1f2c42c86cd096a21d4433831d0d2a03d4048407b88da12d4320870b1f7e031c8f491250d5e4bbc3d88449087e17742ef834b008e02d43a0847b0492034c093807b048d154619385508fdf0cdc349445780da115a3f2c6cd08ee49f23e4c6f30791167e2cf89f509d227f23d7c97f082e1f222c2c58500891d3605f84468e831b343858f6d1f7e44948f485d70bb217742ef840b081e1d341ba8f568dff1c2c7b691250bb227b2004c0091bb119d620386750775139e26884e709c62b7233ac5e90bc2102a31ec70f203917ae655813d19d5167e2cf84cb09c228522cfca0b09aa286a22bc87f1d810dbe73d836f1c7d110e6ba81331b7d081e10384ef09ba2c4a1e4c203027a1d42147c329064a274a134cb0315e6141c5774235846a337c1e18ce2846b0f1c1e48e64840b081444281391a7508164428d46830b36b40998d4e82df06142f540d1826621ba059c01302de20d2043cdaf1b22051c7014061851e018404380d122ea46ac0598eeb0f1102ce05980870222484c32080611fba209c43180d18166021c41480d083071c6438d86790b3d0346088815a816701847d080870bc21b24386802c810f021c22191890ecd021e2218061040a021c33a87ae810f081406880870172110c030870d0c82060c776863d01661a1411a418380c2060a11ac0510a8102ce13480b28307190411a8182840b034403084431df61d02043c4570dfe1ebc8c787af00c218f437f839f01a2115c22182051fba23dc04347af80c203442218741a16a0faa37fc06108ae110c0c14675a31e060a043c6ff010d115e06880610886115c7d085e10d924054386806b024a3fdc86186f10f1d115e3b38443811a0342059cfdd0165107634082a287370c6c18c81fd012108de4418d52840f2c6c26b8b30815b029c0568d18840b1d0405d854082f7080c09986b881a30184068820502f6042c36a872f09860e6c11b417b80c208140bd82070a8210947ce83ea881300541b243eb9b22380c0a88d0c87af346471f81551c6102ce3f2920f016508d61cf92a0840b19040688235040a0a3e030841c84d30e7c1f542058c820344102839f1052110a103c0d1046508160308fdd01a21904413817b10c5060e2a0823282f70344055c1151052056a054c0a9015638ea069c28f063103460688fad0d9201847d085e101a21c340698237056e19c407ac26906a2081a069c0d10c82034c3f7867081a71b240308fa101a2216c06986411fba175c2f384b901ea449418d40f5811e08141358183030e16ec37b40d380c21a2a068c0f500c2190477d8fa1111a08dc068839b07ae179c0bd822f01a644c40dc8713247e049c3c442079a2642f420440f5911a01847d080f501a6190477d83d71f6204d207ac0f5111a01847d086411df608dc06883d7024e201207ac88d00c23e842f385d701a6081c33a884e81a701847d0888d046e034c77d901501ea47a418c40f58d921c34166809f002a004422b8d1281a7018406886411df63e8444683d70f5e2012068c6c90e1a042c07a801901a6034443e47af9f42178480a86c90e1a0b4418c86af110e4a444478d1287af17942eb88931d6a1ebc1eb48938a761a0a447d0c30be2495c947488d80c23e842eb888ba24a3972444cd492115216e0308fa10bae216a443c2d9024d1cb6386872d0e571a5c16c92f480c31cac09380608e570cd439580610a6e14748c68fb107491cae3958232910704fc6f6487d8be2344a395c061231a1cac29b851d10fa3ec439683a490fb018409386c920810076127801c8e571cac0308335024d1cae364932680c3018443e85351106221c395870d10b200b2443c87d1106044429a85370a3a01844438889216a48941ee4889a3561e2a443c70d0d9248f42f0802c910b04fc0998da6910721f429b876691030f7430c8fbf07b20ebc1b2487f8c3a07bc2f9487d8466018443dd1e908d9115e22b85f090eb1874438d12508d91d9e3b38dae90df04f409f8cba90cb04bc0988cda8c87187410344c59b42364c3218d9a846f175c9a7409985fa0c044c140618132190472e87170e3610bc30d8061105208dc26247c19a5637040a18d9a8f1f1f046ec475199ae33a43218ce48407080c6b5409981321d4432082359052018411a47519cba02647df84c58c82131403090350466) (ReplayFast.packedGroup 6 0x1fb64f084d713bd1f960e5832f215d04d662481348fbb31246e547bb99ba04f46ba47258fe62f4210ac1cb06420852127c2eb0f761c94127455f8476157a3e4c6cf204a00b47d6461f9d660c8496d861e830f061c4fb42d38c1a1abc37190fd05a50a9e0da82a688d3395c6cb84691cb11ee6069842e8577165415d47278ba22d8a127c3251a521c9a0eac0db0405059e05c81f302cd05c60ea824f02e11dd6124911a8e6336d4669812f1acd1cb62ee85e50cb51bfe10186ff0ea1141e2838df08d331a646d481531b091cae848860d0c3608ba381c1a3035a387233ac39722f61c0a06bc0d72539128e33a84a2894b017c02b844689472b6c2528af0893f128c252849f14d5128e52a84a314bd09be314820104de0afa0b5c16b13851c4e32b865123dd04c66c081311cb11076367841d0df11bee07e8101020634da34cc147029a363233ac4a3093e2b9a2e9cdaf1a1a05246fa45cd998a04dc6d345cb80ba413a230c4611afd166606085988ac702ec2b192148b3301440fd85639fc60f42283cdad028a363a0c0c56303023c8a1d1c13f0fb90bee05d90ba8593016c9b740458d9e0112134c08f218107860f08c3082ef11b433a871b0c32173413482fb0e3618642ef869f0e2e0e8c0bb82c920c505de2838621044648d408c925302ed141e5d38aff09a62d8a17dc69f0dc618343b08a851772447452c899d20c227d20bbc17705f6136c57742fb8a0e0bea0bbcba314da2bcc0bb86fb10b90bee22885cb18721dd44218f1f0992174c1d48afd14860bec7c542698b321c4c2b786e30c3209a42e6cbad16d2134c5814599a07629fc34c86af150a2ee45a58b5115522d1c52c8451064a1662134c3a304d204dc3958301023e17345d34269874609a4395cab909b62a42134c3251fde3d8c425872b0bf609a49ce472b972e207c5d3471985fa3d9a389c7170e321d84542808f0ba22aa452c8b5f0fea267234fc61b0e3519d629184de8a57181c3f641638a56058a32ec4390866018a298c0c92659109e21391f525fe179c0f592508a5b38042988dfc82c7058c6ff44df89be380a295c52b0a5a37e227ac73b099113862d987b889bf14ac70044cf9a16053c6c744c78c223cba25bc06901124854037840a896b3bac7ce866088fb0f44330412b810610e409543a3935e136c4ca4367a6e619d218bc63524a10b361d1839f0cc507e6350869f14c104ae307884e800311b4063800100f611b44a7883481373d8c8f0400190b6026c236800122520c3c366870f005a01ec3f2409b800212dc366809b0e1a07e431a902b1f2a3bac23e8ee302561abc30692f5100904ae04d81f9000212dc8158ee308fa3e5477584b5059a08a4115812b10090b3604d81f9205611cc18b41f988da1abc00081f9045e000204dc09b129e026c00084b7096a44a418d8229045607643898337025600ec3c541d9845208ac031409b8002086c03d82e50136076403d836710110766000821b00f60b940ec809b97022ab4195809a83b30b9403d8001043613845f38acd098e026e4c88f3480031b343fc870d0002026c31a8ca920560b34239847b13da1abc26f409b8002026c3fc872b00f62f245b140018ff212dc36684cf0c6a32a4815847308fa0004357877d0c1a076439684f480031fe4267902b08fa11cc3668ca90c6a12dc439865d0cc21bb42da90130e5a0002267c09b0ff201ec5628f95166a2e9c3908a1881371fe404d84cf0e571b3435783350e62175c38a44cf81361fe438686cd099e18d4654902b059a11cc4f684dfa0d626ea267c07b0f92133a04dc7f9096e1b3426f877d013618d479e860d03b211f409384f58cc216d4000c0011009026e04d87f900f63e5458b8aad05ca2d5c27a812120fa27e204dc7f909be1abc38684b70d9a21d431a8ca91e7a183404d84730e5607642da86350c1a1984000877d100921d63fc84df0efa3e5403d87b309e621d42658b2d14220b949864875a1aa2af23d9c6af0f65137e3fc870d096e1b3403d84df099e18d4654902b10e611cc23e865d0cc21bb42da901300021cac40244cf96fe133c5ab44df8ff212dc3e4863510e6138426f4873a05611cc308831784260c5a26fc65d0cc2132c49e855509be10e457c47c989c201ec3e4486f8bba1794330486d8fbe2d42433c4e916b51fe63fc885b929e11b242cc32126ad213e43986608ff31fe4366846d0e1600b403d815f06ce0c3c3f28835a5f22d8a3f2cd530fca13445ab47e581b61344538436782be1b34385802d00f60d9c53f87e5024e36bc6f7882780d220121b3c2e506ce057c6a980db14721f7c53847f980f62f2c3fc8b8090132f2c3fcc4cb17791f262658bba85df180c17747b98b5a47f42aa44c786622b3203dc07b098e44a462241f983f21c523d9cf3b0e29131e236807b0c8244a43d984c703ee0c4c83c8ba88f671b34236870b005a01ec894887b10d22ea23d8c7b107b1131e2dc919d1eb2131a3d8c3af21b51ebe0a58d068edb054c0aa8cf28eb735d466e812f1b7d1d063a0875b028a0524679475b99fe053c6c447419a4a36640a18dbe8e6b0eb47c846ff825e1ae234acc49175111d6067906888931d6c23a407b80f6057c224846d0c823efc3d98862889301ec236839f0d2a43647df839f02be19048ce84490c321d9c78d812706ca4bec934876c8d2b))) (q (q (ReplayFast.packedGroup 6 0x940364723804a430a382c025233d1c0e01291a88dd3009476e46df804a44aa354c0251d451a6601289e8842700941094697804a2e6a1e8c02507a11a160128e88819b00940664485804a121223dc02508f519f60128ed68587009416145f3804a17ca337c0250d2d19ae62480868cb32d5c96189f28b971adc5a9419b866a497c12483350daa1ccc81f8f6b10820a9c2e5819a836b1b24821903f066a092431c9233108206d432c465f86da19ba32cc48b0df917be0478243112d0e665a9839916a917a630791228bbf086c182832b213a0d122a5c5df0bce196a27dc4fb0a950be65de8509173d02be17c80af0cce19ac2e745e1823a046c56045d98c16197a2a6c50f023a3fe22a5cba10a122f0a298c515163d141e0128611058649fa282c0c920cd13ee287934c893715242ca855e891b1a642834271804a1ba4138447d88fa12340a6815519e9123623e8dad0292342a23ecdf10f5e36a222dc1910e51114e012910484971c14125406785ce019a1bcc4fb1f090d3e31787e4813718bc04d422b8a721d320fcc88f111904ae115812a826b189409a406f80de0d3a0f4c69b03f105ae0f4816a84af180c12b435b8daa306a198c6750d51079628281e4865f029c1bc413586423bca063c3310e45009624d80c7188a00941ad884d0a7610d409a40c7818e397216bcae1091a2b8a09ac02505ae04d419743db885a149c29f432fa59604d42a5854d16d604d42a5854d16dd0b5e22d8ca0800312c4000419596b62c6c5bc836b169904d609a85d910e104d609a802506b617a42ec83db0cfa1c5472e4135988a04d4012835b0bb214ec0ca41358d0a19f437c841b02690656892884d1cb904d62ec91250d0a17842a5854d0cfa1bd42a286f90742065440093131cb9019616b8069048e023c09a870f189201941a3413585ae01a409a832f027201a416b8247011e31240328832865f033c9514135824e04d216bc2d7065e129209ccc25027230d2197c2d70e8a01a411b42d7883e01a60af8c4500d10a3e673832f1afd01a60af806884db0a3c4f283211535059631a841880f343d420c406982ca01a43858f8280d30594034876708fa3a4a034c2d700d2091c1368c4900f21b4c7fb8ede80f3091c29880790a490b5e12385310a460594034828d048e09b441b845305ad01e6034828d048e09b40b2831b106e01e409682d78b72002203cc16506360b5c41b8069019201e41469175048e09b4412852d0cb244ac004445382ca01a418d80c900f218d4229860f137514c6187812680d33fdc0b28247011e2ea40349377001201941d2447d9892209a1fac64f272d0a262f385ef0bbe14c20b2c24706260fd41868289016e2b240b2810d04820e6a144c3f5051211f462484a591ee201223ec24705120fd418688a485130fd412383130ece01ac186808f0252048c47b90c5019e430c1cd828907490fd60af8e93048e0c3409341a18e060682123c47d02be0fd447b84a5048d19561438804848f11f412344a59d6e201223ec65502be0fd403581e111ee0b441d280cf02490fd61fa815f1d250a9e15382a0883f1da46f6407980f204921fdd33721ed0fd60af81ee853b0a74899819a876b413c1da41efa2a62ea20f0c1e103de0c54093815f03ff039c10241ef83c20c541fa41e183c207fc47b8eb703dd0fd609383f483c3049c0f083f582be11fa0ffc1e1024e057c10240bb8c2218d493b80bb228107be093815f1009078618c91390a86049c0af8fbf03c207fc83c8f8f00be1fdc74988a103de0fd429686df0ec21ae439343f5883e0fec25241ff824e091a0f0c3190a86049c0af8e930c3644e40fb81ef113a07fc928806d08fa0fd40f0465582be454c11b40778c9e195403b4661813e4dc404e44198cc61064330474d87f61d320c4c013031103460688caf026e34f2455c6611153198c453c6330b79229606492a2914701ec03048a183ee039a44ec6350c6e149244cc6db0545225e0eb82e2816702cc0cd48918c324a52404c80916b1223e36684b12051223636686af0ade000437c424b8db6092a445cb710799221e6b8813d19b121fe43f8885828204fc65a487d90fa04e409f8d40910707447f1487f99b604f46b9487d9b7604cc6b9487b834621de07d8890892f1b348f384968f5b177c3d643cd8b06122a073cf8f01ce015c8e1434f879a0d3a43ac6cd01dd216e782836490a7379c42d8de88a5f37542978dd688a71c3c83f41ff83de07fc2f9403f892600fc22946758cf219fc24a44a5894a3e3a2e6c39522a611fe42985cc877711fc1dd404f8cea160c02747a1a07229120ccc54d0331168e2d187a090e70c1446240b382d202ca427d139109d1b9617e86e490bb16542cd8a1c81df3e3c073907901dd216e2978de49007200c4c4409985d60262427c1d10c36206c41085f2906b2a0c10b481f821a465a372c2eb060a28ea34ec2ab0d7a1a72033c6bd055608ec19286e500cd0cbe0978dc2800f18cc003409b865e026c9ab457d8c1615f203ec07d137120262768af68ff313b457a47f59b4a04dc66147f38bea265a25bc63700d23cdc25b407d80fa2bea1bdc01b06f5133625c84cc880b10a420243d9886a183c1ec47b985fa2a2a222c4c9088a3cc2316c2fd270d093e316824e8a171abc3dc424f823e0eac285824e8fdb1fb426d84ed13e5) (ReplayFast.packedGroup 6 0x36dc29b87ce8453013c01a8d6a809f013c05888f719ae479409e8d6a809f04f466b804f1d8507ee8dd8cd683b302fc29c8e3f03b247946b541d982a204f42c58d18835703dc6ec80351b6e03ac0a387d71c7e14642c990b683130fdc7e640f79892364a037c45d04e5013e0838d931a32013c71d853902a238fa027c05d0a52041c6c981151c7a04346b5811301ee02dc68c804f1c721f5c8dd83b900dd013e71e8d6b08ba0e3405680231c52364c01881951c22062402783b921761f5a0c4c63d04b2094c7158ecb03fa0622027c38d1c521d5c3ac87b5100e1f1c21181a1035e12b43208e410dba013a0cac0c5054a096c9ba41678a4a137a037c45d065d003e2718ae6800b00142d6898d0d62000c1c38f8d24920d44778800f081a15dc7e840538a12153a025ca3f05fe0b5a024c41101e2125a023c42d1d4901164a7803d8006397200dc049008e056a001c003009616b415c4003800610d42a2801b007a0034007803b00061b3c02585ad070e12c48de802d1a260a8c12492a3086a183c93882050f564c4a00dc04b23d210d400185b5082a1514258805701724c4c31a85e90089000e02585b30b6a16b421a85e90c1e02dc001886f00a610340318411020e1074245801b23820f4a029c04b0092000c98980b7086a138493840038d9e012c2d985b5000601361f9804924c5000e025864f016e1b3c2d985b50b1a10d42f491e9070e19fc340808f0dda1bbc23380e9009a018c116810703f6109c29e800306a601bc279914d10161b945f2819502ce137402989f282cf2aac5528aa706d62a72029c4dd261a2c4a026c03b007a1072025c4350c1e4d0c39683d907a6014c026800f06ca012c35891cc80a710d439683d923d24d0c0ec868d08ce1b3c05c860f0cb6179c2d381670d0208a411691db13b206ac0294229a68610d439683d901720764114840d1da61bf20b3c6f5099a1bda025c049009601340b341d9a68610d439683d90c1e0f4c2a284bb09720764025800f1a26059c00241d9a68610d42a284bb0972076439683d90c1e0f4c05c840d0372482c1b28015226922265a48f95162d1e1625880608adb1d842e881e08acb15b43c280bd0ac915b676d85390ada196a436cf5d10010b2e17682cb0fc5216635e82eb02362dd44e5454d80763e1a199c321111221620f0c33316d2078455489f510da267410e8335222a08bc2a6486d86662da40f08aa91fda48822a6c9f502be0c9c6e94333916229644368b6316a227d4199815f05fa11b42a6894f048d22c64368b6303c22aa488f846c90db21b45a8850f13ea48c4182830116ce29fc4ce486d96a2143c4fa8a5905fa48c23cdc02d04f11d3e239806083c327d40f08b630993088494c41e1a45607821d4c111036219c21d3c001204907860f08a5916ce0dce306930e842b01a487941e185ce1d3c1b98b6305ce08ec0f08b6721a20854418437384a60b041d3837311620e9c0f08b6900ce1d821b9c9f5074e07845b4832505ce08ec31788591ec6212c1d485c906e62d1a1d4d3170ec10dce30689090d5e001c37186cd03f22d8400086c30dea0dcc2d98b151c6610421d3cb671b563ed4418823b05ce0856759885913e9078610a876104a60b0436a89f525d22d8c0f08f3c842b4acc3ce873b042a2c5477d8f9509e62d1c5a88451024213241d491e915bd0856959879b0e1236ac8f48adf074e08545b1800716c24aac0e589f4842b4acc3cd8eef13ea024c10a479783960cb475d87971f3d1d3e4368b68858b3acc0908323058a1d3a3e1c2230f8522d653f822e91670ba496748b1862a1b8a457c69b0d7a2e921a8c6cf131a17c47c68351249122b61958ba482c30cac0b093a491432b6c26b8aec8a9f13bc56d409f9d361ce42a7885880eb3f9c03a809e913b01840da48979f4a10d498986b5057249c4331863323820e7400a85bd00b23b0242ec60d0e163e9478993130d6a1eac15c46bf8b2a0daa24dc6bf0935166e0a08cb68b1723dc66b435f8b160d7c512859b144d162e510885d143d0be6286850f168108c608d811d1585060611882f880571c3c15b82490d9e023c346802b0ce220042c5818087671bc43ba42318a1e14545c7412b8c6e0eca022c3870d9e1ba433187ad157616d437686f30aaa20040228337049200ac229905504620b84095831c80570924367808f056e00ac40082a28af741542bd4531964a14c42878b248cfb184433e488d93e64dec5a2461f8c3e20c2409c5090a1a2c421f6c63b1fc2441c1ba881308aa0fb23e6c7cd136501d603a85f28fe717d43e187f28e9708843a540bb8c6a02ec98d41798d6a1b640bc48718d7a4e22426c311229a186c0e8907722da0efc41bc05903724e8a413ca1504422eea298c5170a610fd605a8fa2804b00941fa4077804a01da05dc02501750a26012828880cb009403243bb804a0eea40fc025103d1f2601287c88e5700943954713804a1c4a213c025084d1666012859883f700940fd4563804a158a263c025098d09a60128268904b009449c4457804a115a2bdc0250af5200601291ac87cf00941f34737804a1cda370c0250dc11916012864483eb00940fa4339804a0ce2028c02500a10a0e0128282805b009401647e5804a24523d5c0250f551ebe01292f48e9b00947924729804a403a393c02523e90d06012834080db)) (q (ReplayFast.packedGroup 6 0x1fc0ac8b5b04222d1413dc6d303ae43e20acd21900e301fc038923f16b901c652b82fd00fe45344f9869d16b2056435d86c30d8a2d545a2824907aa2d6c37186af104a2d5c1f683e306ae48c403884f30a06145c0f08b13111e119c1b5863b06e2103a0acc9f314ae0bf434e8b590c5e01fc18490e3133608845ab80050dc62d6a03fc9f305ca01fc5ae82cb02b2295c34e8b5882b301fc5ae89f3059609ec0ac8b5716b6088419fc31104b10b2e03f8b5d13e60c3c1868b5b0eca266a13dc07f16ba27cc0ac8b5b0622266c0b081c7808a07820acc711000a0c7203fc07f03c2219c03f81e1038e09ec36982e513e60c444cd8069043a057c79e832716ae08bc45185fd0a5e05620e3c27b05ca27cc00082cb20a203547ca899b05522c4c10e81c725920c9c3bf42cb80fe11b213dc3350daa4c9c03fc27b00fd0aee3e6825884f748a4399889d16ad01fe5ac833505ca27cc03f827b16b501fe1088b450a3e43c428d8b1316ae01fc318822105762d5213dc9f3064e0b94187831114ae266c155821d067e1ea47778919209a2c4a108c21116ba119423f42118596084488a8aa70dba11941088399046609ec1768e5687331b547b89115162627cc553809305da34747d8906f01510b2e232847f16ba084488a8aa713e60bb436a81cf1ee23cf458982cb15ba181430f8e8e859711fc5ae9115154e27cc31a82cb2626086c94c42cb8dba01a2108c465042211fc5ae421193e61a6c5ab82cb154e41144f98327066a2d5c1108b13012608440e88fe7045e3452108c32704920cd436a822107320b8c3f188411072064410844818a52118e388846c87330b9417690f9154d08fe17f86a7065611fc1cc8b530902266c3038ea118aa20c45aa8e8507aa4e145ac8b1308c608fc9d8448186560bfc0028b590556434a23fc32b168a3ce4421884b0e723aa42408a57060a2d1479c88430e720cac1cc8b5308fe0f545ac8359115e266c9718b5688ff0cac5aa8f2910963aa4421873908fe295c240cea11336001449b8b5888ff0cac79488430e723a6c23f8b5906b2266c35b8aa705da046c417447f86563ca442387e9000a266c346858d0b5a247c5ab43d5800a266c3b289f2852712c4022937d25b22d5c15491f714ad001619586cf0e22116c52b86a705fe0e645a9846d000a2d5c2fc83d509fe145c1498b5525ba2c4a1ccc32b0e22154c1cc445b8656061c1828b5306561c441ccc46d073235544188e85270a3ce45898b45078f0dd428c8467078e124a0c3c29b030e15d42c6845b16a911c62e8922088cf14640db44638d421af440c41b786ea06da00ec0690041002e005801c8093002c024445f80161592220c00b0bdd015600580548853002c32e4421801649621f3c00b07cd0ef600583bc8473002c11c441d8016155a20ac00b0aa910460058510881b002c275440580161392200c00b23090fde00584bc87e7002c23843f18016118a1f6c00b08bd0f8e005844083af002c0eb435780160d5a1f0c00b08210f66005840c81fb002c1f840638016018a01dc8830ea5006e12482a28017006c005403986220b82006c66d101e247a005c00d001600e401d80fc87af188c32440d58d9240a200ec0d5003a048a1e6c5170a1a2f0a0dbd0371e4e06dc36b863b259a41b4248819908aa12cc20243c7a06e3c9c0db854d01e210a41f643a98b424a7a108ceef04210e5e1d6861d0be50e1e30e86988707140c26042c587560b121bdc83b20950b161768121058a0c8c418903d0fc61e7433484f486d71ad47d286130b4616ac3658fdf20f50d4e319885c85a70b945e08b2f065641d4421884b1d363aa41a28223136a0c4453f8abf256629ca148c12702be4c2a12cc22f006d08a623e88f70fba12320fdc5ff060a46020d0c2d30a4904be0af80648203023c364870d191a40ac15b82410d1a40942d9869708f60a8c1d484be81ff260401b40fd824a201207bc33d006d02b62008fcc815323dc23f4037806e3762048c397079a160c1bd404f89f229da01bc15f006e013c71e8101015235aa027cdd9015a14dc0488037009e364c14880fd235603da07ec037009e364c631848308ee19bc0478eb701ef35ac07f82871c5102b601b804f1b2602b46ec80351ad6040407f8e3d1c524634240853b050e08a48ef83d6815b013c6c983811bb100de6ec812f1c7a14ec71d85371c7e013c6c980f7090238e41f08383006e14a40fd8db7006a35ac011822923be02b41eb8287052a068407e8042845344b420341fb8232013c6c9812f1c7a03dc23b84830a6e318c04882910cde023c75b81331ad503de0978e3d0a6e013c07b8d9283b3299428a8a76825f013c6c9812f189235aa0d5c0bf1da504be22e849d009e364c0998db71bb20e040d585390a3204bc71d91df015906ae29e80bf009e45646c9412f809e364c1c08465020e033c29485391d06146471d91df07c6108407ec3b9078e07ea07bcc49009e364c1c08db71c7e35ac07e80f719ad03f60278d93070204bc6db40f791ee052c68c40a981ee013e6ec81d91c76013c05680a90b15013e29481d90452096471e853d009e35ac1a98e3b1b6e03f40d5836b021a02dc074858714fe0d8a07ec0fd1b6e03ac3eb8387078e162a1c3c42107be42d41b543539b6e0d4c1b5c13719ad0d4e2358e3901d6100c3eb42598452) (ReplayFast.packedGroup 6 0x45f4574831103a2186c0178aeb13be0ca4003803d15c240e4025d05115cd00f64258ea9001a2a340178aeb13be0ca400382210d6e28fc01e862d15cd00f60068a8d22fa4144574400d800e00bc575917d15d205cc03f800d007900be00380bd0096018401781e109464e52017c02f12322b540028335013500be05e804b1ed60354884802e81ab02f4573800715c61654025851d01c502f6003804b00c202f457480d50552058454680070c82277c110921f006e22d451f41618c8241443e18258817b001c02580610c8213a40f090ed13be088401b92af0e8602f42a2404b80960f7c27381e10a36001c00289df0a1a4e0a09ac51b0f65012e7ca8ad4805f2b9c0038ae30b2a038a003c0070daa277c5728327026a28fc88a8a8d23063d8c41e802f15d2012c9768ae6809708ec20886af15c2095c01ec959132500be173802f055635540bf8ae6800f001c57189df0c562b9457586c306520584574803d1e0e2a34425870f1d5205e451f804b04920d4449b8ae682f3001c4ef8aeb02c22ba401e8a8d0652090c0c381791325061e00389df15d60584571862b0d860ca45748f0710861ce401e8a8d0e1e2b94181835905ae0d4457341798d6e0c1416b416193be2bac194800715c605845738173151a3ca442287db02f228fc15590610ff6264c39e8ae082f32bac0b08173151a447c572416195ca1c2c4ef8aeb000e2b8c361862b0dc6058451f830f06262a340bc86cf204a00b43f741618dc60b943068161114207e4154882d04aa264c1888a8c82c30ca406385c9151a211c828877b1dde264c826924102c22b54570857303c105fe2088ae0800f2b9409a89df030e2bac0038ae70d7a05fc51f9255108a1f6c9bf858d000e2b9c35e903703262b520c3c17f21e21b5c00382471e7905fe51f800715ce05fc57586d1030e18440db8ae1266a168457492f1236e15c415582ff0b423dac995909903e2390a0dbc17f15d6001c5738adb0d8228fc4ef9115151a1c2411d91830f3221ac2288004830f05fc5758a3f1326061c570800715ce0aac4ef83271129061e2d0860b07524bc489b928c82ff28fc56d800715ce145438c413595ca04d41b98ae8826b1374002409b93be1c845464007800e2ba402281ce801b1884006407f864a163404d8ae30d86189c09a8ae50b1e3c24570884b1d5222cc4c9829b00fd04d604d8ae30c4e1b0c0b98179026a2ba4371817f13260c4c03f417f82e605e4570817f0b1a0c94367868d05de28fa09ac32505da0b5a04dc173026a2b8404d8ae5000e072204dc13515c217dc04d818715d1026e09a8ae10bee16344ef81730d5e026c3468a3e81370884310817305ce08ec90f8255069e0ccc04d82a90d8a0fa4279937d114206dc56a41358b1a0c940bc8ae503ce2ba47d491b70b12277c0c881350f023bbc74d87a9230622cc51f829b1325079e0bc8ae50bf2061a0b9cae70d7a277c0b9925483932ba42ff81878616277a0bfc08f147e05fc357806715cd05fe0478a3f02f22b8457485ff05ee277a0bcc00502f21374574417982f22b8c1928f2902e7210c74d82eb25ca277a03fca3f04760bc42e7403da7360012017c3230686079c3d24005839205640028071063600bc5ae803d16ae056403f8b5a805f05645ad803d16ae01c45538621005e20c4742852b064a08fc4cd848914ae116c5ac402f82b22d6c01e8b57000a0b940388aa70c421f8c8ea8d55005e295c5a9852b064a061c4cd403d82b22d6c0b98b5d21e22d14108803d16b105ce0228b59000a0b940388aa70d7a046c5ba89f282b305645ac81c902e601145ab417382b22d648f48add02fe2d740028071154e17ec0b941c980e20a44553417f82b22d643be8071154e049c985417393360c4c2854159800a056452b8313133601c455389f3043a4a620acc00505ca01c4553809585560c8c04a92b2800b00145ad81590d3e266a0acc00516b610bc5ac815926aa2d5a0acc00516b6056430c8add044601c455381c905d21c5c5a982ad04c2192c0b98a570f52175415492a882b300145ad871716a615bc38e8b59011e098452b400580e22a9c231800502b2266c0bf8b5d0e8e27ca0bfc60700e22a9c0e482ed0e1243c448c8b4513e62c4c108821d0c62024c8268b5906661e0400186730eee3a441e08adc82b300143088071154e0bb40bf8b5d064a08fc52b824102b2171c2e185ff21662d4c2d48fae82ff00142318071154e0bb431a8919096a27cc9818b1282b301c455382ed041a27ca002c071154e0bb45ab815902fe2d7419288af000a2d620bfc15916ae01fe4f986250bf201c45538321044201fc81787811022295c09a86470322163414d929f16a648dc5aa415996ae266c04fc22304b101fe176809e80e301c40bf8a7f13e6056403f817f0dc62d5c110825882ff27cc5ad817f133607ec3b28b5c83f7445415d417f80e201fc93f826702fe1adc5a98b5b060a05646aa883d1d5207ec5ae86c906820d5c32c86350cf907ee03886b716a62d6c2ff807f24fe099c0b986a3060a355441c8acb0aba16344188e851fca0c7c0ac808f13e611b4149888c82b301c44f98b5902b22d7435e925510861ce41658b5b0eca07ec2e5899a85972d640ac8b5d0d7a27cc92a88470ef601c4047807f0596266c3048f9915b90b2e53f807082b32d640388243011e)))) (q (q (q (ReplayFast.packedGroup 6 0x8e41f9853c81bb04747b740a382224892050c11d02362af2037c6cd00021be2028c6870e09010602c81de80674a24367881e804f37b401380a11902068c68e80a70146029472a8cdb1c5600cc29c804100a23ccc11540518ac601440f583d0808319443f283cb0b3100ce0d181f12609009e6f6819703f6395c0f88d97008211a42358e530066009c6f681f91ae6100c30081f4806707ec72b81f11b2e11ac729846908ca0e341c48188804f010423281fb03e211a46f68d1d1cae365c2358e53041a07e46b980f9004600cc640806f1c86065470a81431b7621fc8dd91db043e0ee430e81ed006e0ffc76a81ad1f9a2a4c728931d004e0d2491c406f83f2106c43f404183f6395c0f88d9703f235cc06280f9008203b4037819d041a12a43ea875501ba094c6f681130515068e0fc88f710fd01be02081fb1cae07c46cb81f91ae603e4011803300dd03b602081f11b2e07e46b980c50046390c43b81fb1cae07c46cb81f91ae603e40d18be5095211243e9404183f6395c0f88d9703f235cc06280f900820e341c4838f038a39547288e5b046e015472180ed0ebe1d743c987550422231c31e84a7056108463de887e8313062472a420d83f6395c0fc845d1ae507ee6f681fb03e2365c29b8e59260a051c8968dba83f7057c6f641f983f6336c0fc81371b7507ee0fc8dbb03e2365c47b81431a3907e601a8dec8313062472841f590ca36ea0f8c1f11bda033e01a80cf20d221fa0f8cc4910f906a608388788347390c0d481a31c2906be62482048347390c64081a3035a06bc7108e2b1cb6471c0fa41c5870a0e24729834d1ca102e6624802d092900964348619010a0ec400a80b903ee3f8c36f802510b60f4a080c08f038a04020edc0930442188c20b83d70a02203c73587b71df24b220e7c3050f71000e21a800311524c4a0acd07922ae151200fc4d702b2154c0e7801f1566076c5c381f1001a2e020f8c70b084e27fc3908b1c83b7073c5598a6305e617fc11d86ab02423fa20e7c0470cc9071e26d84d715d50686284879e82b3135c0e7407f84c22ef2023d219005f01fc01780471702297487281590e32085a0acc15923d2073a023c047129e012c40b894f02b23efc9aa84db000e217444b8435057248349388409010906169a08541198e0bec0c240f182b6017c0788a4e808f011c2878158808f00bc0ac811d008e1b8c82881c709b62bac001815f034236b47fb8e61064e27fa0e3c4f9038d011e017815903b613e4286850903c22c740238b4e83b74d545c28a630622269c26d8aeb00963e941a986b516f62dcc4ff85910ef100be0ac81db23d2136c01741db80fe056491f8fbf0622076c88a8b6d1342151c301891913f20a7c58b41e7a50a498a0edc1e109f2012a0ecc1d122da453441b818c80ff205c03f41cf89b6001a09ac1350f0a06d203fc64100fd072628781d8836f2b340e48a9900062b1c0db8ac083932b042698ab0836f132c55841938b5a17620c3c6d3025e3cf2023c60d269235640e08fbf008e119c8a2410993aa135c4eb400f8bd60554663400d8e920ee400784f314fe47a4084800d030e064a006cef5065600349ce88431d3612ac26b8abe801f003c789418789ae0032007c31114fe049c8f483b90212003c0c3938103274c4442c8a34830f0b4c08e82f91b890426007810914fe1d245518a3d15860bf44ed855104be1a3c4e7417f827e0eda084c11b0582049c1608337064636fa074c251046d031e19b85511be9003e00780c701d20c440e8824905c2057c8288a7f0e2e4534854808111ee0494067824707d503a600780c7066e03562a88fd8818f3c4c38583111122049c30d83ad0106115c31d8081010a109453f91e90c823efc2db817b01d2218a007ca7f109a003c06386af22ba3b4c19b826d1be9031e007870b018e23dc19b817f21763b4c3c5810901a905fe47b8057016e457436780d502f31c8c95140d58f1611f48bb8282818f003c774833704da049c3ad400f92b2031c2948a7f02f2186c38d8311001e091c0af812701aa2284359837920f2061206ac52900f6137a063c179018e188430d8a7f14860bf40af93111bda1d8418881f902fe2a42063c179018e29fc30d80070656449477a81871462135c06a41878c360c440e8873d0f41031e42682fd02f21884988861b018e449454b40c78fbe031c450888f15ed05fe06388a082f325645868a7f14920bf415581790622025454d417994fe292417e8e4282e70a142ea41618ffe3bd2071c64104420d7a06ac45910b102f622c8abc813f092435482a302d20d5a04dc6db04d101fe3a5825880870014093811d1b7100360038619001a0784021808f0e3a001427b80690981012e12384c0808707841238382807b19040ed809e801b18840038677001a3bd403f87491346088c025400d90e2001c78982e50c42010c3a4803d0019010e0038fbf0cee14a403f8a33113e226c52d8325200609747a68245044e0894157838d0086093c002407f800e0cac9888aaf05ce27ec12a91830d862d2c7b18b772032212c58c939f0009012e17e832b21c60d141c58b4b0f462ddc80c8e8520ea2c6201ec619223a0884195848910963aa43d389c8801b268c35e90e2800f001c4ef82210c8209640068a8d005e2bac4ef832922fa2ba4003803d0912012a01ec00d151a) (ReplayFast.packedGroup 6 0x1143678e5d0d5e1df4217850b008e3efc0e186f505ca21342c685590fda135c9188af4821f498c0af8041057e056c05f80450d9e49ac20080e1021e049c78d923302da05d41ee819d0d5e1bbc0b0419d82be0f740708169024e0b4417280450dea15ec2c6851b033a0c740238561038615643f9832b1ac506761ee90511cb905d609486cf06c20d9444086830d620c7439183e682db043c0af8041057e056c05f86cf0a7a05a600086f1034d05861e4876f000e13bc584410f808249ac200810e827721cc013410f81c221fa07bc2631e360d92071c2030ea204ec013403f83a248d495b803e8167204c002403f8e1e074400d91bb2476057c05b815b022a03dc20d926b008218748ac82d911ee01ac01f82a311321b640928019070e269431f84350a7900fe38791a500d602cc0b482971daa00fc29880e281ef0f4429e4079842e075477a40559d920dbc10b4053971e13745ce401b80aa006c95b81d11ed2190c410881b2206080403c805301ee043c0f1840b01c602c431483d8821f006c02a80f700a6074410091030c863da495b80790a820fdc0dd80e281ef014c0e882012206190c7b492b70036015403c8821103603dc701405383a20804881819d0c863da495b801b00aa01e4410881b00a6107c07bc1e32362102a029c4b109f6014c97780f703c61dba07bc5410f1e18a41fb407980f203d4258853080f301e4071c027006e0cf472640798e1e05b437590c70de2191416e82e10cde0c7c08c844b00f210fc258905480f30dbc11a8af515b240342228b0a80ab01540e89103040201e40b682e10fe20e5203cc78f00ab057c29e801b00aa1bf40d5805500361bf400d92b703a23da43219103040205b416e82870a7e10fc198817680ab006c95b81d11ed2190c410881b220608040de83a10b761b2c02a8079087e373c1ba817680f3006c8818201037a0e840e88f690b761b2c29f805580aa1be48a682f48037006c07b80268037043c071834703a2006c34482dd053236543c78e4d23ca02c40a88d1a80a701e40298afa81c70804881827f03a2006c95b8f691036038c0de85b7273217040ba86d724d607e2071d2b703a23da401b80270036043c88181f5067a393436d86d901c6060200dc10f0402440c0b081fb04fe3adc00d41fb82c2043c0e88643033a49fc121870f0f3626ec01a853e82c3043c0e88f69033a206c8818201068e09fc10c85b703fe1c940fd816083ff07d401341fb85fe009a0fcc53f02ed043e087887e82c3058441a41f5806e0cf472741ef8b360eda0e0c4710ec1069e09390550d51068e1ee876f114201e4284851315f63dc456b40ff809a03fa0c7c06f03de3a4a095c0031f7e4bf41e78127015d03fe6bf813d0266339c8ed8dc2815f0a3c22e8cb5026e350203cc5151141013622e87be807b013401e8b92809b0c14026818100f2199c3f1883d1d524b0c5004079972a01340c088ad172a18842fc80af156a1a9c35181a317161adc0fa404d89e61acc298842d0a8218dc5ca832b008249ac0268b8b0ae601e42ef8b90809b0c142988d55107a3aa41a2821b1c6a13c4450403d972a14c435984f3007a06049a4860d043601345c886bd01fe0b9417e871d011e068a07fd0e30c5e2802026d349085a18dc306865b03821c2c89186e30d5e1b3c603857b10da04ac026872b091900f60c781a7007a205c285403d807a03fa0d3c18f23d222845ca8a7f034e03fc2fd8ab4831f2e545c886bd031e29fc0fad38901fd063e5ca9311034503fe07f850f0a2a26a207fc9b90a1226b2041c3ad103a020c1f0400d801a0c52073c22f01fd02963088df3062e149a017c02f014a3a4a012c18f241a0092052c02f00de1d24073402f8c321c6c3a487150cf201bc7df82d1005e4ddc8ec9269112e016c02c805722ba0b240fa8541098611e48c68f1b06ca49c42c2402f80de07ba001c1c3000e186438d806f005e0c54037802f024e000c75b915700871294749400380de070c00391e9000a13442b6802f023a049c30c871b1f7e1d9c6a0804124d64a2409e8043197e23dc0fb81fd080233fc00180371b62041c05285c104b636246e38a5d1dea167407d41f58a8a07c62b6824709bd07b603785cd00de494c0ff40e781ce1d9a044cfbf129e183404441eb80de3e3a044d21524e6022c98d866300b60164453406f811e488c33b830f0e2a1834044806f152a136c55e406f83d601bc91182e50fbd01be0f5808f0e2a183453f8677011201bc26d899680df07ac044806f011e1c54306922305ca19dc0f684db123217d44f1837715b107b626d8b0a83d7022404787150c1a19dc0e2caf509da0012044c089038713b426d8004811319dc53f87c3011e1c543069223061e049c01b85b910d2498c749406f811e1c542eb922300de071436a80690e5d01be120808f0cee29fc9118fbf0e161b3c15b868d204a00b403781c30ce2062c76c8013002e0a8c04491131751071691181c5061e0cda0e2d223061e049c0af9223038a01a411441c594fe3efc38586cf0389077e5dd81c989de00120e2d025005a1a4a04ec09d0c6e1a1207cc11301f10256173809483471c7c0e441958a1a0b1207dc0fb032902ee38680ba80a319fc0284187a1e2061a0cec70f109d065e384855e80f3064c03c410f821e09ba0c4c47b06cd03e608a938a81db)) (q (ReplayFast.packedGroup 6 0x7b457d8a410e322bdc4a78af50f860c540b68036805f007c29c806f23d23c4c017831480ff01fc4dc401f8112001400680f90112003440b806f013e001400f8015802a00ba00fc06f242a00545d4400d80de3efc082801f001a070c57d8af726222902006c00d1e25007e002801f14e202f410b408980de3efc21a842d000a4bf4044853b013e43dc21d804109b219d42988e6e811343dc33f8679086a03b407f808880cf2bec5208a8f00ce2bda044c70b017202245d440ff885a205c09383371f3a11f2076c53f129e10b4298934502220612057c5410a7a21bc396811501d901560838054807b1454287803c802b001c08a915724d6205c7df80ff06ca005478d91b9015d03e6357894f1f7e01bc0ba8033000e03e408a870082eb01bc357894f0e1e3efc37091e90d5a4d820b9c1271b5a140c27c8ac2827b04f41308abe82db0c440f3831124e6063a0b5c3cd1662143c5a140219c0600844154167a42215120b1c32d06da024c690416187020a9a0aed26b008216fa09ec32321f5048e70181531b21045e294815f02c50416037850a81bf135458b40c394a62cfc4f792e9154103061558a7480bb413c02e88c880db46e48388013200e01b204fd07922ae14fa03bc4770135018e02f806300ee151404f406380c60b34121805f0f5a0b84770866310de023c387917504f246f423d83bb04ea023c3878703024611547d89069018501de02f80630486198c38790250dce1bcc3cd406380c60304121805f0e1e01dc17085e70a9615f40b5827104ed01de03180c10e1e032414682cf00ee0492060c0630486058404780c122ea0b8499e840d1051030602f852d0a8a447c0e04063a22a090c13e827900c60b7c93f813d0ca9018e121827d02c2017c04780631fca3b8411685e702d6016c2be90f50362103492e854502ed018e02f80630a8a409404fc52d0ad9018e121827900c61c3c04791ff08f60a1c1f54063848609e4047870f20aa1c0a02fc2430e1e045c02f91150182018c32886570e26027c77082e101be09e414383db0a460faa06fc0c90585018e060911500be045c3c7806302ed030605f8ed300520d1a05ac70f016a0272031c43d0876048a02fc243011e09ec02f8431087a02fc06f811702ce15b202fc24300be037c08b870f0db60ce420280631ee615b42158166813f090c06081612679017e047840d00ae017c121808f0e1e3b84170810502ba048c36d8173068e027c0d887450dbe3da49958ed882bb090c02f8057030204167708287020a0d1a06fc15d057a0d1c06f824304ee05b4167815d057a0d1c06f870f0c9a141a0b6c05d0e1e0b3c329864d0b5a062c161877082bb045c0ae85b525b105760ae8fad0d9a1c3c374415d82ba40ac202811702da02fc0bb416d822e105496c415d880a0574031842b0a4105762188520822f05747d6824302ba09e408b827d037610720aec11102da1074121815d00b204440ba839f02461e3a0c0c123113105d60b083bc82db1b3c387802c82c306fc2d2413d8372420a091c2b3056a018a07bc31b10a2009a054c0a9100901e662487668067044c01940078066498c935804102b610040418f8f01ca03dc003401f977a007c5e94007817e49ac4408fbf03860b2400383c900f2291c155888681ef0394041815b017e49ac020926310de198c3d682651f7e16f2072cf8f24d60104200803324c6221c071803710fe0f9419d87ba81c7038c09b81331969038e6a0813d197d032e0a5814719e5015636d908d0541005e0ad80bf24d60104200815f002e14dc02a888103d6070c00380af24d6056c05f80410802057c00b8055110214dc0f58fbf06d2070c0038127102e03fa02ac15f002e146c9358041080200cc7c78055076a049a02ad03f02d9005e02080331fba015407b8eb701ca032c00b835a80ab0104935815b017e498c0418fdd02ca16fc20080331f1e015409186ff01c63fdc8664123842e048c0b080db055635c20b0c0050a121434444412394e214242868a691f2a294207bc04124d6056c05f926301063f740b285bf08020f2407b88810386001c26b8af481ef49ac04180410802057c01984c326d6048c43f82c70631020e0ad926b008210040af803301ee1b243be8f8f010614dc397813b91263972091c3c50026005c345812302d9020e0af877d017e15e437e86b10276146c04181b5024d04ee8158fdd1ead03de0ad80bf016249ac020840102be00cc93186cf01ee1c2c35791e9111e207c37c87370a6e43dc217850b03861dd482887f305a2058439840f79f1e498c0ba804102b649ac2008e5d0d9e02fc07b81290d6218543919233084103de05f804124d603dc919818d0f1a0c7409d417582b602fc058926b0082100401986cf02be49ac04187070a7a12c4298824d0345020e0b682490e1e1b3c0af926b0a6e479c2f880831cba1d4c40e885e810717743d88e5c8067020c087815b017e02c4935804108020afc9318175006621d4385870f0bc617b438685430dca102c2988c7882eb057c383816102da49ec38380450a7a0d2c25886ff030105863be842f224a14f45b280010a61020e0af810f02b602fc935804108020afc9318f8f02c22204041816d86321b94068408387ba1d4c4408249207e0b8418e8083103a18743c68527075e1ec42b590bd107d05860af853709e6) (ReplayFast.packedGroup 6 0xc372418380063dda0c0c003104d05e600185e082ef000c0e74175800613ea0b9c00310e505b600181e882b3000c2cf415780060e6a09ec00316f904ee0018596826f000c9b6413580060d8a099c0031e4104ae0018e5c823f000c18d411780062852088c0031451041600189d08207000c50340ff80062a8207dc003164503e60018a5281ef000c56740f580062eaa079c003177d03c60018ac081df000c5c940ed80062eda073c00313f903960018ac681bb000c51640db80062cda06cc003143503560018b3a819f000c51740cd80062e72062c003167902f60018a2a8177000c56640b980062cc2053c003178502860018bda813f000c53a409b80062ec204cc00316fd02560018b788113000c5a6407f8006298203ec003156101ee0018b1a80df000c18c406b840a05e41ca4067850e46ac4194065800611b202fc00310a1014600182e9136d013e0278f950a363f74369853d017e03c2027c00326d6023409d404b80060c72023c003040d00d626e81c880633e7483785448043481c8ef85448017146c28c8529004200c402385390a6e012c067804b008e009c8ef84db09ae04fc00580351109002e78d92330252119403591db0e8a02dc0058d7f1afa34e46768ed30df60e3419780a71ae212a46bd87d9090a1ed415284231abe0bd40f982028097011c78d8ff7009601ac23a80b71da6092a025c0471fee137426b80350f76000c1958b86808f00e40138ff7008e1a545d485050749011e85a8475074900e617280388063000c28c80311662008427981190a362f0c195907510921d8c0ab8093142900e63b48745046d00c6010812709de01c2017c15900471dac04780cc8043008428c846500463a4c071810d005e014404d8f8e804714a485a8031100a14e429b80b70f823b4c01c8dc31b72362467f838d014e31a408180b710fa3504011845d018a09cc07d887b035a36c46d9803703fa276201cc13318d234e40a18cec804301e429c802100f100be615813717e900860018107090e49ac02080e5080239743e5809a803f000c07b401581ce000e0378003005e009407c80468007000c0af8039048e005410b80210ec1005600a8039005e007a01cc00302be000c01c804b0dba0194879403980961b74001856d00961b7401c80670a06000c0278231208d013e02580890072005436e8067009e01ec001804b0dba022401c807f0602019c07a83df012a1c2c0478243061e017c42983bb09f201f203fc089005e26e4265807e80fb00e403d802f166612dc11e807c812b00e402586dd00061acc033407d805e01f4664408980063a54025407f805e269a03dc04b0dba000c097404b8006253c3b0807b0096023c306911f0e3a01a403f8ad11782047c0af81270ee501fe001894f0c1a012c04782150e3901ee4a7807a80cf000c033407b80061d84281815f00cf0194701404b8006253c3b0804b1056061c03d404b8006253c025402f92b200ba01cc00302bd00be017800314fe091c01c8ef50ec20bf40af80671bd201ee27e84f91721019e001815f00720c4409380dd1b5d00e653f80150006057c017856d093e299a017c02f0d023dd2017c02f12b2000c53f82470306000c53f8959048e00bc885818702be0c447fb81f100f602846d7402f805e115401c870b00cd00e653f8003005e11542b682470db603cc07780d9024e138c023402f805e00e419b802f0072000c06a40678d5e1b34337403983a200e2017c61b024e48cc85c8125062201ac0e9820903720efa00fc22f100600da00ac6dd000615b4001815f0dba094c12380150556378c8ad915d1f6e1b5408b8f3d1dda111a00ac00304a61b740af82ab1bc6007c7db8ee9002a001200fc00302be007c27c802f008d007e04a8003003e057c36e8253048e08c40b9404d86461a42017c6dd04a6091c06d81cd1a9e41e46ff401f8a061c6200ac0db039a3532006cde3050e021a001c00d002a1834878863510ba02ec037894f038643dc9aa83fb0006228433c8ff71e7a007c57b8a410942036c155802f0fea3ba45d4401580de0052017d157006614dc6b74015803e005401791e9038900be00a801f14e2085c04a804d1579005603f8fbf001a019c53f8127005e005428d8061011215148ab800724f21fdc0bd40898a720ff403c8804802b3efc006806700fe29fc093801f000a00bc7ee809f0b6e1d9c0039279022a05ec095801480ff019c037802480cf007c026c817057500be00681350209009618a8099004d0036006801f89ae000a00ac04d08c239b2006c06f00ce00347df8089003e001400a8bb300fe29da00ac0bd004e0c5400a832b004a12243fc4025908e212c5658ea90f4e29bc53892a71481007e00680bd0112019c00f8fbf000a009401780b9004d00963858024817b0c0417e898481731af430682e5017a02e433d9061141902f617289850612272a05cc0b90d3a25f205cc2ab0d7a418486b90330b1a196c3198a0e8113019c0068fbf0e163bd44da8baf01122024012cf13112e009415c4089860e085c09e8223067e009a033c00501f20412017c4ed15f5003630d91250c36205c00f8fbf005e3c4c00682b910ba0d4c0fb833724e2198c1ce88ab232a0104004402f902e29fc017401f80de007c30d8817224a003421a802f8386019a00fc01f0a7213cc037802f0386))) (q (q (ReplayFast.packedGroup 6 0x104048806501620e4c83780970026004403982e1009600c436782a322e60f1c1f8861d007a030a048c98b012102760ba803d0281024600c8091190630a40a48145180606a460e4091803202440a6814b028e30540d48bfe81230064613815302aa303c0d48bf68033311c032853f00ca024423e8789014601bc04e809108fa1e2414a8299014601bc032868b0a820e7c08592652426006434b9191025626942988e028147042c05140af821601bc051c08f00ee0a64400409d896200c405040918cd623dc5d44081820e056c05b8381033901c60fd80d31b1901662678df080730b4416a830d031a00c40e8870f016a23dc05f85e5013a47fc02c819301d6077a018c03101920c7c091803900e20b44040809102d6143c28b8b2f26022932048c03902460324018807105a207b470180e123c502161688026810305dc01340718062048c01c81ed010202140038107034601c40b54085824600c40f68039010201e43c4408191ee41bc3308dca80ff2ea475b81a6807f07ac01f403180ca03240918039012213cc28c80af0256187421292930102246c18f807f006200dc0f580850a8a028c11b407f8c3a1094949807f014e05dc067802703ee04fa03fc71900fe0c14457407f82ce135c03f40c3838e029a057c1d10e1e06b4095409180ca07443878091015e073a048c0650122109409540918192092401c870f03ca4a2400381eb00ae041c01f8ff703fe05740e986d90c76030c30b82a30d0a024420341ff86de1ae40a384c483cb1504032401b85a223dc00d40c983ca09240e882e303fe0e9447b906701922ea20ffc24903a20b8c01c8eb708ea2ea20f2c03925120104003810724be0a720b3c09f262203ca0a0c4dd014d02fe0e8870f039e02fa09fc037044206aa057c163015d00e61868039027e159c931810d068d04fe18680390082057c93586b7007e14e409f818d03c904fe013804124d6059c09f814103fe31a43a84039861a009c01c927e83ff080c09241fd8746208a007c00f1be907ee069815519dd07e6083800683eb052c0a88d8683e339840a48d3083df045400341ed8a4a002c29340a182e60282080c47304650266080809880a7190402940158c8200520d9c641036507ae320927883d3190415d415d8c8205720f2c8ab013102be057809880c7018c04c40b5816a026204ec09d01310296052809883bf4c7c04c4193832602620ebc45f013101160228098830319040c0416582ca02620eac4190131074e32087f6839f131c04c41c5885202620e1d33b013107069288098837f48a404c41bd8ae60262096c12d013106ee3f280988373104404c41b7a1e202620dad1ed013106c68158098835b1c9c04c41ab9be602620d0cc8d0131066679e8098832318dc04c418f8c6a02620c6c611013105c621c809882df10d404c41678c8217020b1c42d0131058621e8098829f10cc04c41258cc6026206fc125029e143c08b850f000a1a9428785f909e6145c4f580c301be283a0a7c123142e033e06784d513fd0496091803d142e143c2848a088247066c0324113866a092409e410f882e14041f740eba466063206fc30518a9034e0a98198807b1c7c01e40cd8226043a062c709093500360068fb107d60a1c6f140bb85d64c3202ac00b0962015429f401ba3fe006a055ce611a62053c6cf4099831e135c26e8098811b057c29d8115015602342b3926b00821004410881d02550236055808d061a00ca046c08d0de20adc069408d815604540209097057e0c34046812701c502ae062801f015606ec08a82bf04d6057c29d815b24d602dc3878241011e130c36d80cd07d902ae0af8115015612c425786db01760a04142801f0e1e05c4394804107264a24200808f068211340eb83e305a2215409540bb8156007c0af86db095e12c429d81150e1e09249448ec30176023c066c723024a215c09540ab8156031615b803281070fe48374049902a222c02440558066015404140bd824637d205dc441027901c627784dd00e102b618280268143012c013405d848231a44198c6902ad014e0e8861702de3bfc9214031844200c200ec529003900c687080dc802f4c9402980171ed61ff4430805d171e2ed41b6921d219a0284837853902c200c2050cdf706fa059a02ec053002e21845964053802e3dac3fe886100ba1b54056805301be0312029c05309ba0282056c4dd0179014e02980930d8e0db42bf81e5032203ac1ae405d90c21ff47b5801700ba037c43087fd1ed6005c02e83ab015a042450281a10fce1cec7b1837a815b21843fe8f6b002e017404980ad09aa2ab2056c32d024234947d88dbe80bb031406680bd014202ec1d5865f1f360682018c5d7157a28445968031065a024c05683ff1a46347c1e18af480632af45c78a11165a058c5da40178ffa01844308031002e174c1d281270ffa1cfc36a8f6b00ba0b1a00bc7fd00c2058436a886100621c3409387410e6e041c047801682c31b547b587fd24be09240b0903e834f1e2416881ee830b009c01c91db10fd02fe7f38fb105c501be0c2806f004d029e0e480a680b7479405b80bf00b6043475a84c30d9e00bc3e5812a834737146cf81431a61067662480e28333054468340c3878e0662001c0030185030600180c082d7000c0b540538006014a0c7c00303bd061e00181b6830b) (ReplayFast.packedGroup 6 0x15440018dbe800b1c3c3868551066e309c6368003860a05e2000c02d001a00040018031005a00240028081066e15443a081dd088500b600180198062049a004c0030062057c034801880070144001815f00121e54019806f024e090415b802d009900ce0018051222e002602880030092092400886cf05a221040af80390022057c10780bd03661cfc0044003806e000c29b902500661b3c0fc806f04921bf437c86b10546066c935804103da01140be85810e9a04aa001c03700a2004400182d107020c340198774806f0144367803700860044168853f231205a43ba4043806e0924186805100a604f4021854520aa46241d9845280a700dc168800c806f01bc0019025006e031a028c3a700de0194005801105a2015201cc039041d00b6367802d2049013e03b9188809b055c6e54047835e02a201bc51b00c2008a012c0431fee14d40128127204a14e4021803704a20b6c14440258a7208dc29c80270ed2009417d4043a40e14e40218c490749010e00b800b00860bec2128526808714e45d440379fee08da01ac23722ea1512012c437083e229401891d8804304ac03780310042048c0f682db05a23c6c919870f072e109448d86830e8a009490481f300a60d92012d1fb240607f40f780cd0df9008603782db05a21c3c01181ed035a00840b98031031a06f40ec4021810a01ba00ec0ab0eda34940a88d98800b002c001c127002100060008005003a008c48c8002803b00140118123123200d407f81090442024c01b8eeb03d63432002c001003a001436a80ad00d23bb2002c01d000201ac002812301e100160798005039a0b0408d802104263e5411980d71b85008604f80c100990076000801d0086023c0108025009e02e407980050a02084c0e680510232045c04980470202156a023c093091e1484243804680a31b54001818f0e1a03cc00281cd01720b0408b809320fa01440c680750f5e33d48008cfc809f0094010801d0996017c03d404982be0062021c01d058201ba012c48100410076010848100390086000856c803b00042b68001003a063c010812f0931008607884cb00f900760918025024602b400e804e800300840004019824e0062012c0e501fe04240ed85c50b86171c110809325921e1c08740018d92010c0dc81b109e6068418f8023013206fc290805900e204cc0c7870d004a063403a807300f202e408b809f0136024c0e5863105ce082c3cb8d0d0826009c10d900503ae04ec00081c3038207143408171029e012203cc02302b2132c390807a80e7036c07a872101b101c6011848103c213540ac8a6d06aa2e8a02cc18700461204027c4dd1571010e01081bf21da02640374021824601bc09382b7042600443a791e6801b01e4021400380b2048c0068061006a013c090802100e201ec07d84a11b86035c109800280e33f7427986390da2017c95a87e108de01ca02fc72101cd0086006804f006a0164038802101121afc04a4021801a00d402f804f02420164038850d00421284039c7210205008609180611cfa370c948802106fe34bc73b8093026d01c60908061024601ec06a80fb089e15242ca86c70942065c6e180f901ae084a02fc06b009f00d405c8059000a003407787c501da18e436a851308de1e0c0c0819f022d003602c870d001a0484038801726d6013c28d853f063e18e402f849d014605b403985f91f9e065426a8a4a80e70484041808700f6035403980f8810f143480b408381ce04440828073889e0312038c00d00d713442b6400d800a01640e480b9001a073407a8501082e0c8c08b81810a66072c3f5900a801b1c3400b804f0a3614fc02f800d0146030202fc3eb1f62021a02cc05f0ec213a402c405f8246017c55f8127002213cc28e8b2f0176284a02fc4dd00b10136173804c80b3037409184c901ed008e0db818f0e1a066c36a807300b214e4011806b0836017a011c70d031e066c36a807300b2008c037405f8a72049c0358567014a047c02f80d080d701bc120880d04f2047c2d781c080b3049c02c806f011e14d40168ba900d6047c0c181c080b315140b0816f03763a4a023ce011b3a370c83781431a5d00f6038805880230064020926b008e025c0a3814b0122019404180110196136429e84b100ee0272008c0830022025c023801900ca01049358147029600f4030853d09b233ca008c083014e004400c804124d6011c04b81470296024403280b124c60694057853d007a01dc67940b1820e33ca057cfdd02c9029e0228064802301940228047012e051c0a58019013a06a4008409d80de00c4025817303f233c201ec03d023a029a04bc0650032025c04e8107034a127429e409d8346006447b81dd0e0d025e04b8019008249ac04880651cfa078c04683d9096203f4058809d0dce1bb439b81a2813b0dbc0da40979cfa006408a815b0162011c04881f1034602bc62480a30062012c0984047808e3712041c01903ba23dc0714047803249ac0208047020e10040ce40738daa0662023c047003202c40ad811500ca1f4447b809d092604ac04187350721011e0398091003201940958035012e013c2d880b3008e144c09a40978482023c0ba816b084a062429e407380de00440398031012e05446c440978032019402281eb01be088467b4073809605cc0fa8cfa802301bc12481130032)) (q (ReplayFast.packedGroup 4 0x4400580050002151425d800900de047c09c87c880131b3c000870f0dd20814015804a800f004400280010a6e4094025806f000e05cc1248057021a0344170803b0115001600480030022003429c8005001e0434931926b0082008c0f681910356075436c85db005d003e0018011001a14e4020800103ce038c83891b9016e004c769805d101a1c3c036818b24e215a40bd8124801b000c006400580020282001c003001e0b440048005000200542a0806324d23ef403f40158006003c1688005049204a400a853d03de0234419879b0db6016a00ac003001e000416880290309003e00480052466000c0078041002a005c0b191df0039005e29e808d053900569358041025207e426c804f0a79003e000854102c649a41fa800f189200f2002c0050013000400a84dd03d10016001819b03da04b40954003803e00060018019000a000c00081270012005c01f8044802f00240018005024e000491d8537204a0082004c003000a0004004802500690026001812703a2000491d801b0012094403f847502fe34d2004c003000204a43e44005800a01bc0e8815f000203a2002c0030252000400287c90061001609380038002000c0af804680070004001905b00de1b5400280110016005c03380a910fa14e40174003800249d40008027066e) (ReplayFast.packedGroup 1 0x650006001400080110016001c29c8535204a012c0b983fd040a46ac3c84007800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28274 : (runProg 6 (evenMask 217) (s28274,get4 s28274 0) p28274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h46 h64 h78 h79 h87 h91 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28274 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3791,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1123,(R (R Z5277 u87 87) u109 109),Z1123,Z1123⟩,⟨Z2020,Z6074,Z2020,Z2020⟩,⟨(R u53 Z2759 53),(R (R (R Z7482 u16 16) u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z264,(R (R Z4222 u87 87) u109 109),Z264,Z264⟩,⟨(R u91 Z1368 91),Z5407,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2224,(R (R Z6568 u64 64) u128 128),Z2224,Z2224⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z561 4),Z4552,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z5691,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R u15 Z2410 15),(R Z6932 u16 16),(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3105⟩,⟨⟨Z899,(R Z5071 u87 87),Z899,Z899⟩,⟨Z1818,(R Z5785 u106 106),Z1818,Z1818⟩,⟨Z2646,(R (R Z7171 u64 64) u128 128),Z2646,Z2646⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1191 32),(R Z5300 u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2052,(R (R Z6232 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u53 Z2808 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z334,Z4278,Z334,Z334⟩,⟨(R u91 Z1390 91),Z5540,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2245,(R (R Z6686 u64 64) u128 128),Z2245,Z2245⟩,(R u57 Z2950 57)⟩,⟨⟨(R u15 Z615 15),(R Z4590 u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1555 32),Z5718,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2449 u79 79) u109 109),Z7002,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z976 4),(R Z5153 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),Z5816,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2693,(R (R Z7292 u64 64) u128 128),Z2693,Z2693⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3881,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5355 u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2078,(R Z6338 u16 16),Z2078,Z2078⟩,⟨Z2859,(R (R Z7687 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z379 68),(R Z4390 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1447,(R Z5564 u109 109),Z1447,Z1447⟩,⟨(R Z2291 u106 106),(R Z6781 u16 16),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4650,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5751,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7067 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3351⟩,⟨⟨(R u68 Z1015 68),Z5188,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u46 Z1933 46),(R Z5836 u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2718,(R (R Z7387 u64 64) u128 128),Z2718,Z2718⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4174,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1311,(R Z5380 u106 106),Z1311,Z1311⟩,⟨(R u46 Z2154 46),(R (R Z6490 u64 64) u128 128),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z2909 u128 128),(R (R Z7795 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4490,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1498,(R Z5666 u106 106),Z1498,Z1498⟩,⟨(R u46 Z2360 46),(R (R Z6862 u64 64) u128 128),(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4702,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R Z1760 u106 106),(R Z5769 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2585,Z7107,Z2585,Z2585⟩,Z3462⟩,⟨⟨Z1093,(R (R Z5250 u87 87) u109 109),Z1093,Z1093⟩,⟨Z1982,Z5867,Z1982,Z1982⟩,⟨(R u117 Z2742 117),(R Z7442 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,(R Z5284 u87 87),Z1127,Z1127⟩,⟨Z2026,(R Z6110 u16 16),Z2026,Z2026⟩,⟨(R u53 Z2763 53),Z7501,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4238 u87 87),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u91 Z1374 91),Z5416,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2230,(R (R Z6600 u64 64) u128 128),Z2230,Z2230⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z580 68),(R Z4564 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1518,Z5703,Z1518,Z1518⟩,⟨(R u15 Z2414 15),(R Z6938 u16 16),(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z911,Z5084,Z911,Z911⟩,⟨(R u4 Z1833 4),(R Z5789 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2663,(R (R Z7187 u64 64) u128 128),Z2663,Z2663⟩,Z3543⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1221,(R Z5305 u87 87),Z1221,Z1221⟩,⟨Z2061,Z6284,Z2061,Z2061⟩,⟨(R u53 Z2818 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4291,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1394,(R Z5544 u106 106),Z1394,Z1394⟩,⟨Z2264,(R (R Z6712 u64 64) u128 128),Z2264,Z2264⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4620,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1562 32),(R Z5726 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2454,(R (R Z7021 u64 64) u128 128),Z2454,Z2454⟩,Z3237⟩,⟨⟨(R u4 Z984 4),(R Z5157 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),(R Z5820 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2699,(R Z7298 u16 16),Z2699,Z2699⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3885,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5362,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2082,Z6350,Z2082,Z2082⟩,⟨(R Z2883 u64 64),(R (R Z7717 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4404,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1472,Z5571,Z1472,Z1472⟩,⟨Z2321,(R (R (R Z6792 u16 16) u64 64) u128 128),Z2321,Z2321⟩,(R u121 Z3026 121)⟩,⟨⟨(R u15 Z719 15),Z4674,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1659,(R Z5757 u106 106),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7074 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3357⟩,⟨⟨(R u53 Z1032 53),(R (R Z5198 u87 87) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u46 Z1942 46),Z5848,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2726 53),(R Z7399 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4186,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1319,Z5386,Z1319,Z1319⟩,⟨Z2196,(R (R Z6530 u64 64) u128 128),Z2196,Z2196⟩,⟨(R u57 Z2917 57),(R (R Z7807 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4506,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u32 Z1502 32),(R Z5670 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 (R u14 Z2364 14) 46),(R (R Z6883 u64 64) u128 128),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,Z3087⟩,⟨⟨(R u65 Z840 65),Z4714,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u106 106),(R Z5773 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2602,Z7116,Z2602,Z2602⟩,Z3489⟩,⟨⟨Z1103,(R Z5259 u87 87),Z1103,Z1103⟩,⟨Z1992,Z5872,Z1992,Z1992⟩,⟨(R u117 Z2747 117),(R Z7450 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1150,(R (R Z5288 u87 87) u109 109),Z1150,Z1150⟩,⟨Z2030,(R Z6174 u16 16),Z2030,Z2030⟩,⟨(R u117 Z2783 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z297,(R Z4252 u87 87),Z297,Z297⟩,⟨(R u91 Z1379 91),Z5525,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2236,Z6634,Z2236,Z2236⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z587 68),(R Z4578 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1535,(R Z5708 u106 106),Z1535,Z1535⟩,⟨Z2418,(R (R Z6958 u64 64) u128 128),Z2418,Z2418⟩,Z3158⟩,⟨⟨Z917,Z5114,Z917,Z917⟩,⟨(R u68 Z1848 68),(R Z5793 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2668,(R (R (R Z7201 u16 16) u64 64) u128 128),Z2668,Z2668⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3873,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1231 u87 87),Z5328,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2066,(R Z6306 u16 16),Z2066,Z2066⟩,⟨(R u53 Z2822 53),(R (R Z7659 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4303,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1418 u27 27),(R Z5549 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2274,Z6742,Z2274,Z2274⟩,(R u121 Z2974 121)⟩,⟨⟨(R u14 Z658 14),(R Z4630 u109 109),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u15 Z1569 15),(R Z5730 u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u46 Z2465 46),(R (R Z7035 u64 64) u128 128),(R u46 Z2465 46),(R u46 Z2465 46)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u68 Z999 68),(R Z5166 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),(R Z5826 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2707,(R (R Z7319 u64 64) u128 128),Z2707,Z2707⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4126,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1280 121),Z5369,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R (R Z6398 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2895,(R (R Z7747 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z427 65),Z4416,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1476,Z5585,Z1476,Z1476⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6821,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u15 Z723 15),Z4686,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u65 Z1694 65),(R (R Z5761 u106 106) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7080 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3375⟩,⟨⟨(R u117 Z1058 117),(R Z5206 u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1966,Z5858,Z1966,Z1966⟩,⟨(R u53 Z2732 53),(R Z7424 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4206 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1330,(R Z5393 u109 109),Z1330,Z1330⟩,⟨Z2215,Z6544,Z2215,Z2215⟩,⟨(R u57 Z2922 57),(R (R Z7817 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4522 u109 109),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u14 Z1506 14),Z5677,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u46 (R u14 Z2368 14) 46),Z6907,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,Z3094⟩,⟨⟨Z859,Z4730,Z859,Z859⟩,⟨Z1796,(R Z5777 u106 106),Z1796,Z1796⟩,⟨Z2609,(R (R Z7127 u64 64) u128 128),Z2609,Z2609⟩,Z3501⟩,⟨⟨Z1113,(R (R Z5268 u87 87) u106 106),Z1113,Z1113⟩,⟨Z2003,Z6022,Z2003,Z2003⟩,⟨(R u117 Z2751 117),(R Z7458 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1155,(R Z5294 u87 87),Z1155,Z1155⟩,⟨Z2044,Z6214,Z2044,Z2044⟩,⟨(R u117 Z2787 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4270,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u91 Z1386 91),Z5530,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2240,Z6662,Z2240,Z2240⟩,Z2946⟩,⟨⟨Z599,(R Z4583 u106 106),Z599,Z599⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5714 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2432,(R (R Z6981 u64 64) u128 128),Z2432,Z2432⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u91 Z958 91),Z5137,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1857 68),Z5801,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2675,(R (R Z7264 u64 64) u128 128),Z2675,Z2675⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3877,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1235,Z5336,Z1235,Z1235⟩,⟨Z2072,(R Z6319 u16 16),Z2072,Z2072⟩,⟨(R u117 Z2843 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4312,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1429 91),(R Z5559 u109 109),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2285,(R Z6764 u16 16),Z2285,Z2285⟩,(R u121 Z2981 121)⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z4642 u109 109),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u32 Z1608 32),Z5737,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2489,(R (R Z7052 u64 64) u128 128),Z2489,Z2489⟩,Z3331⟩,⟨⟨(R u68 Z1008 68),(R Z5171 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,(R Z5832 u109 109),Z1924,Z1924⟩,⟨Z2714,(R (R Z7352 u64 64) u128 128),Z2714,Z2714⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4150 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1300,(R Z5375 u106 106),Z1300,Z1300⟩,⟨Z2140,(R (R Z6446 u64 64) u128 128),Z2140,Z2140⟩,⟨Z2904,(R (R Z7767 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z436,(R Z4474 u106 106),Z436,Z436⟩,⟨Z1485,Z5659,Z1485,Z1485⟩,⟨(R u46 Z2356 46),(R (R Z6838 u64 64) u128 128),(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u15 Z731 15),Z4691,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1706,(R (R Z5765 u106 106) u109 109),Z1706,Z1706⟩,⟨Z2580,Z7087,Z2580,Z2580⟩,Z3420⟩,⟨⟨(R Z1070 u87 87),(R Z5228 u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1974 u110 110),Z5862,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2738 117),(R (R (R Z7433 u16 16) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4212 u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1337,Z5398,Z1337,Z1337⟩,⟨Z2220,Z6560,Z2220,Z2220⟩,⟨(R u121 Z2930 121),(R (R Z7832 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4538,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u14 Z1510 14),(R Z5685 u109 109),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u15 Z2405 15),Z6921,(R u15 Z2405 15),(R u15 Z2405 15)⟩,(R Z3101 u128 128)⟩,⟨⟨Z885,(R Z5062 u87 87),Z885,Z885⟩,⟨Z1814,(R Z5781 u106 106),Z1814,Z1814⟩,⟨Z2623,(R (R Z7151 u64 64) u128 128),Z2623,Z2623⟩,Z3530⟩,⟨⟨Z1117,(R (R Z5273 u87 87) u106 106),Z1117,Z1117⟩,⟨Z2010,(R Z6042 u16 16),Z2010,Z2010⟩,⟨(R u53 Z2755 53),(R Z7474 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,(R Z5278 u87 87),Z1124,Z1124⟩,⟨Z2021,Z6092,Z2021,Z2021⟩,⟨(R u53 Z2760 53),(R (R (R Z7487 u16 16) u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z270,(R Z4226 u87 87),Z270,Z270⟩,⟨(R u91 Z1370 91),Z5408,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2225,Z6592,Z2225,Z2225⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z566 4),(R Z4554 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1515 32),Z5692,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u15 Z2411 15),(R Z6934 u16 16),(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z901,Z5074,Z901,Z901⟩,⟨(R u4 Z1825 4),(R Z5786 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,(R (R Z7172 u64 64) u128 128),Z2649,Z2649⟩,Z3539⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3858,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u32 Z1197 32),(R Z5302 u87 87),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2056,(R Z6234 u16 16),Z2056,Z2056⟩,⟨(R u53 Z2809 53),(R (R Z7611 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4282 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1391 91),Z5541,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2248,(R (R Z6688 u64 64) u128 128),Z2248,Z2248⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4594,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5723,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R Z2450 u79 79) u109 109),Z7003,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z978 4),(R Z5154 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),(R Z5817 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2694,(R Z7295 u16 16),Z2694,Z2694⟩,Z3614⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3882,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1268 121),Z5356,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2079,(R Z6342 u16 16),Z2079,Z2079⟩,⟨Z2878,(R (R Z7696 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z384,Z4398,Z384,Z384⟩,⟨Z1469,(R Z5565 u109 109),Z1469,Z1469⟩,⟨(R Z2292 u106 106),(R Z6782 u16 16),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u15 Z716 15),Z4658,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5752,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R Z2505 u128 128),(R Z7070 u16 16),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3352⟩,⟨⟨(R u68 Z1016 68),Z5189,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u46 Z1935 46),(R Z5837 u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2721 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4178,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1313,(R Z5381 u106 106),Z1313,Z1313⟩,⟨Z2160,(R (R Z6492 u64 64) u128 128),Z2160,Z2160⟩,⟨(R Z2910 u128 128),(R (R Z7796 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4494,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1499,(R Z5667 u106 106),Z1499,Z1499⟩,⟨(R u46 (R u14 Z2361 14) 46),Z6871,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4704,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1761,(R Z5770 u106 106),Z1761,Z1761⟩,⟨Z2599,Z7109,Z2599,Z2599⟩,Z3465⟩,⟨⟨Z1098,(R Z5254 u87 87),Z1098,Z1098⟩,⟨Z1984,Z5868,Z1984,Z1984⟩,⟨(R u117 Z2743 117),(R (R (R Z7443 u16 16) u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3809,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,(R (R Z5285 u87 87) u109 109),Z1128,Z1128⟩,⟨Z2027,Z6162,Z2027,Z2027⟩,⟨(R u117 Z2780 117),Z7502,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4242 u87 87),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u91 Z1375 91),Z5417,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2232,(R (R Z6626 u64 64) u128 128),Z2232,Z2232⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z581 68),(R Z4566 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1520 14),Z5704,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2415,(R Z6943 u16 16),Z2415,Z2415⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z913,Z5086,Z913,Z913⟩,⟨(R u4 Z1834 4),(R Z5790 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,(R Z7192 u16 16),Z2665,Z2665⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3862,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1224,(R Z5308 u87 87),Z1224,Z1224⟩,⟨Z2062,(R (R Z6292 u64 64) u128 128),Z2062,Z2062⟩,⟨(R u53 Z2819 53),(R (R Z7651 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4294,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1407 32),(R Z5546 u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2266,(R Z6716 u16 16),Z2266,Z2266⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4622 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5727 u109 109),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u46 Z2455 46),(R (R Z7026 u64 64) u128 128),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3256⟩,⟨⟨(R u4 Z986 4),Z5163,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),(R Z5821 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2700,(R Z7299 u16 16),Z2700,Z2700⟩,Z3618⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3886,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5363 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2083,Z6362,Z2083,Z2083⟩,⟨(R Z2885 u64 64),(R (R Z7726 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4406,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1473,Z5575,Z1473,Z1473⟩,⟨(R u46 Z2349 46),Z6796,(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u15 Z720 15),Z4678,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u1 Z1663 1),(R Z5758 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7076 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3359⟩,⟨⟨(R u53 Z1038 53),(R (R Z5200 u87 87) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,Z5849,Z1954,Z1954⟩,⟨(R u53 Z2728 53),(R Z7400 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4188,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1325,Z5387,Z1325,Z1325⟩,⟨Z2198,(R (R Z6532 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u57 Z2918 57),Z7809,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z493,Z4510,Z493,Z493⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5671 u106 106),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u46 Z2365 46),(R Z6886 u16 16),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3088⟩,⟨⟨(R u65 Z843 65),Z4718,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5774 u106 106),Z1765,Z1765⟩,⟨Z2606,(R (R Z7117 u64 64) u128 128),Z2606,Z2606⟩,Z3491⟩,⟨⟨Z1105,(R (R Z5260 u87 87) u109 109),Z1105,Z1105⟩,⟨Z1995,(R Z5970 u16 16),Z1995,Z1995⟩,⟨(R u117 Z2748 117),(R Z7451 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1151,(R (R Z5289 u87 87) u109 109),Z1151,Z1151⟩,⟨Z2032,Z6194,Z2032,Z2032⟩,⟨(R u117 Z2784 117),(R (R Z7521 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4258,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u91 Z1381 91),Z5526,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2237,Z6642,Z2237,Z2237⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z589 68),(R Z4579 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1544,(R (R Z5709 u106 106) u109 109),Z1544,Z1544⟩,⟨(R u15 Z2419 15),(R (R Z6970 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,(R Z3180 u64 64)⟩,⟨⟨Z924,(R Z5128 u106 106),Z924,Z924⟩,⟨(R u68 Z1851 68),(R Z5794 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2669,(R (R Z7237 u64 64) u128 128),Z2669,Z2669⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3874,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5330 u106 106),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2068,(R Z6310 u16 16),Z2068,Z2068⟩,⟨(R u117 Z2833 117),Z7660,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4306,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1422 91),(R Z5550 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2275,Z6745,Z2275,Z2275⟩,(R u121 Z2976 121)⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z4634 u109 109),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u15 Z1573 15),(R Z5731 u109 109),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z7036 u64 64) u128 128),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u68 Z1002 68),(R Z5168 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),(R Z5827 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2709,(R (R Z7331 u64 64) u128 128),Z2709,Z2709⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4134,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1288,Z5371,Z1288,Z1288⟩,⟨(R u121 Z2123 121),(R (R Z6400 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2897,(R (R Z7753 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z428 65),Z4418,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1478,Z5586,Z1478,Z1478⟩,⟨(R u46 Z2353 46),Z6826,(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u15 Z724 15),Z4688,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1698 65),(R (R Z5762 u106 106) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R (R (R Z7081 u16 16) u64 64) u128 128),Z2560,Z2560⟩,Z3382⟩,⟨⟨(R u117 Z1059 117),(R Z5223 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1971 u110 110),Z5859,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2735 53),(R Z7425 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4209 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1334,(R Z5394 u109 109),Z1334,Z1334⟩,⟨Z2216,Z6546,Z2216,Z2216⟩,⟨(R u57 Z2927 57),Z7821,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4526,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1507,(R Z5680 u109 109),Z1507,Z1507⟩,⟨Z2401,(R (R Z6916 u64 64) u128 128),Z2401,Z2401⟩,Z3098⟩,⟨⟨Z864,Z4732,Z864,Z864⟩,⟨Z1802,(R Z5778 u106 106),Z1802,Z1802⟩,⟨Z2610,(R (R Z7136 u64 64) u128 128),Z2610,Z2610⟩,Z3505⟩,⟨⟨Z1114,(R (R (R Z5269 u87 87) u106 106) u109 109),Z1114,Z1114⟩,⟨Z2004,(R (R Z6026 u64 64) u128 128),Z2004,Z2004⟩,⟨(R u117 Z2752 117),(R Z7459 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,(R Z5296 u87 87),Z1182,Z1182⟩,⟨Z2046,Z6222,Z2046,Z2046⟩,⟨(R u117 Z2788 117),Z7576,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4273 u106 106),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u91 Z1387 91),Z5531,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2241,(R (R Z6670 u64 64) u128 128),Z2241,Z2241⟩,(R u57 Z2947 57)⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4584 u106 106),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5715 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2433,(R (R Z6991 u64 64) u128 128),Z2433,Z2433⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R Z966 u87 87),(R (R Z5149 u106 106) u109 109),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1859 68),Z5808,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2677,(R (R Z7282 u64 64) u128 128),Z2677,Z2677⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3878,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1242 57),Z5338,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2073,(R Z6322 u16 16),Z2073,Z2073⟩,⟨(R u117 Z2844 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4374,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1430 91),(R Z5561 u109 109),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2287,Z6769,Z2287,Z2287⟩,Z2999⟩,⟨⟨(R u14 Z669 14),(R Z4643 u109 109),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u32 Z1611 32),Z5745,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2498,(R Z7053 u16 16),Z2498,Z2498⟩,Z3337⟩,⟨⟨(R u68 Z1010 68),Z5181,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1925,(R Z5833 u109 109),Z1925,Z1925⟩,⟨Z2715,(R (R Z7361 u64 64) u128 128),Z2715,Z2715⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4158 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1302,(R Z5376 u106 106),Z1302,Z1302⟩,⟨(R u46 Z2147 46),(R (R Z6448 u64 64) u128 128),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R Z2906 u128 128),(R (R Z7768 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u14 Z459 14),Z4478,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1487,(R Z5663 u106 106),Z1487,Z1487⟩,⟨(R u46 (R u14 Z2357 14) 46),(R (R Z6847 u64 64) u128 128),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4692,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1712,(R (R Z5766 u106 106) u109 109),Z1712,Z1712⟩,⟨Z2581,Z7088,Z2581,Z2581⟩,Z3422⟩,⟨⟨Z1076,(R Z5234 u87 87),Z1076,Z1076⟩,⟨(R Z1975 u110 110),Z5864,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2739 117),(R Z7435 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3732⟩⟩,⟨⟨⟨Z225,(R (R Z4214 u87 87) u106 106),Z225,Z225⟩,⟨Z1338,Z5403,Z1338,Z1338⟩,⟨Z2221,Z6562,Z2221,Z2221⟩,⟨(R u121 Z2931 121),(R (R Z7841 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4542,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1511 32),(R Z5686 u109 109),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2407,Z6922,Z2407,Z2407⟩,Z3102⟩,⟨⟨Z887,(R (R Z5063 u87 87) u106 106),Z887,Z887⟩,⟨Z1815,(R Z5782 u106 106),Z1815,Z1815⟩,⟨Z2634,(R (R Z7157 u64 64) u128 128),Z2634,Z2634⟩,Z3531⟩,⟨⟨Z1118,(R (R Z5274 u87 87) u106 106),Z1118,Z1118⟩,⟨Z2011,(R Z6043 u16 16),Z2011,Z2011⟩,⟨(R u53 Z2756 53),(R Z7476 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,(R Z5281 u87 87),Z1125,Z1125⟩,⟨Z2024,(R (R Z6098 u64 64) u128 128),Z2024,Z2024⟩,⟨(R u53 Z2761 53),(R (R (R Z7488 u16 16) u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4230 u87 87),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u91 Z1372 91),Z5411,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2226,Z6594,Z2226,Z2226⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z574 68),(R (R Z4558 u106 106) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5693,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2412,(R Z6936 u16 16),Z2412,Z2412⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z903,(R Z5080 u109 109),Z903,Z903⟩,⟨(R u4 Z1827 4),(R Z5787 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,(R Z7173 u16 16),Z2660,Z2660⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3859,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1200 32),(R Z5303 u87 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2058,(R Z6236 u16 16),Z2058,Z2058⟩,⟨(R u53 Z2810 53),(R (R Z7632 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4286,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1392 91),(R Z5542 u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2254,(R (R Z6706 u64 64) u128 128),Z2254,Z2254⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4610,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1557 32),Z5724,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z7008 u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z980 4),(R Z5155 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,(R Z5818 u109 109),Z1871,Z1871⟩,⟨Z2697,(R Z7296 u16 16),Z2697,Z2697⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3883,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u121 Z1270 121),Z5357,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2080,(R (R (R Z6346 u16 16) u64 64) u128 128),Z2080,Z2080⟩,⟨(R Z2880 u64 64),Z7707,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4400,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1470,Z5568,Z1470,Z1470⟩,⟨Z2293,(R Z6783 u16 16),Z2293,Z2293⟩,(R u57 Z3011 57)⟩,⟨⟨(R u15 Z717 15),Z4662,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z5753 u106 106) u109 109),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7071 u16 16),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3353⟩,⟨⟨Z1023,Z5191,Z1023,Z1023⟩,⟨Z1937,Z5842,Z1937,Z1937⟩,⟨(R u53 Z2724 53),(R (R Z7396 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3692⟩⟩,⟨⟨⟨Z175,Z4182,Z175,Z175⟩,⟨Z1315,(R Z5382 u109 109),Z1315,Z1315⟩,⟨Z2189,Z6494,Z2189,Z2189⟩,⟨(R Z2911 u128 128),Z7805,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4498,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1500,(R Z5668 u106 106),Z1500,Z1500⟩,⟨(R u46 Z2362 46),(R (R Z6873 u64 64) u128 128),(R u46 Z2362 46),(R u46 Z2362 46)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4706,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1762 u106 106),(R Z5771 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2600,Z7110,Z2600,Z2600⟩,Z3467⟩,⟨⟨Z1100,(R Z5257 u87 87),Z1100,Z1100⟩,⟨Z1986,Z5869,Z1986,Z1986⟩,⟨(R u117 Z2744 117),(R Z7447 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,(R (R Z5286 u87 87) u109 109),Z1135,Z1135⟩,⟨Z2028,(R (R Z6166 u64 64) u128 128),Z2028,Z2028⟩,⟨(R u117 Z2781 117),Z7503,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z281,(R Z4246 u87 87),Z281,Z281⟩,⟨(R u91 Z1377 91),(R Z5522 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2233,(R (R Z6628 u64 64) u128 128),Z2233,Z2233⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z583 68),(R Z4570 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1531,Z5706,Z1531,Z1531⟩,⟨(R u15 Z2416 15),(R (R (R Z6945 u16 16) u64 64) u128 128),(R u15 Z2416 15),(R u15 Z2416 15)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z914,Z5109,Z914,Z914⟩,⟨(R u4 Z1836 4),(R Z5791 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,(R Z7193 u16 16),Z2666,Z2666⟩,Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5310 u87 87),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2064,(R Z6294 u16 16),Z2064,Z2064⟩,⟨(R u53 Z2820 53),Z7655,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4298,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1412 32),(R Z5547 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2268,(R Z6733 u16 16),Z2268,Z2268⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4626 u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u15 Z1567 15),(R Z5728 u109 109),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u46 Z2456 46),Z7028,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3257⟩,⟨⟨(R u4 Z987 4),Z5164,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),(R Z5822 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2703,(R Z7304 u16 16),Z2703,Z2703⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3967,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5365 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2086 57),Z6370,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2891,(R (R Z7731 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z422 65),Z4410,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1474,Z5582,Z1474,Z1474⟩,⟨(R u46 Z2350 46),Z6800,(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u15 Z721 15),Z4682,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u65 Z1689 65),(R Z5759 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7077 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3372⟩,⟨⟨(R u53 Z1041 53),(R Z5201 u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1957,Z5855,Z1957,Z1957⟩,⟨(R u53 Z2729 53),(R (R (R Z7410 u16 16) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4190 u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1326,(R Z5390 u109 109),Z1326,Z1326⟩,⟨Z2207,Z6536,Z2207,Z2207⟩,⟨(R u57 Z2920 57),(R (R Z7811 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4514 u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1504 32),(R Z5672 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 (R u14 Z2366 14) 46),(R (R Z6900 u64 64) u128 128),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,Z3092⟩,⟨⟨(R u65 Z845 65),Z4722,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R Z5775 u106 106),Z1782,Z1782⟩,⟨Z2607,Z7120,Z2607,Z2607⟩,Z3495⟩,⟨⟨Z1108,(R Z5265 u87 87),Z1108,Z1108⟩,⟨Z1998,Z5990,Z1998,Z1998⟩,⟨(R u117 Z2749 117),(R (R (R Z7452 u16 16) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1153,(R (R Z5290 u87 87) u109 109),Z1153,Z1153⟩,⟨Z2033,Z6200,Z2033,Z2033⟩,⟨(R u117 Z2785 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z304,Z4260,Z304,Z304⟩,⟨(R u91 Z1384 91),Z5528,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2238,(R (R Z6650 u64 64) u128 128),Z2238,Z2238⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z590 68),(R Z4581 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5710 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u15 Z2420 15),Z6973,(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R Z938 u27 27),Z5131,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1853 68),(R Z5795 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2671,(R (R Z7247 u64 64) u128 128),Z2671,Z2671⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3875,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5332 u109 109),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2070,(R Z6312 u16 16),Z2070,Z2070⟩,⟨(R u117 Z2834 117),Z7661,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4308,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1423 91),(R Z5551 u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2276,(R (R Z6747 u64 64) u128 128),Z2276,Z2276⟩,(R u121 Z2977 121)⟩,⟨⟨(R u14 Z660 14),(R Z4638 u109 109),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u91 Z1592 91),Z5734,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2485,(R Z7038 u16 16),Z2485,Z2485⟩,Z3263⟩,⟨⟨(R u68 Z1004 68),(R Z5169 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1913 117),(R Z5828 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2710,Z7340,Z2710,Z2710⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4136,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1296,(R Z5373 u106 106),Z1296,Z1296⟩,⟨(R u121 Z2125 121),Z6412,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2898,(R (R Z7758 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z430 65),Z4420,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,(R Z5653 u106 106),Z1479,Z1479⟩,⟨(R u46 Z2354 46),Z6827,(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u15 Z725 15),Z4689,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u65 Z1700 65),(R (R Z5763 u106 106) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z7082,Z2576,Z2576⟩,Z3413⟩,⟨⟨(R u117 Z1067 117),(R (R Z5225 u87 87) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1972 u110 110),Z5860,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2736 53),(R Z7429 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4210 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1335,(R Z5395 u109 109),Z1335,Z1335⟩,⟨Z2217,Z6550,Z2217,Z2217⟩,⟨(R u57 Z2928 57),(R (R Z7822 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4530,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u14 Z1508 14),(R Z5683 u109 109),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2403,(R Z6917 u16 16),Z2403,Z2403⟩,(R Z3099 u128 128)⟩,⟨⟨Z879,(R Z5057 u87 87),Z879,Z879⟩,⟨Z1808,(R Z5779 u106 106),Z1808,Z1808⟩,⟨Z2611,(R (R Z7144 u64 64) u128 128),Z2611,Z2611⟩,Z3527⟩,⟨⟨Z1115,(R (R Z5270 u87 87) u106 106),Z1115,Z1115⟩,⟨Z2005,(R (R Z6028 u64 64) u128 128),Z2005,Z2005⟩,⟨Z2753,(R (R (R Z7460 u16 16) u64 64) u128 128),Z2753,Z2753⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z1184 32),(R Z5298 u87 87),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2047,Z6224,Z2047,Z2047⟩,⟨(R u117 Z2789 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4274 u106 106),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R u91 Z1388 91),(R Z5532 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2242,(R (R Z6672 u64 64) u128 128),Z2242,Z2242⟩,(R u57 Z2948 57)⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z4586 u106 106),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5716 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2435,(R (R Z7000 u64 64) u128 128),Z2435,Z2435⟩,(R Z3209 u110 110)⟩,⟨⟨Z970,(R Z5150 u106 106),Z970,Z970⟩,⟨(R u68 Z1860 68),Z5812,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2683,(R (R Z7286 u64 64) u128 128),Z2683,Z2683⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3879,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1253 57),Z5339,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2076,(R Z6326 u16 16),Z2076,Z2076⟩,⟨(R u117 Z2846 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4378,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1436,(R Z5562 u109 109),Z1436,Z1436⟩,⟨(R Z2289 u106 106),Z6776,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4644 u109 109),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u32 Z1617 32),Z5748,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7058,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3339⟩,⟨⟨(R u68 Z1012 68),Z5182,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1928,(R Z5834 u109 109),Z1928,Z1928⟩,⟨Z2716,Z7364,Z2716,Z2716⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4166,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1305,(R Z5378 u106 106),Z1305,Z1305⟩,⟨(R u46 Z2149 46),Z6454,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R Z2907 u128 128),(R (R Z7775 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z464,(R Z4482 u109 109),Z464,Z464⟩,⟨Z1495,(R (R Z5664 u106 106) u109 109),Z1495,Z1495⟩,⟨(R u46 (R u14 Z2358 14) 46),(R (R Z6855 u64 64) u128 128),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,Z3052⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4694,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1729,(R (R Z5767 u106 106) u109 109),Z1729,Z1729⟩,⟨Z2582,Z7093,Z2582,Z2582⟩,Z3424⟩,⟨⟨Z1088,(R Z5247 u87 87),Z1088,Z1088⟩,⟨(R Z1976 u110 110),Z5865,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2740 117),(R Z7436 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u14 Z248 14),(R Z4218 u87 87),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1339,Z5404,Z1339,Z1339⟩,⟨Z2222,Z6564,Z2222,Z2222⟩,⟨(R u121 Z2932 121),(R (R Z7847 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4546,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5687,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u15 Z2408 15),Z6927,(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R Z3103 u128 128)⟩,⟨⟨Z888,(R (R Z5065 u87 87) u109 109),Z888,Z888⟩,⟨Z1816,(R Z5783 u106 106),Z1816,Z1816⟩,⟨Z2635,(R (R Z7162 u64 64) u128 128),Z2635,Z2635⟩,Z3534⟩,⟨⟨Z1119,(R (R Z5275 u87 87) u106 106),Z1119,Z1119⟩,⟨Z2012,Z6062,Z2012,Z2012⟩,⟨(R u53 Z2757 53),(R (R (R Z7478 u16 16) u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1126,(R Z5283 u87 87),Z1126,Z1126⟩,⟨Z2025,(R (R Z6100 u64 64) u128 128),Z2025,Z2025⟩,⟨(R u53 Z2762 53),Z7495,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4234 u87 87),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u91 Z1373 91),Z5414,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2228,(R (R Z6598 u64 64) u128 128),Z2228,Z2228⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z577 68),(R Z4562 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u14 Z1517 14),Z5697,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2413,(R Z6937 u16 16),Z2413,Z2413⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z908,Z5081,Z908,Z908⟩,⟨(R u4 Z1828 4),(R Z5788 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,Z7178,Z2661,Z2661⟩,Z3542⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3860,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1202 32),(R Z5304 u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2059,Z6260,Z2059,Z2059⟩,⟨(R u53 Z2817 53),Z7635,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4290,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1393 91),(R (R Z5543 u106 106) u109 109),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2256,(R (R Z6710 u64 64) u128 128),Z2256,Z2256⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4614,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5725 u109 109),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z7015 u64 64) u128 128),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z982 4),(R Z5156 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),(R Z5819 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2698,(R Z7297 u16 16),Z2698,Z2698⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3884,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1271 121),Z5359,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2081,(R (R (R Z6348 u16 16) u64 64) u128 128),Z2081,Z2081⟩,⟨(R Z2881 u64 64),(R (R Z7711 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4402,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1471,Z5570,Z1471,Z1471⟩,⟨(R Z2294 u106 106),(R Z6790 u16 16),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u15 Z718 15),Z4666,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5754 u106 106),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7072 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3355⟩,⟨⟨(R u53 Z1027 53),Z5192,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u46 Z1939 46),Z5846,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2725 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4184,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1316,Z5383,Z1316,Z1316⟩,⟨Z2194,Z6514,Z2194,Z2194⟩,⟨(R u57 Z2914 57),Z7806,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4502,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u32 Z1501 32),(R Z5669 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 (R u14 Z2363 14) 46),(R (R Z6877 u64 64) u128 128),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,Z3086⟩,⟨⟨(R u1 Z814 1),Z4708,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u106 106),(R Z5772 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2601,Z7115,Z2601,Z2601⟩,Z3488⟩,⟨⟨Z1101,(R (R Z5258 u87 87) u106 106),Z1101,Z1101⟩,⟨Z1990,Z5871,Z1990,Z1990⟩,⟨(R u117 Z2745 117),(R Z7448 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,(R (R Z5287 u87 87) u109 109),Z1146,Z1146⟩,⟨Z2029,Z6172,Z2029,Z2029⟩,⟨(R u117 Z2782 117),Z7510,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4250 u87 87),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u91 Z1378 91),(R Z5524 u109 109),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2235,Z6630,Z2235,Z2235⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z586 68),(R Z4574 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,Z5707,Z1533,Z1533⟩,⟨(R u15 Z2417 15),Z6947,(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z916,Z5113,Z916,Z916⟩,⟨(R u4 Z1838 4),(R Z5792 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2667,(R Z7199 u16 16),Z2667,Z2667⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5312 u87 87),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2065,(R Z6302 u16 16),Z2065,Z2065⟩,⟨(R u53 Z2821 53),Z7658,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4302,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1413 32),(R Z5548 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2273,Z6738,Z2273,Z2273⟩,(R u121 Z2973 121)⟩,⟨⟨(R u14 Z657 14),(R Z4628 u109 109),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1568,(R Z5729 u109 109),Z1568,Z1568⟩,⟨Z2459,(R (R Z7030 u64 64) u128 128),Z2459,Z2459⟩,(R Z3258 u128 128)⟩,⟨⟨(R u4 Z990 4),(R Z5165 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),(R Z5825 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2706,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2706,Z2706⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4122 u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1279 121),Z5366,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z6394,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2892,(R (R Z7732 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z424 65),Z4414,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1475,Z5584,Z1475,Z1475⟩,⟨(R u46 Z2351 46),Z6818,(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u15 Z722 15),Z4683,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1692 65),(R Z5760 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7079 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3373⟩,⟨⟨(R u117 Z1056 117),(R Z5204 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,Z5856,Z1963,Z1963⟩,⟨(R u53 Z2731 53),(R (R (R Z7422 u16 16) u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4198 u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1328,(R Z5391 u109 109),Z1328,Z1328⟩,⟨Z2210,Z6538,Z2210,Z2210⟩,⟨(R u57 Z2921 57),(R (R Z7816 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z523,Z4520,Z523,Z523⟩,⟨Z1505,Z5673,Z1505,Z1505⟩,⟨(R u46 (R u14 Z2367 14) 46),(R Z6902 u16 16),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,Z3093⟩,⟨⟨(R u65 Z849 65),Z4726,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R Z5776 u106 106),Z1790,Z1790⟩,⟨Z2608,Z7123,Z2608,Z2608⟩,Z3498⟩,⟨⟨Z1110,(R Z5266 u87 87),Z1110,Z1110⟩,⟨Z2001,Z6006,Z2001,Z2001⟩,⟨(R u117 Z2750 117),(R Z7453 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1154,(R (R Z5291 u87 87) u109 109),Z1154,Z1154⟩,⟨Z2038,Z6206,Z2038,Z2038⟩,⟨(R u117 Z2786 117),(R (R Z7545 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4266,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u91 Z1385 91),Z5529,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2239,(R (R Z6652 u64 64) u128 128),Z2239,Z2239⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z592 68),(R Z4582 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1548 u96 96),(R Z5713 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u15 Z2421 15),Z6980,(R u15 Z2421 15),(R u15 Z2421 15)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z941 u27 27),Z5134,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1854 68),Z5798,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2674,(R (R Z7256 u64 64) u128 128),Z2674,Z2674⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3876,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1234 u96 96),Z5334,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2071,(R Z6314 u16 16),Z2071,Z2071⟩,⟨(R u117 Z2835 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4310,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1424 91),Z5557,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2278,(R Z6749 u16 16),Z2278,Z2278⟩,(R u121 Z2979 121)⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4641 u109 109),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5736,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2487,Z7042,Z2487,Z2487⟩,Z3317⟩,⟨⟨(R u68 Z1006 68),(R Z5170 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1919 u109 109),(R Z5830 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2713,(R (R Z7342 u64 64) u128 128),Z2713,Z2713⟩,Z3680⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4142,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1299,(R (R Z5374 u106 106) u109 109),Z1299,Z1299⟩,⟨(R (R Z2131 u106 106) u109 109),Z6442,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z2901,(R (R Z7762 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z431 65),Z4470,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,(R Z5655 u109 109),Z1481,Z1481⟩,⟨(R u46 (R u14 Z2355 14) 46),(R (R Z6828 u64 64) u128 128),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R u15 Z729 15) u16 16),Z4690,(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u65 Z1703 65),(R (R Z5764 u106 106) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2579,Z7085,Z2579,Z2579⟩,Z3417⟩,⟨⟨(R u117 Z1069 117),(R (R Z5227 u87 87) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,Z5861,Z1973,Z1973⟩,⟨(R u117 Z2737 117),(R Z7431 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4211 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1336,(R Z5396 u109 109),Z1336,Z1336⟩,⟨Z2219,Z6558,Z2219,Z2219⟩,⟨(R u57 Z2929 57),(R (R Z7826 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z546,Z4532,Z546,Z546⟩,⟨Z1509,(R Z5684 u109 109),Z1509,Z1509⟩,⟨Z2404,Z6920,Z2404,Z2404⟩,(R Z3100 u128 128)⟩,⟨⟨Z882,(R Z5061 u87 87),Z882,Z882⟩,⟨Z1813,(R Z5780 u106 106),Z1813,Z1813⟩,⟨Z2613,Z7147,Z2613,Z2613⟩,Z3528⟩,⟨⟨Z1116,(R (R Z5272 u87 87) u106 106),Z1116,Z1116⟩,⟨Z2008,Z6040,Z2008,Z2008⟩,⟨(R u53 Z2754 53),(R (R (R Z7473 u16 16) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨Z35,Z3841,Z35,Z35⟩,⟨Z1186,(R Z5299 u87 87),Z1186,Z1186⟩,⟨Z2050,(R (R Z6230 u64 64) u128 128),Z2050,Z2050⟩,⟨Z2806,(R (R Z7587 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4275 u106 106),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u91 Z1389 91),(R Z5534 u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2243,Z6678,Z2243,Z2243⟩,(R u57 Z2949 57)⟩,⟨⟨(R u14 Z609 14),(R Z4588 u106 106),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1553,(R Z5717 u109 109),Z1553,Z1553⟩,⟨Z2444,Z7001,Z2444,Z2444⟩,Z3211⟩,⟨⟨(R u4 Z973 4),(R Z5151 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),Z5813,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2692,(R (R Z7291 u64 64) u128 128),Z2692,Z2692⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3880,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1254 57),(R Z5353 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2077,(R Z6330 u16 16),Z2077,Z2077⟩,⟨(R Z2857 u87 87),(R (R Z7686 u64 64) u128 128),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4382 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1446 u96 96),(R Z5563 u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2290 u106 106),(R (R Z6778 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z4646 u109 109),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5750,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7065,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3341⟩,⟨⟨(R u68 Z1013 68),Z5186,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1931,(R Z5835 u109 109),Z1931,Z1931⟩,⟨Z2717,(R (R Z7369 u64 64) u128 128),Z2717,Z2717⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4170,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1310,(R Z5379 u106 106),Z1310,Z1310⟩,⟨Z2151,(R (R Z6489 u64 64) u128 128),Z2151,Z2151⟩,⟨Z2908,Z7784,Z2908,Z2908⟩⟩,⟨⟨Z469,Z4486,Z469,Z469⟩,⟨Z1496,(R Z5665 u106 106),Z1496,Z1496⟩,⟨(R u46 Z2359 46),Z6860,(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3072⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4698,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1734,(R Z5768 u106 106),Z1734,Z1734⟩,⟨Z2584,(R (R Z7094 u64 64) u128 128),Z2584,Z2584⟩,Z3428⟩,⟨⟨Z1090,(R (R Z5248 u87 87) u106 106),Z1090,Z1090⟩,⟨Z1977,Z5866,Z1977,Z1977⟩,⟨(R u117 Z2741 117),(R Z7439 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3735⟩⟩,⟨⟨⟨Z251,(R Z4220 u87 87),Z251,Z251⟩,⟨Z1340,Z5406,Z1340,Z1340⟩,⟨Z2223,(R (R Z6566 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u121 Z2933 121),(R (R Z7852 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4550,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1513 32),Z5689,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2409,(R (R Z6931 u64 64) u128 128),Z2409,Z2409⟩,(R Z3104 u128 128)⟩,⟨⟨Z895,(R Z5066 u87 87),Z895,Z895⟩,⟨Z1817,(R Z5784 u106 106),Z1817,Z1817⟩,⟨Z2639,(R (R Z7166 u64 64) u128 128),Z2639,Z2639⟩,Z3536⟩,⟨⟨Z1122,(R (R Z5276 u87 87) u106 106),Z1122,Z1122⟩,⟨Z2014,Z6068,Z2014,Z2014⟩,⟨(R u53 Z2758 53),(R Z7480 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28274 ok28274)
