import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s38268 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178785) (lf 104463671476246) (lf 90117)) (node (lf 15100813457) (lf 963886877416013908) (lf 7674737351848366751806) (lf 15100813457)) (node (lf 69823216705567) (lf 8486466156383682871372) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321435) (lf 8560027917512914272268) (lf 15101321435) (lf 15101321435))) (node (node (lf 1384601) (lf 3473749) (lf 108861986488346) (lf 1384601)) (node (lf 12416524453) (lf 918836583665713182) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 1022408384407977998) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 6051252710184853962766) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1204243) (lf 3441023) (lf 8560226086891635212320) (lf 1204243)) (node (lf 8781505959783715618958) (lf 954858786031042606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065127054) (lf 1022413883442593828) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8523735143) (lf 7674539170375017906196) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563877013) (lf 100064484524086) (lf 101166881374256) (lf 14563877013)) (node (lf 105015777091763) (lf 9372080996614564446262) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610110881991) (lf 1044959921408114758) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675347516) (lf 127553281785876) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1204359) (lf 3211569) (lf 8191291199919214952470) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1008923973335646294) (lf 8560181070686570725444) (lf 88255274414891845003001860)) (node (lf 5570601027) (lf 9298185950421209350228) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401457315872) (lf 7674701295563557027852) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 11476885643) (lf 3490139) (lf 7231862355198526914592) (lf 11476885643)) (node (lf 11745452195) (lf 17046683678) (lf 11745452195) (lf 11745452195)) (node (lf 8560262142083443769540) (lf 1022421578950361108) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 91268994875406) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 123154228576286) (lf 96768029491236) (lf 1220629)) (node (lf 3959873587) (lf 119858847760436) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556881) (lf 1022431475763118118) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 6493992585651732906004) (lf 958547) (lf 958547))) (node (node (lf 120409073868939) (lf 13690830853) (lf 122057602613296) (lf 120409073868939)) (node (lf 11511025036863824265240) (lf 9298140900131284402234) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287332377) (lf 2097403) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153061709118554334) (lf 6789122477532624715798) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1220741) (lf 3391803) (lf 7010483408616565243930) (lf 1220741)) (node (lf 56628540203047) (lf 1026943869403299936) (lf 8560289158177139441734) (lf 56628540203047)) (node (lf 125907840311491) (lf 9372081016405773746266) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564909216) (lf 17181016076) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 25840603766799) (lf 3424615) (lf 7674638256163890004000) (lf 25840603766799)) (node (lf 15906349221) (lf 1026940568519524382) (lf 15906349221) (lf 15906349221)) (node (lf 12248998395249496195084) (lf 15234940950) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958125) (lf 7231979438893234110478) (lf 1958125) (lf 1958125))) (node (node (lf 47830836387863) (lf 963865986695086126) (lf 114360215797796) (lf 47830836387863)) (node (lf 33538930286629) (lf 9371909858729212428340) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569875) (lf 1022421581366280248) (lf 14698569875) (lf 14698569875)) (node (lf 8389566517) (lf 1153018271562596372) (lf 8389566517) (lf 8389566517))) (node (node (lf 103364428988556) (lf 15033171973) (lf 114361557975096) (lf 103364428988556)) (node (lf 94905178124558541550665754) (lf 126458065109076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 7674512144379207122956) (lf 14564368585) (lf 14564368585)) (node (lf 3383707) (lf 8560027923010472411158) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598033) (lf 3211591) (lf 96767358402586) (lf 598033)) (node (lf 1384489) (lf 138547525812336) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 1022408384273760268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598382910851810972958756) (lf 6936651389728249266190) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 3288473613) (lf 3473779) (lf 7231979448788838760480) (lf 3288473613)) (node (lf 91277957943850287122137102) (lf 7527091332868290822190) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027415695) (lf 1022407286104293408) (lf 14027415695) (lf 14027415695)) (node (lf 7584194661) (lf 17181032462) (lf 7584194661) (lf 7584194661))) (node (node (lf 1677910037) (lf 954862085975212084) (lf 7674701309857208188966) (lf 1677910037)) (node (lf 101716973625493) (lf 117659958689846) (lf 101716973625493) (lf 101716973625493)) (node (lf 118761551593620) (lf 1022424880303865918) (lf 118761551593620) (lf 118761551593620)) (node (lf 17181638840) (lf 107762072190996) (lf 17181638840) (lf 17181638840))) (node (node (lf 52228882915343) (lf 16912539772) (lf 107764756545596) (lf 52228882915343)) (node (lf 68723570860085) (lf 139652607492186) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126021967331803290) (lf 8559982881516640485388) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260687) (lf 7010591492808599076886) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548871) (lf 3178789) (lf 7305793441184017317910) (lf 548871)) (node (lf 2885984291) (lf 1026937272199315540) (lf 8191291221909447508030) (lf 2885984291)) (node (lf 69823216607263) (lf 8486511192379956658252) (lf 69823216607263) (lf 69823216607263)) (node (lf 17114603743) (lf 7231916387398939181068) (lf 17114603743) (lf 17114603743))) (node (node (lf 1138699) (lf 3424599) (lf 1153035864151556122) (lf 1138699)) (node (lf 15637881001) (lf 1026922976333217822) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 1022431474152505358) (lf 7047094345) (lf 7047094345)) (node (lf 1071983720075411622) (lf 6936696425724523053070) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5570207763) (lf 1105925) (lf 8560262115688654241824) (lf 5570207763)) (node (lf 62125695688721) (lf 1144009971320356910) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192781) (lf 1022425978070679588) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958119) (lf 6125039689778361270292) (lf 1958119) (lf 1958119))) (node (node (lf 7969822190145161576596) (lf 12482723847) (lf 103365904662576) (lf 7969822190145161576596)) (node (lf 105015777091735) (lf 119859250413626) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 1022439175163199568) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754468946108) (lf 5903651740395191353366) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 1335435) (lf 3195187) (lf 8560262110191096102934) (lf 1335435)) (node (lf 99517145063587) (lf 117656804786262) (lf 8191327254005001420868) (lf 99517145063587)) (node (lf 14161584323) (lf 981902374027870294) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 7674728317161321299980) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1206973497100812292) (lf 3375457) (lf 8560027928508030550048) (lf 1206973497100812292)) (node (lf 12550758539) (lf 112157702848542) (lf 12550758539) (lf 12550758539)) (node (lf 1679563) (lf 15234924564) (lf 1679563) (lf 1679563)) (node (lf 1049465172316979368) (lf 7674638246268285353998) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10182981044251920580612) (lf 9060614174) (lf 7674674287159932289060) (lf 10182981044251920580612)) (node (lf 12148170915) (lf 12080513076) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 1044959919260631078) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 90169885884436) (lf 811059) (lf 811059))) (node (node (lf 12684894363) (lf 14227767301) (lf 7674692312553558081592) (lf 12684894363)) (node (lf 101717107974313) (lf 117661435084876) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691760790363645214744) (lf 5903597691702104670220) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249067261) (lf 7305631311597431685142) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 122887) (lf 3522875) (lf 8560009910810986151962) (lf 122887)) (node (lf 88859811120685952419553286) (lf 123152819290119) (lf 122059750096976) (lf 88859811120685952419553286)) (node (lf 125908377215173) (lf 9298194964217533874272) (lf 125908377215173) (lf 125908377215173)) (node (lf 843875) (lf 6493920524759159963662) (lf 843875) (lf 843875))) (node (node (lf 9961448974183116652550) (lf 3309929) (lf 1153018272367902752) (lf 9961448974183116652550)) (node (lf 1062952877965000868) (lf 1035951066443415582) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 114912724082885) (lf 140754333909014) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941675) (lf 107761669537806) (lf 1941675) (lf 1941675))) (node (node (lf 47832447049751) (lf 1035923580867362862) (lf 127554355527716) (lf 47832447049751)) (node (lf 33538661720085) (lf 8486529193584326639668) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 1130517868027969592) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800679) (lf 8560117993903508357140) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636831121435) (lf 15301640197) (lf 8191327247407931654200) (lf 34636831121435)) (node (lf 105016045559987) (lf 119861129461846) (lf 105016045559987) (lf 105016045559987)) (node (lf 8265118743802991411352) (lf 5903633720499123699724) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3260681) (lf 8560036930209727168534) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605869320014184452) (lf 3342663) (lf 7674674281662374150170) (lf 79791760605869320014184452)) (node (lf 7046766631) (lf 11677319198) (lf 7046766631) (lf 7046766631)) (node (lf 14430052551) (lf 1022421578413490188) (lf 14430052551) (lf 14430052551)) (node (lf 128108474179749) (lf 7674521152677973508110) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5436219409) (lf 3187075) (lf 1153025968949411872) (lf 5436219409)) (node (lf 105015240155303) (lf 837765195719196718) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040845521) (lf 1022420480244023328) (lf 16040845521) (lf 16040845521)) (node (lf 7315693645) (lf 5682272796012252938260) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214797333) (lf 98965107114036) (lf 107763280150566) (lf 2214797333)) (node (lf 828761849185206420) (lf 126456051843126) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 65427317923927) (lf 1044959920871243838) (lf 65427317923927) (lf 65427317923927)) (node (lf 1040507) (lf 108861583835156) (lf 1040507) (lf 1040507))) (node (node (lf 52231030431767) (lf 17046757502) (lf 114361826410556) (lf 52231030431767)) (node (lf 1548475) (lf 138553498501216) (lf 1548475) (lf 1548475)) (node (lf 53332690034775) (lf 6789122472035066576908) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 8191183113528157863958) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 8191237156723686408214) (lf 286739)) (node (lf 12013838499) (lf 116557158940756) (lf 122058542137406) (lf 12013838499)) (node (lf 140200551833775) (lf 9372081008709192351820) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587351) (lf 1153018271025725452) (lf 17114587351) (lf 17114587351))) (node (node (lf 1812062219) (lf 3227993) (lf 17181130778) (lf 1812062219)) (node (lf 3959808043) (lf 14227767326) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 1044959917650018318) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243913) (lf 7969714093854136991758) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12013707411) (lf 245765) (lf 8560289137286418513952) (lf 12013707411)) (node (lf 1369155862660448272) (lf 8486322028001467220020) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12396644407632368042000) (lf 1022439172210409508) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958063) (lf 7231844334202947633172) (lf 1958063) (lf 1958063))) (node (node (lf 50031738707979) (lf 954865384510095418) (lf 8191210149419573297200) (lf 50031738707979)) (node (lf 105015642742935) (lf 12483166266) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917878962077846) (lf 15235481688) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 14093884496544902529086) (lf 7674539171474529533974) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597603) (lf 3424567) (lf 17181098006) (lf 1597603)) (node (lf 12148088997) (lf 1008926172358901850) (lf 7969930297422576746566) (lf 12148088997)) (node (lf 8338874188302428700867) (lf 8486529212276024311894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 1153030365653811212) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9731940491) (lf 3514795) (lf 7305658338692754096160) (lf 9731940491)) (node (lf 11476967565) (lf 981901273039798302) (lf 11476967565) (lf 11476967565)) (node (lf 1663171) (lf 1022405086409916438) (lf 1663171) (lf 1663171)) (node (lf 892971) (lf 1153018271159943182) (lf 892971) (lf 892971))) (node (node (lf 10268876947) (lf 810743599498428462) (lf 8560136017098110894116) (lf 10268876947)) (node (lf 12282388627) (lf 8265060178308352278580) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 1022424879364341808) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 7010510426915794632724) (lf 2056403) (lf 2056403))) (node (node (lf 10805747853) (lf 14362001413) (lf 104465953177656) (lf 10805747853)) (node (lf 12416639129) (lf 126457528238156) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 7674485122781442850828) (lf 14564384981) (lf 14564384981)) (node (lf 3162371) (lf 8191075027137100775446) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171591) (lf 3359043) (lf 7674584209669826576410) (lf 1171591)) (node (lf 127005338427555) (lf 1144037459715145824) (lf 122060286967896) (lf 127005338427555)) (node (lf 8412670170696942895236) (lf 9372081023002843512934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859779) (lf 8191020979543525720078) (lf 1859779) (lf 1859779))) (node (node (lf 11745222795) (lf 3375473) (lf 7969822190140798730272) (lf 11745222795)) (node (lf 1062952877964951692) (lf 1035953265466703902) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1062963875027697860) (lf 1022420479841370138) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958059) (lf 114358739402766) (lf 1958059) (lf 1958059))) (node (node (lf 118207768879251) (lf 1135002772669693998) (lf 96768163708966) (lf 118207768879251)) (node (lf 103916265447603) (lf 9298194940028278063156) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311307530437) (lf 140754334187576) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 103364025614356) (lf 7986798647) (lf 7986798647))) (node (node (lf 52229017165847) (lf 15436128358) (lf 17181376568) (lf 52229017165847)) (node (lf 105015911276699) (lf 14362214486) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844702937114) (lf 7231799293808627335180) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195149) (lf 7010555464011580047382) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646727) (lf 3490125) (lf 103364428267546) (lf 1646727)) (node (lf 3825606697) (lf 837768490630152222) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 1022439170599796748) (lf 127008023044291) (lf 127008023044291)) (node (lf 1044961022799544484) (lf 8559964868217642598414) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 14026940559) (lf 3416479) (lf 8191237162221244547104) (lf 14026940559)) (node (lf 131403519221903) (lf 117659421818926) (lf 131403519221903) (lf 131403519221903)) (node (lf 13624729743) (lf 1022431475360464928) (lf 13624729743) (lf 13624729743)) (node (lf 1941733) (lf 6936651393026784149524) (lf 1941733) (lf 1941733))) (node (node (lf 5972959257) (lf 837769595174993974) (lf 1153035864956862502) (lf 5972959257)) (node (lf 34638441930791) (lf 8265060179407863906358) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641372183) (lf 1022431477776384068) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089211) (lf 8191291198819703324692) (lf 2089211) (lf 2089211))) (node (node (lf 53328528793617) (lf 963882479503720524) (lf 8191327249606954909756) (lf 53328528793617)) (node (lf 16980091061) (lf 139653278580836) (lf 16980091061) (lf 16980091061)) (node (lf 53332690001951) (lf 7674566187574735667212) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162391) (lf 7305757412386998288406) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 108861718052886) (lf 1204357)) (node (lf 55528894275619) (lf 1144030862511161428) (lf 1153043563148984382) (lf 55528894275619)) (node (lf 139650796044462) (lf 963886876006727764) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332690018337) (lf 8560117989505461846028) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 13624254603) (lf 3359067) (lf 6125057710773940551712) (lf 13624254603)) (node (lf 1433771) (lf 15301640222) (lf 1433771) (lf 1433771)) (node (lf 15638012101) (lf 1022405086275698708) (lf 15638012101) (lf 15638012101)) (node (lf 13282128667113555558440) (lf 1153009475066789902) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14161207443) (lf 116557158711326) (lf 7674593222366639472676) (lf 14161207443)) (node (lf 1466419) (lf 8412553066105004310580) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 1022420480646676518) (lf 14027432081) (lf 14027432081)) (node (lf 13577312605488510992432) (lf 87970862596116) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14698111123) (lf 1135009369605242938) (lf 8560172052492199690288) (lf 14698111123)) (node (lf 855785096552431766) (lf 954865383100809274) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 48934106603545) (lf 15235530846) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304358887647) (lf 1153006177068728342) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 172037) (lf 3227961) (lf 6051252716781923729434) (lf 172037)) (node (lf 1368103) (lf 1135026961791287386) (lf 1153035867104346182) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 8486511200076538052698) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345441441) (lf 1153035863212032012) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1187981) (lf 3457381) (lf 1153012774809681952) (lf 1187981)) (node (lf 12685025421) (lf 1026938369496236062) (lf 12685025421) (lf 12685025421)) (node (lf 14698504331) (lf 1022425977131155478) (lf 14698504331) (lf 14698504331)) (node (lf 811083) (lf 8560117990604973473806) (lf 811083) (lf 811083))) (node (node (lf 14295441557) (lf 11678048302) (lf 8560172045895129923620) (lf 14295441557)) (node (lf 1482805) (lf 8412670159695316156468) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 15235153968) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 6789194534027151147028) (lf 1728691) (lf 1728691))) (node (node (lf 846764701211852940) (lf 14630469637) (lf 107764488110136) (lf 846764701211852940)) (node (lf 1531963) (lf 117661971955796) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 5903624713299868942348) (lf 14564384921) (lf 14564384921)) (node (lf 3326211) (lf 6789140491931134230550) (lf 3326211) (lf 3326211)))) (node (node (node (lf 139271) (lf 3227973) (lf 7674593216869081333786) (lf 139271)) (node (lf 8486285992611741450374) (lf 125353386180708) (lf 17181687902) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 1022399588180606988) (lf 56630687899719) (lf 56630687899719)) (node (lf 64328477483045) (lf 5903633721598635327502) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 2214731791) (lf 3482023) (lf 1153022670414479392) (lf 2214731791)) (node (lf 26941189316623) (lf 98967723868206) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 1022435873004388378) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056363) (lf 8191327224318187470862) (lf 2056363) (lf 2056363))) (node (node (lf 963853893275631750) (lf 12080021511) (lf 101166210285606) (lf 963853893275631750)) (node (lf 103915996995733) (lf 102266795671606) (lf 103915996995733) (lf 103915996995733)) (node (lf 118761551708356) (lf 1022435875286089788) (lf 118761551708356) (lf 118761551708356)) (node (lf 17248755897) (lf 104463537258516) (lf 17248755897) (lf 17248755897))) (node (node (lf 17044242358287) (lf 1106032) (lf 104466221613116) (lf 17044242358287)) (node (lf 9224227824150619963546) (lf 125358956118106) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245001371) (lf 8559964867118130970636) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 8191147084731138834454) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646725) (lf 3260753) (lf 1153025968546758682) (lf 1646725)) (node (lf 11879653543) (lf 1026919677798285342) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 1022399588314824718) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 7010456380421731205134) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879587985) (lf 3539325) (lf 8560181050895361425440) (lf 11879587985)) (node (lf 7010555477762724118670) (lf 11677859886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065159878) (lf 1044959918857977888) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1957999) (lf 8191029990041315360788) (lf 1957999) (lf 1957999))) (node (node (lf 12416393367) (lf 963870384741597238) (lf 17181229094) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 9298113876334496874550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038389123694614) (lf 1022431477910601798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436586065756268) (lf 8191327227616722354196) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1297089471455674384) (lf 1035940073541779532) (lf 8560289152679581302844) (lf 1297089471455674384)) (node (lf 34638576148511) (lf 16912449648) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364451359) (lf 1153009474932572172) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293463) (lf 8191201127926667378710) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 286725) (lf 3211553) (lf 8191210135125922136086) (lf 286725)) (node (lf 123156108083344) (lf 963886877550231636) (lf 108864402407486) (lf 123156108083344)) (node (lf 34638307647519) (lf 8265123241897275113548) (lf 34638307647519) (lf 34638307647519)) (node (lf 140202833862875) (lf 7231871351402665394188) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1646745) (lf 3490133) (lf 114359544709146) (lf 1646745)) (node (lf 15637749925) (lf 963872580610506782) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 1022413881966198798) (lf 5973286981) (lf 5973286981)) (node (lf 1071984270166999238) (lf 6125039686479826386958) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1543675923) (lf 3473791) (lf 1153035864554209312) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 963865985285799982) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770662473870) (lf 1022418281489170468) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449927727) (lf 8191048004439824875540) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416458905) (lf 1135007170581987382) (lf 8191183127821809025072) (lf 12416458905)) (node (lf 101717107957927) (lf 112162668904506) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 140752723689542) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436585663037500) (lf 17181081620) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1335431) (lf 3244337) (lf 8560226081394077073430) (lf 1335431)) (node (lf 10773348927598900822020) (lf 1026938371710943318) (lf 114362363281476) (lf 10773348927598900822020)) (node (lf 97322144410151951708749891) (lf 9371972926716181774420) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401457250336) (lf 104463000387596) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 13624369291) (lf 3539291) (lf 7305649331493499338784) (lf 13624369291)) (node (lf 12550791339) (lf 963882476215304222) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 1022425976996937748) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1153012773601722382) (lf 15638257833) (lf 15638257833))) (node (node (lf 46732801122323) (lf 123154362794014) (lf 8560081973902582349860) (lf 46732801122323)) (node (lf 92484965266054652776169490) (lf 123157382692916) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1008921229187940496) (lf 1022435873809694758) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958515) (lf 6789140490831622602772) (lf 958515) (lf 958515))) (node (node (lf 981886983751221386) (lf 13691297868) (lf 127555160834096) (lf 981886983751221386)) (node (lf 11511025036863824265240) (lf 8412724206189379584058) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210438565960) (lf 1044959923018727518) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153061709118554302) (lf 6936696430122569564182) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1351813) (lf 3440955) (lf 7674566195271317061658) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 1035951068523839584) (lf 118761215164496) (lf 88858040197222780681601030)) (node (lf 125908377182403) (lf 8486529217773582450784) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564843680) (lf 1153049057351761932) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 25840603750411) (lf 3457383) (lf 96767761055776) (lf 25840603750411)) (node (lf 15906152589) (lf 119854284357662) (lf 15906152589) (lf 15906152589)) (node (lf 12249124497688531386380) (lf 1022439171270885398) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941731) (lf 104463134605326) (lf 1941731) (lf 1941731))) (node (node (lf 47832447000599) (lf 981880385204600878) (lf 8560226089090658467876) (lf 47832447000599)) (node (lf 33538930286613) (lf 8486511179185817124916) (lf 33538930286613) (lf 33538930286613)) (node (lf 8043744303020015894674) (lf 1022424879901212728) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564565) (lf 6936804515414115024916) (lf 7852564565) (lf 7852564565))) (node (node (lf 103364831641740) (lf 15033475168) (lf 8191291218610912624696) (lf 103364831641740)) (node (lf 94905178124558541550600218) (lf 14227996756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 81373255860236) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 7305658333195195957270) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335897) (lf 3227975) (lf 8191147086930162090010) (lf 335897)) (node (lf 2751782949) (lf 1144052852273938439) (lf 2751782949) (lf 2751782949)) (node (lf 12027736550504451858438) (lf 1022413881831981068) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 107598678076771388835266596) (lf 7010438366023221690382) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5435957261) (lf 3506547) (lf 7674701306558673305632) (lf 5435957261)) (node (lf 91277957943849737030778894) (lf 8264961095818015064110) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966988999) (lf 1022408385615937568) (lf 14966988999) (lf 14966988999)) (node (lf 8389533805) (lf 8560289127390813863950) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214797335) (lf 1008905279020367879) (lf 104464745218086) (lf 2214797335)) (node (lf 103915996881045) (lf 119858981978166) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1022431477373730878) (lf 1761367) (lf 1761367)) (node (lf 15571026104) (lf 8560172037099036901396) (lf 15571026104) (lf 15571026104))) (node (node (lf 52231030431771) (lf 17046683653) (lf 8560172059089269456956) (lf 52231030431771)) (node (lf 173726931304500) (lf 125359358771296) (lf 173726931304500) (lf 173726931304500)) (node (lf 1126020317460381850) (lf 6051252709085342334988) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326223) (lf 7231952421693516349462) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 7674728322658879438870) (lf 155659)) (node (lf 3422855203) (lf 1026937269984591879) (lf 1153035866567475262) (lf 3422855203)) (node (lf 105015911309487) (lf 1008918474234003532) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070935) (lf 7674638245168773726220) (lf 14967070935) (lf 14967070935))) (node (node (lf 1006739467) (lf 3490135) (lf 8560262112390119358490) (lf 1006739467)) (node (lf 8560118009301034123428) (lf 102262098051102) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047159881) (lf 1022435872199081998) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 7010483402019495477262) (lf 1908841) (lf 1908841))) (node (node (lf 1812127763) (lf 1089543) (lf 122056528871456) (lf 1812127763)) (node (lf 1369121227842846736) (lf 100067638165556) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 62127843418129) (lf 1022431475628900388) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 6493974571253223391252) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 12483354682) (lf 8191201142220318539824) (lf 1269787)) (node (lf 101717107859607) (lf 123157785346106) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917878962176198) (lf 1044959922079203408) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139105000063164) (lf 6493947550754970746902) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1597579) (lf 3424565) (lf 1153040261929697302) (lf 1597579)) (node (lf 12148056227) (lf 1135024762768031830) (lf 122058944790596) (lf 12148056227)) (node (lf 13624729795) (lf 9371927891819419615318) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490649) (lf 107761535320076) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9887797105876965343236) (lf 3408225) (lf 6789149504627947126816) (lf 9887797105876965343236)) (node (lf 12685025451) (lf 1135019264605519902) (lf 12685025451) (lf 12685025451)) (node (lf 13758980291) (lf 1044959918052671508) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 96766553096206) (lf 909421) (lf 909421))) (node (node (lf 83418980840614172431630340) (lf 138547391594526) (lf 101166076067876) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 138550545711156) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 140752723427366) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 8560027921910960783380) (lf 679987) (lf 679987))) (node (node (lf 10403094669) (lf 14228168788) (lf 8191201146618365050936) (lf 10403094669)) (node (lf 101717107974297) (lf 119860458373196) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691792317210438467608) (lf 6493893502061884063756) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249067233) (lf 7674566193072293806102) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 188423) (lf 3309885) (lf 1153009475872096282) (lf 188423)) (node (lf 100616656707747) (lf 123154362925152) (lf 127557308317776) (lf 100616656707747)) (node (lf 125908377247941) (lf 9298194966416557129828) (lf 125908377247941) (lf 125908377247941)) (node (lf 811075) (lf 7010429358823966933006) (lf 811075) (lf 811075))) (node (node (lf 9961448981879765196806) (lf 3359083) (lf 6936804522011184791584) (lf 9961448981879765196806)) (node (lf 1062946280492531852) (lf 123152819290142) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 114912724082829) (lf 1022405086678351898) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 8191237152325639897102) (lf 1958115) (lf 1958115))) (node (node (lf 84022336846697872777953286) (lf 95665028186117) (lf 6789194543922755797030) (lf 84022336846697872777953286)) (node (lf 93091568025198314593337380) (lf 1026919678603984948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486623812) (lf 1022435875017654328) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800663) (lf 1153022669609173012) (lf 8523800663) (lf 8523800663))) (node (node (lf 52229017165851) (lf 15301910628) (lf 1153040264211398712) (lf 52229017165851)) (node (lf 105016045559963) (lf 123159664394326) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 6493929530858903093260) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 1153012774138593302) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1187975) (lf 3375437) (lf 101165404979226) (lf 1187975)) (node (lf 3288670245) (lf 918829986595848222) (lf 3288670245) (lf 3288670245)) (node (lf 15503794375) (lf 1022425976460066828) (lf 15503794375) (lf 15503794375)) (node (lf 130307497435301) (lf 7969669057857863204878) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9731956877) (lf 3219847) (lf 7305793446681575456800) (lf 9731956877)) (node (lf 97318524477583) (lf 9371783754641110941742) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966988943) (lf 1022421579755667488) (lf 14966988943) (lf 14966988943)) (node (lf 8389501005) (lf 5903633724897170210836) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825410069) (lf 1144013269854748677) (lf 114360350015526) (lf 3825410069)) (node (lf 846776247694688404) (lf 12214730806) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 52232775720983) (lf 140750239850558) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007707) (lf 8560181044298291658772) (lf 1007707) (lf 1007707))) (node (node (lf 52231030431759) (lf 954875280114745420) (lf 8560226102284798001212) (lf 52231030431759)) (node (lf 16980091067) (lf 139653010145376) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701915) (lf 6936696424625011425292) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 8560117995003019984918) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 8560172038198548529174) (lf 548883)) (node (lf 12013854883) (lf 116557293158484) (lf 127556100358206) (lf 12013854883)) (node (lf 105015844192430) (lf 8043744303011894837332) (lf 105015844192430) (lf 105015844192430)) (node (lf 1144037465621479638) (lf 7231952416195958210572) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 9597722763) (lf 3277145) (lf 8560289133987883630618) (lf 9597722763)) (node (lf 3154468875) (lf 14362001438) (lf 3154468875) (lf 3154468875)) (node (lf 15638012103) (lf 140752723230734) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243881) (lf 87970459942926) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14161191059) (lf 1089566) (lf 1153043561135718432) (lf 14161191059)) (node (lf 11879702697) (lf 9297978767246163886132) (lf 11879702697) (lf 11879702697)) (node (lf 12396716473473078722576) (lf 1044959919126413348) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856913489) (lf 7305631310497920057364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10404224882845061103626) (lf 954865384644313146) (lf 1153025970023153712) (lf 10404224882845061103626)) (node (lf 855785096552530086) (lf 138550948364346) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 999917328870719638) (lf 1022439175700070488) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14093884496544902398014) (lf 84672461881366) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 8560289131788860375062) (lf 7158066364012550996100)) (node (lf 15369314469) (lf 1026940570734198874) (lf 114362497499206) (lf 15369314469)) (node (lf 1613893) (lf 1144031961552912470) (lf 1613893) (lf 1613893)) (node (lf 141302345490593) (lf 7969930265536739541004) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1155211) (lf 3375461) (lf 7674593220167616217120) (lf 1155211)) (node (lf 12684976269) (lf 1008922871206674462) (lf 12684976269) (lf 12684976269)) (node (lf 1794251) (lf 1022408384944848918) (lf 1794251) (lf 1794251)) (node (lf 909411) (lf 7231952417295469838350) (lf 909411) (lf 909411))) (node (node (lf 12147925139) (lf 819750798618968110) (lf 104464611000356) (lf 12147925139)) (node (lf 12550824099) (lf 8412634130898297126964) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 1022425978875985968) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 7674593213570546450452) (lf 2056371) (lf 2056371))) (node (node (lf 12684894357) (lf 14362386518) (lf 8560145035292481929272) (lf 12684894357)) (node (lf 12416622761) (lf 13691125836) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509769) (lf 78074720927756) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227907) (lf 8560009908611962896406) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1237127) (lf 3457347) (lf 90170288537626) (lf 1237127)) (node (lf 127005875298467) (lf 1035953267547095140) (lf 127557845188696) (lf 127005875298467)) (node (lf 8412670172895966150788) (lf 1144052852273938544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859747) (lf 8559955861018387841038) (lf 1859747) (lf 1859747))) (node (node (lf 783705509597364358) (lf 3408241) (lf 101165807632416) (lf 783705509597364358)) (node (lf 1433647) (lf 1144040757645852702) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 1022421579353014298) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859787) (lf 8191291195521168441358) (lf 1859787) (lf 1859787))) (node (node (lf 118209782161559) (lf 837768495663366196) (lf 8560081975002093977638) (lf 118209782161559)) (node (lf 101716973740197) (lf 9371981916323250487348) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 1022421581634715708) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 8191201126827155750932) (lf 7986667575) (lf 7986667575))) (node (node (lf 34636831121423) (lf 15436144742) (lf 8560289150480558047288) (lf 34636831121423)) (node (lf 105015911211163) (lf 138552827412566) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388194831515674) (lf 7674521151578461880332) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244301) (lf 7231916392896497319958) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187973) (lf 3178833) (lf 8560136011600552755226) (lf 1187973)) (node (lf 7046832169) (lf 12080021534) (lf 7046832169) (lf 7046832169)) (node (lf 15503909063) (lf 1044959917515800588) (lf 15503909063) (lf 15503909063)) (node (lf 1062975421309026468) (lf 1153003977508569102) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10805715085) (lf 3441021) (lf 8560172043696106668064) (lf 10805715085)) (node (lf 105015105904783) (lf 119858445107246) (lf 105015105904783) (lf 105015105904783)) (node (lf 14966939791) (lf 1022435873407041568) (lf 14966939791) (lf 14966939791)) (node (lf 16980484301) (lf 7674521155976508391444) (lf 16980484301) (lf 16980484301))) (node (node (lf 5973155865) (lf 12214255621) (lf 8560262118987189125158) (lf 5973155865)) (node (lf 34638441930775) (lf 8412634131997808754742) (lf 34638441930775) (lf 34638441930775)) (node (lf 65427317907479) (lf 15235317828) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056411) (lf 8560226080294565445652) (lf 2056411) (lf 2056411))) (node (node (lf 1297054836638023696) (lf 981896877879017548) (lf 122058407919676) (lf 1297054836638023696)) (node (lf 2072765) (lf 15435956326) (lf 2072765) (lf 2072765)) (node (lf 69825498701855) (lf 87970325725196) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211543) (lf 7674692293861860409366) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 8560181045397803286550) (lf 1335429)) (node (lf 55528894308389) (lf 981902375437156438) (lf 1153049060707205182) (lf 55528894308389)) (node (lf 139650796011694) (lf 9298122900026426048596) (lf 139650796011694) (lf 139650796011694)) (node (lf 53332689952801) (lf 1153022669072302092) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10403045515) (lf 3391835) (lf 6493992592248802672672) (lf 10403045515)) (node (lf 1400995) (lf 15435874334) (lf 1400995) (lf 1400995)) (node (lf 14564335817) (lf 1022407285298987028) (lf 14564335817) (lf 14564335817)) (node (lf 13282160193960348811304) (lf 6789140487533087719438) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12013756563) (lf 117656670355486) (lf 6789194542823244169252) (lf 12013756563)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 15101206729) (lf 1022421580158320678) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510795824) (lf 8191075026037589147668) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550627467) (lf 1135009369739460666) (lf 7674737344151785357360) (lf 12550627467)) (node (lf 855784546461073558) (lf 963872582355566650) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348809) (lf 16846143582) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304358887615) (lf 6051252714582900473878) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 303109) (lf 3277113) (lf 6125039693076896153626) (lf 303109)) (node (lf 30239724216359) (lf 1144034161180262490) (lf 8560262136579375169606) (lf 30239724216359)) (node (lf 97926681115943860034904068) (lf 9298167939321234718810) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 141302345375905) (lf 8560262104693537964044) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13758505101) (lf 3506533) (lf 6789194540624220913696) (lf 13758505101)) (node (lf 15906349233) (lf 117655261069342) (lf 15906349233) (lf 15906349233)) (node (lf 1679437) (lf 1022431474689376278) (lf 1679437) (lf 1679437)) (node (lf 811051) (lf 1153022669206519822) (lf 811051) (lf 811051))) (node (node (lf 14295670933) (lf 918829990421299246) (lf 7674737337554715590692) (lf 14295670933)) (node (lf 33538661834789) (lf 9298113875234985246772) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134467) (lf 1044959919931719728) (lf 14430134467) (lf 14430134467)) (node (lf 137454121795762) (lf 7674638249566820237332) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 87971266199692) (lf 14630821978) (lf 8560172056890246201400) (lf 87971266199692)) (node (lf 34638710399003) (lf 119860995244116) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622493385) (lf 6051198665889813790732) (lf 123709622493385) (lf 123709622493385)) (node (lf 3416479) (lf 6936714444521079078934) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335879) (lf 3260741) (lf 8560036932408750424090) (lf 335879)) (node (lf 8486322021408760414342) (lf 1135032459483644004) (lf 17181769832) (lf 8486322021408760414342)) (node (lf 56630687883331) (lf 1022401787203895308) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731139018789) (lf 6124994650483552600078) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473615) (lf 3359091) (lf 7674692299359418548256) (lf 3288473615)) (node (lf 34637904994319) (lf 7527082325669036064814) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062963875027648652) (lf 15234973722) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1663147) (lf 1153040261392826382) (lf 1663147) (lf 1663147))) (node (node (lf 7896026202252887867526) (lf 12080701492) (lf 8560118003799113007142) (lf 7896026202252887867526)) (node (lf 99517816152213) (lf 837769593765707830) (lf 99517816152213) (lf 99517816152213)) (node (lf 118761551708308) (lf 15235252284) (lf 118761551708308) (lf 118761551708308)) (node (lf 15638143161) (lf 8191210134026410508308) (lf 15638143161) (lf 15638143161))) (node (node (lf 34636696870935) (lf 16912449541) (lf 8191210156016643063868) (lf 34636696870935)) (node (lf 9224218816401005428890) (lf 126458467762266) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 120410684874907) (lf 1153003977374351372) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 8560081966206000955414) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253521) (lf 3342673) (lf 7674728324857902694426) (lf 1253521)) (node (lf 12416524455) (lf 837769590141796382) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 1022401787338113038) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 84671925010446) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14027071633) (lf 3359103) (lf 7969930276531855818784) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 138550143057966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 999913480043151502) (lf 140752723378208) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7584211047) (lf 8559964871516177481748) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563877015) (lf 981884783251111990) (lf 1153049059096592422) (lf 14563877015)) (node (lf 93696104730989123407855638) (lf 8486529194683838267446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110882003) (lf 1022435875957178438) (lf 122610110882003) (lf 122610110882003)) (node (lf 14020088513050675347516) (lf 8560262109091584475156) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10625756950164884619280) (lf 112159246647372) (lf 7674728344649111994430) (lf 10625756950164884619280)) (node (lf 69823216705591) (lf 17046683760) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418591) (lf 7231862344203410636812) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326231) (lf 8560136009401529499670) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 90119) (lf 3244321) (lf 8560145016600784257046) (lf 90119)) (node (lf 1335331) (lf 981901275925528660) (lf 7969930293024530235454) (lf 1335331)) (node (lf 69823216672815) (lf 9371927886321861476428) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321431) (lf 6789194529629104635916) (lf 15101321431) (lf 15101321431))) (node (node (lf 1646761) (lf 3539285) (lf 8191291202118238208026) (lf 1646761)) (node (lf 12416589993) (lf 981886979388424222) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 1022420479036063758) (lf 7047028805) (lf 7047028805)) (node (lf 1071984270166999206) (lf 6493974567954688507918) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1812111379) (lf 3506559) (lf 118757993938976) (lf 1812111379)) (node (lf 1450033) (lf 1026916380069101614) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1022420480512458788) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 1153006176934510612) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563942553) (lf 12482723845) (lf 8560118009296671146032) (lf 14563942553)) (node (lf 101717107957911) (lf 116560715481146) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 1022435876628267088) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754468946156) (lf 1153043560330412052) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 1597575) (lf 3260721) (lf 1153035863883120662) (lf 1597575)) (node (lf 10773348927599102173188) (lf 1026938371845161046) (lf 8191291225207982391364) (lf 10773348927599102173188)) (node (lf 13356277955) (lf 1144030862041284692) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738332016672) (lf 8560145011103226118156) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 7453250302387237781643) (lf 3162463) (lf 7674584212968361459744) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 981896874993221662) (lf 11745452171) (lf 11745452171)) (node (lf 6107537483) (lf 1022431474555158548) (lf 6107537483) (lf 6107537483)) (node (lf 15638241481) (lf 7010555459613533536270) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801155093) (lf 125353251864606) (lf 1153018272636338212) (lf 46732801155093)) (node (lf 12282405043) (lf 125356405981236) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 15235072038) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 7231862348601457147924) (lf 974931) (lf 974931))) (node (node (lf 10805797013) (lf 13690830855) (lf 17181311024) (lf 10805797013)) (node (lf 1405154423445192728) (lf 1144016568390123578) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 103971162662587912732344344) (lf 140753059471464) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1153061709118423230) (lf 7010483406417541988374) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1613957) (lf 3473723) (lf 87971265249306) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 1035951066443415559) (lf 8191327260602071187536) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 1026943867859796064) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214162190496) (lf 5534689832924518449166) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 81604190059559036492267526) (lf 3539303) (lf 8191147090228696973344) (lf 81604190059559036492267526)) (node (lf 15906349197) (lf 1135026961187029022) (lf 15906349197) (lf 15906349197)) (node (lf 12249124496039062568972) (lf 1044959918186889238) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056429) (lf 1153025967741452302) (lf 2056429) (lf 2056429))) (node (node (lf 30238650327059) (lf 1008901983103090734) (lf 1153035864822644772) (lf 30238650327059)) (node (lf 64325524332597) (lf 9298167918430513791028) (lf 64325524332597) (lf 64325524332597)) (node (lf 1744981) (lf 1022425979412856888) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 7674674278363839266836) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022454295) (lf 15033171975) (lf 8560226100085774745656) (lf 18144022454295)) (node (lf 94905178115550791936065562) (lf 138552693194836) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272265) (lf 8559955859918876213260) (lf 15101272265) (lf 15101272265)) (node (lf 3211529) (lf 7674593214670058078230) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598041) (lf 3260743) (lf 1153018271965249562) (lf 598041)) (node (lf 3288670247) (lf 1144052852877934716) (lf 3288670247) (lf 3288670247)) (node (lf 118210990497987) (lf 1022418279878557708) (lf 118210990497987) (lf 118210990497987)) (node (lf 130307766132933) (lf 7231799294908138962958) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288604689) (lf 3252619) (lf 104464342564896) (lf 3288604689)) (node (lf 105015240155307) (lf 819750797209681966) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040730823) (lf 1022413883174158368) (lf 16040730823) (lf 16040730823)) (node (lf 7584194637) (lf 1153043559927758862) (lf 7584194637) (lf 7584194637))) (node (node (lf 3825410071) (lf 1008905281637974068) (lf 1153025969352065062) (lf 3825410071)) (node (lf 846777897163571364) (lf 123157516910646) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232775721043) (lf 1022435875420307518) (lf 52232775721043) (lf 52232775721043)) (node (lf 140753059381432) (lf 7674737328758622568468) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 34636696838159) (lf 17046741118) (lf 7969885255928744820796) (lf 34636696838159)) (node (lf 12685107381) (lf 126458870415456) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 6125039685380314759180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 7674674279463350894614) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286731) (lf 3227941) (lf 7969876227838769135638) (lf 286731)) (node (lf 11208532131) (lf 1035944471454072916) (lf 118760007204926) (lf 11208532131)) (node (lf 140200551866551) (lf 9298185946023162839116) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699612375) (lf 96766418878476) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1812045835) (lf 3178841) (lf 122056126218266) (lf 1812045835)) (node (lf 1400875) (lf 1135009369000722462) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 15234875406) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243941) (lf 7231844330904412749838) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10134659219) (lf 138547525812229) (lf 127554087092256) (lf 10134659219)) (node (lf 11216124826914795094032) (lf 7822239241346715402292) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192777) (lf 1022435873675477028) (lf 62128917192777) (lf 62128917192777)) (node (lf 2089199) (lf 6789122476433113088020) (lf 2089199) (lf 2089199))) (node (node (lf 50031738740763) (lf 918836587491065914) (lf 7231979457584931782704) (lf 50031738740763)) (node (lf 105015642841255) (lf 125356808634426) (lf 105015642841255) (lf 105015642841255)) (node (lf 999917878962176150) (lf 140752723771472) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2089087) (lf 7010456384819777716246) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3522869) (lf 122055857782806) (lf 1335443)) (node (lf 15369281699) (lf 1144031962157006934) (lf 127556503011396) (lf 15369281699)) (node (lf 14161600707) (lf 1008923971792142422) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 8560172032700990390284) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1207006482449645572) (lf 3473761) (lf 6936723457217891975200) (lf 1207006482449645572)) (node (lf 11879669901) (lf 1144026463994478622) (lf 11879669901) (lf 11879669901)) (node (lf 14698520779) (lf 140752723279892) (lf 14698520779) (lf 14698520779)) (node (lf 893027) (lf 8191147080333092323342) (lf 893027) (lf 893027))) (node (node (lf 10182981059645083369476) (lf 139646903238686) (lf 8560118002699601379364) (lf 10182981059645083369476)) (node (lf 12550856883) (lf 139650057355316) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 1022418282294476848) (lf 6107586627) (lf 6107586627)) (node (lf 111830139851395718072385586) (lf 6494001592850987663380) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684845205) (lf 14227767303) (lf 8560136028093227171896) (lf 12684845205)) (node (lf 12416639157) (lf 123158993305676) (lf 12416639157) (lf 12416639157)) (node (lf 12691792317210304249880) (lf 7010402336126691033100) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249050849) (lf 7969714098252183502870) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 319495) (lf 3350935) (lf 6493992588950267789338) (lf 319495)) (node (lf 127005338443943) (lf 1135030260460388448) (lf 17181573200) (lf 127005338443943)) (node (lf 7822338331541218279556) (lf 1144039658134306916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876195) (lf 7674512145478718750734) (lf 1876195) (lf 1876195))) (node (node (lf 96216999387275) (lf 3457387) (lf 7231952427191074488352) (lf 96216999387275)) (node (lf 1062952877965000844) (lf 1135030259721961502) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 130306155323589) (lf 1022407285701640218) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056431) (lf 1153029266276384782) (lf 2056431) (lf 2056431))) (node (node (lf 84023517438318590189256710) (lf 95665028186119) (lf 7231916401692590342182) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337364) (lf 9298185932829023305780) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623764) (lf 15235219512) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800631) (lf 7010609506107596963860) (lf 8523800631) (lf 8523800631))) (node (node (lf 18144022421519) (lf 15301640199) (lf 122058139484216) (lf 18144022421519)) (node (lf 103916399648923) (lf 125358687682646) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696389844703002698) (lf 6789077436038792790028) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326217) (lf 6789194535126662774806) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253511) (lf 3440973) (lf 8191183115727181119514) (lf 1253511)) (node (lf 3825541157) (lf 1008901980485435422) (lf 3825541157) (lf 3825541157)) (node (lf 14430036163) (lf 1022431474018287628) (lf 14430036163) (lf 14430036163)) (node (lf 1062977070778040516) (lf 82472901722126) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 10805715087) (lf 3375485) (lf 7674728328156437577760) (lf 10805715087)) (node (lf 105015240155279) (lf 112161863598126) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040730767) (lf 1022424878290599968) (lf 16040730767) (lf 16040730767)) (node (lf 16980484325) (lf 6493929535256949604372) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893717) (lf 1144013269854748679) (lf 8191291208715307974694) (lf 5972893717)) (node (lf 846777897163456660) (lf 138550679928886) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 48934106488855) (lf 140754334236734) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007675) (lf 7969930269934786052116) (lf 1007675) (lf 1007675))) (node (node (lf 1318945) (lf 954875280248963148) (lf 1153035866433257532) (lf 1318945)) (node (lf 1548469) (lf 15301738596) (lf 1548469) (lf 1548469)) (node (lf 53332690034719) (lf 7231844329804901122060) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293461) (lf 1153022669743390742) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 1153029266813255702) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1135023663256404052) (lf 17181425726) (lf 8338730055520019054755)) (node (lf 1144019321196298414) (lf 8412679184486756958292) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1843297) (lf 7674674273965792755724) (lf 1843297) (lf 1843297))) (node (node (lf 10403029131) (lf 3293529) (lf 1153043560733065242) (lf 10403029131)) (node (lf 3959775267) (lf 14630469662) (lf 3959775267) (lf 3959775267)) (node (lf 14027399365) (lf 140754333843470) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227529) (lf 8191075022739054264334) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403111059) (lf 245767) (lf 1153049058693939232) (lf 10403111059)) (node (lf 11879702673) (lf 9371765743541136310324) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 1022413883576811558) (lf 14027432137) (lf 14027432137)) (node (lf 62129454063665) (lf 7674566191972782178324) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10404368998033136959498) (lf 963872583764852794) (lf 7674728336952530599984) (lf 10404368998033136959498)) (node (lf 855785096552530070) (lf 139650460008506) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1777753) (lf 1044959922616074328) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 8191048005539336503318) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1089541) (lf 3522871) (lf 1153043560464629782) (lf 1089541)) (node (lf 15369412773) (lf 1035947769988956250) (lf 8191291226307494019142) (lf 15369412773)) (node (lf 55531042086981) (lf 9372081014206750490710) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345441489) (lf 114358605185036) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13758472331) (lf 3391845) (lf 91270202834976) (lf 13758472331)) (node (lf 12685025445) (lf 116555749425182) (lf 12685025445) (lf 12685025445)) (node (lf 1663115) (lf 1022418280549646358) (lf 1663115) (lf 1663115)) (node (lf 909387) (lf 101164599672846) (lf 909387) (lf 909387))) (node (node (lf 14295408787) (lf 837765197128482862) (lf 8560145024297365651492) (lf 14295408787)) (node (lf 12550824083) (lf 9371864822732938641460) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1022431476434206768) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 91269397528596) (lf 1859795) (lf 1859795))) (node (node (lf 12684894349) (lf 14362001415) (lf 1153025970560024632) (lf 12684894349)) (node (lf 12416622745) (lf 138552156323916) (lf 12416622745) (lf 12416622745)) (node (lf 15101272279) (lf 8190993956846249820172) (lf 15101272279) (lf 15101272279)) (node (lf 3260675) (lf 1153009475603660822) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1368199) (lf 3490115) (lf 8191093043734633545754) (lf 1368199)) (node (lf 127005875364007) (lf 1035953267681312868) (lf 17181638744) (lf 127005875364007)) (node (lf 8412670172896167501956) (lf 1022395190134030348) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876069) (lf 1153002877996924942) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3441009) (lf 8191183119025716002848) (lf 1187857)) (node (lf 26941189349391) (lf 139646433361950) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707800064226900869260) (lf 1022425977399590938) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859755) (lf 8560226076996030562318) (lf 1859755) (lf 1859755))) (node (node (lf 118209782145171) (lf 12080021509) (lf 1153018272770555942) (lf 118209782145171)) (node (lf 101716973740181) (lf 1144013269855240244) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 1022425979681292348) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248887001) (lf 8560136008302017871892) (lf 17248887001) (lf 17248887001))) (node (node (lf 52229017165839) (lf 917509) (lf 1153043562746331192) (lf 52229017165839)) (node (lf 9224227824150620029098) (lf 139652339056726) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825607806998102042) (lf 82472767504396) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260685) (lf 7674638250666331865110) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253509) (lf 3211601) (lf 104463939911706) (lf 1253509)) (node (lf 7046897705) (lf 918833285130780702) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 140754333827084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 5903651735997144842254) (lf 1892455) (lf 1892455))) (node (node (lf 11879456909) (lf 3473789) (lf 7674737335355692335136) (lf 11879456909)) (node (lf 105015105872015) (lf 123156980039726) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966907023) (lf 15235022880) (lf 14966907023) (lf 14966907023)) (node (lf 2072813) (lf 7969669061156398088212) (lf 2072813) (lf 2072813))) (node (node (lf 10268893333) (lf 12214902838) (lf 122056931524646) (lf 10268893333)) (node (lf 31339772698647) (lf 9298077847537477845046) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 1044959921273897028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056379) (lf 1153035863748902932) (lf 2056379) (lf 2056379))) (node (node (lf 10625756950164884619280) (lf 1008918475643289676) (lf 127555966140476) (lf 10625756950164884619280)) (node (lf 1564735) (lf 138553901154406) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 8191075021639542636556) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 7969840199041750106134) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 7969930271034297679894) (lf 1597573)) (node (lf 10773132748219717271556) (lf 981902375571374166) (lf 7674737355146901635140) (lf 10773132748219717271556)) (node (lf 1597507) (lf 981901274516242516) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 7674692288364302270476) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11476787339) (lf 3440987) (lf 6789140497428692369440) (lf 11476787339)) (node (lf 1532075) (lf 917534) (lf 1532075) (lf 1532075)) (node (lf 15638077641) (lf 1022418280415428628) (lf 15638077641) (lf 15638077641)) (node (lf 13282160193960214593576) (lf 90169483231246) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 14161240211) (lf 117656804573214) (lf 7231916400593078714404) (lf 14161240211)) (node (lf 3959857203) (lf 116560312827956) (lf 3959857203) (lf 3959857203)) (node (lf 15101206673) (lf 1022424878693253158) (lf 15101206673) (lf 15101206673)) (node (lf 13577312604388730732592) (lf 8560009907512451268628) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14698111115) (lf 1144016568389681159) (lf 114361021104176) (lf 14698111115)) (node (lf 1515577) (lf 9298122885732774887482) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 15571116136) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304358756543) (lf 6125039690877872898070) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 565253) (lf 3309881) (lf 6493974574551758274586) (lf 565253)) (node (lf 56628003282983) (lf 1026943869269082208) (lf 122059079008326) (lf 56628003282983)) (node (lf 125907571876035) (lf 8486529214475047567450) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214564909264) (lf 122055186694156) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1679501) (lf 3359079) (lf 6936768493214165762080) (lf 1679501)) (node (lf 15906250893) (lf 1144031961552699422) (lf 15906250893) (lf 15906250893)) (node (lf 44535388872717) (lf 972859989528608790) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 103363622961166) (lf 614443) (lf 614443))) (node (node (lf 7822230218758660702340) (lf 918829990555516974) (lf 8560181053094384680996) (lf 7822230218758660702340)) (node (lf 33538661834773) (lf 9371900851529957670964) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134419) (lf 140752723509296) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 96766955749396) (lf 8389566565) (lf 8389566565))) (node (node (lf 103364831690900) (lf 14630469639) (lf 7674737348549831868472) (lf 103364831690900)) (node (lf 32439015923739) (lf 123159530176596) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272277) (lf 6493920523659648335884) (lf 15101272277) (lf 15101272277)) (node (lf 3514795) (lf 7674584207470803320854) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204817) (lf 3342661) (lf 7231916395095520575514) (lf 204817)) (node (lf 8486322024707362447494) (lf 126452763590758) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12027664485213765386246) (lf 1022405085738827788) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 107598678076773038304280644) (lf 6493929531958414721038) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5435957263) (lf 3391859) (lf 103364830920736) (lf 5435957263)) (node (lf 34637770711055) (lf 6863008546213539004462) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027415751) (lf 1022439171539320858) (lf 14027415751) (lf 14027415751)) (node (lf 9224444023323630321834) (lf 122055320911886) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 963870386017198214) (lf 918833288956182580) (lf 1153022670817132582) (lf 963870386017198214)) (node (lf 103916265447589) (lf 112162400469046) (lf 103916265447589) (lf 103916265447589)) (node (lf 972894631594852500) (lf 1044959920737026108) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17181769944) (lf 8560145015501272629268) (lf 17181769944) (lf 17181769944))) (node (node (lf 52228882915351) (lf 16912523388) (lf 8560145037491505184828) (lf 52228882915351)) (node (lf 9224227823600260169882) (lf 14630649946) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126021967331868874) (lf 5903651734897633214476) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211535) (lf 1153018271696814102) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384593) (lf 3375445) (lf 107762474844186) (lf 1384593)) (node (lf 15637749927) (lf 12214255646) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 1022405085873045518) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 8559982882616152113166) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027202705) (lf 3383707) (lf 114359947362336) (lf 14027202705)) (node (lf 8781442908838841073806) (lf 139649654702126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074081079438) (lf 140754333990944) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523751535) (lf 1153003977911222292) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805780629) (lf 1008906381015384118) (lf 7010591507102250238000) (lf 10805780629)) (node (lf 93696104730989123407757334) (lf 9298194941127789690934) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 15235334214) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436586065756220) (lf 1153040261795479572) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1297089471455625232) (lf 1135019265344110668) (lf 107764890763326) (lf 1297089471455625232)) (node (lf 34638576082975) (lf 139654889193596) (lf 34638576082975) (lf 34638576082975)) (node (lf 12913288357932668993566) (lf 7674584201973245181964) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3244315) (lf 7231979443291280621590) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155655) (lf 3277089) (lf 1153025968278323222) (lf 155655)) (node (lf 2617548835) (lf 1008922873824018516) (lf 114361960628286) (lf 2617548835)) (node (lf 69823216672799) (lf 8412724216084984234060) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202833862871) (lf 7010555458514021908492) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 7379454317793767374980) (lf 3408215) (lf 8560226083593100328986) (lf 7379454317793767374980)) (node (lf 15637815465) (lf 1008908577555300382) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 1022425976594284558) (lf 5973352521) (lf 5973352521)) (node (lf 1044962122311188646) (lf 6789122473134578204686) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 3422724115) (lf 3539327) (lf 8191327234213792120864) (lf 3422724115)) (node (lf 62125695688745) (lf 1135002771931398190) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418185) (lf 1022421580024102948) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718439) (lf 6051252713483388846100) (lf 17114718439) (lf 17114718439))) (node (node (lf 14564139161) (lf 12483338298) (lf 7674692308155511570480) (lf 14564139161)) (node (lf 105015777091751) (lf 117660227125306) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631447) (lf 15235416144) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153060609606910140) (lf 1153049057888632852) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1204363) (lf 3309873) (lf 8191327228716233981974) (lf 1204363)) (node (lf 11342749859) (lf 1035945570965700694) (lf 8560226106682844512324) (lf 11342749859)) (node (lf 13624713411) (lf 9372081013107238862932) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 1153025967607234572) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1155085) (lf 3318163) (lf 90170691190816) (lf 1155085)) (node (lf 12550758563) (lf 1008918473160097822) (lf 12550758563) (lf 12550758563)) (node (lf 6107521091) (lf 1022435872601735188) (lf 6107521091) (lf 6107521091)) (node (lf 15638241449) (lf 7231916388498450808846) (lf 15638241449) (lf 15638241449))) (node (node (lf 10182836929063844724740) (lf 126452763508766) (lf 7231952429390097743908) (lf 10182836929063844724740)) (node (lf 12550840499) (lf 126455917625396) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 1022439172344627238) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 7674584206371291693076) (lf 974899) (lf 974899))) (node (node (lf 10805797005) (lf 13691314252) (lf 7010609525898806263864) (lf 10805797005)) (node (lf 1405154423310975000) (lf 116561923440716) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691792317210438565912) (lf 5534662810227242549260) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1148555359906676926) (lf 7231844335302459260950) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1105927) (lf 3506491) (lf 8191075029336124031002) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 1035951068658057312) (lf 8560262142076933308496) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 1035951067114553440) (lf 125907840344261) (lf 125907840344261)) (node (lf 827491) (lf 5903624714399380570126) (lf 827491) (lf 827491))) (node (node (lf 9961376916589078724614) (lf 3260777) (lf 8560081971703559094304) (lf 9961376916589078724614)) (node (lf 846773498378748044) (lf 1144034160575987742) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12249124497688531337228) (lf 140747555495958) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941707) (lf 7674728318260832927758) (lf 1941707) (lf 1941707))) (node (node (lf 47830836371475) (lf 1035923580733145134) (lf 122056797306916) (lf 47830836371475)) (node (lf 31339638464533) (lf 9371954894725486215220) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1022431476971077688) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 101165002326036) (lf 7852433461) (lf 7852433461))) (node (node (lf 18144022454287) (lf 15033491552) (lf 1153035866164822072) (lf 18144022454287)) (node (lf 94905178124557991190806554) (lf 139652204838996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101272217) (lf 1153002877862707212) (lf 15101272217) (lf 15101272217)) (node (lf 3227913) (lf 91269531746326) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598057) (lf 3293511) (lf 7231952423892539605018) (lf 598057)) (node (lf 3825541159) (lf 837765192095219742) (lf 3825541159) (lf 3825541159)) (node (lf 127007083520195) (lf 1022420478901846028) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307766132901) (lf 7305586271203111387150) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5436088337) (lf 3449251) (lf 8191210140623480274976) (lf 5436088337)) (node (lf 97318524510351) (lf 102266258800686) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027382927) (lf 1022418281220735008) (lf 14027382927) (lf 14027382927)) (node (lf 8389501029) (lf 1153049057485979662) (lf 8389501029) (lf 8389501029))) (node (node (lf 5972893719) (lf 1026919677798285319) (lf 7674728331454972461094) (lf 5972893719)) (node (lf 846777897163571348) (lf 125356540198966) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 52232775721031) (lf 1022439173955239998) (lf 52232775721031) (lf 52232775721031)) (node (lf 1024123) (lf 7969885233938512265236) (lf 1024123) (lf 1024123))) (node (node (lf 52228882882575) (lf 17046683655) (lf 8191246184813662093372) (lf 52228882882575)) (node (lf 12685107381) (lf 15033303136) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 6493974566855176880140) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 101165136543766) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548875) (lf 3260709) (lf 107762206408726) (lf 548875)) (node (lf 11476967587) (lf 1035944471588290644) (lf 1153040264614051902) (lf 11476967587)) (node (lf 140200551866543) (lf 1144026463994773580) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587355) (lf 8560081960708442816524) (lf 17114587355) (lf 17114587355))) (node (node (lf 2885787659) (lf 3211609) (lf 127553684439066) (lf 2885787659)) (node (lf 3154468899) (lf 13690830878) (lf 3154468899) (lf 3154468899)) (node (lf 14027399367) (lf 1022439170734014478) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498697) (lf 7674566188674247294990) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403094675) (lf 95666437472286) (lf 17181179936) (lf 10403094675)) (node (lf 11216124826914795094032) (lf 8412535051706494795828) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192721) (lf 15235055652) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718383) (lf 6936696429023057936404) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738707987) (lf 918836587625283642) (lf 104465416306736) (lf 50031738707987)) (node (lf 105015642841239) (lf 126456320278586) (lf 105015642841239) (lf 105015642841239)) (node (lf 972895731106496662) (lf 140754334384208) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093884496544902529118) (lf 7231817313704694988822) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597587) (lf 3408183) (lf 127553416003606) (lf 1597587)) (node (lf 125906229436579) (lf 1008926172224684122) (lf 17181474884) (lf 125906229436579)) (node (lf 14161633475) (lf 9298167937122211463254) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490641) (lf 8560181039900245147660) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1207006482650996740) (lf 3490145) (lf 7231871362397781671968) (lf 1207006482650996740)) (node (lf 12684976293) (lf 963886874261880862) (lf 12684976293) (lf 12684976293)) (node (lf 13758980235) (lf 1022401787874983958) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 8560081961807954444302) (lf 893003) (lf 893003))) (node (node (lf 10182981059645284720644) (lf 139647037456414) (lf 103365099356196) (lf 10182981059645284720644)) (node (lf 12282388643) (lf 8043699249423435006004) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 1022420481317765168) (lf 6107586579) (lf 6107586579)) (node (lf 2056419) (lf 6936723450620822208532) (lf 2056419) (lf 2056419))) (node (node (lf 12684845197) (lf 14228185172) (lf 7674701319752812838968) (lf 12684845197)) (node (lf 12416639145) (lf 125358016593996) (lf 12416639145) (lf 12416639145)) (node (lf 123709622509781) (lf 7231763265011608305676) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304291885280) (lf 87970996813846) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 581639) (lf 3547567) (lf 7231862351899992031258) (lf 581639)) (node (lf 100617059360931) (lf 1144037459110920199) (lf 8560289163674697580624) (lf 100617059360931)) (node (lf 8412634141899923931268) (lf 9372081021903331885156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 81373390077966) (lf 1892579) (lf 1892579))) (node (node (lf 11745239183) (lf 3285391) (lf 7674674284960909033504) (lf 11745239183)) (node (lf 1062952877562298508) (lf 1144037459110920222) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 114912724033677) (lf 1022408385213284378) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 7969930266636251168782) (lf 1958091) (lf 1958091))) (node (node (lf 84023517546404981246148614) (lf 95666572230702) (lf 7674638259462424887334) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 9371972909123995729972) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308434414017740820) (lf 1044959920468590648) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798679) (lf 7969840197942238478356) (lf 7986798679) (lf 7986798679))) (node (node (lf 34636831121431) (lf 15435874309) (lf 127555697705016) (lf 34636831121431)) (node (lf 103916399583387) (lf 126458199326806) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696389844703002650) (lf 7010438364923710062604) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178765) (lf 6936768487716607623190) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384583) (lf 3457357) (lf 7674692296060883664922) (lf 1384583)) (node (lf 7046766629) (lf 95665028186142) (lf 7046766629) (lf 7046766629)) (node (lf 15503777987) (lf 15234859020) (lf 15503777987) (lf 15503777987)) (node (lf 1062977070778040484) (lf 8191029986742780477454) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 11879456911) (lf 3391869) (lf 107762877497376) (lf 11879456911)) (node (lf 131404458762415) (lf 116559910174766) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966939847) (lf 1022425977802244128) (lf 14966939847) (lf 14966939847)) (node (lf 15906676941) (lf 6789077440436839301140) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825475609) (lf 1144013270459334708) (lf 8560226090190170095654) (lf 3825475609)) (node (lf 1499191) (lf 139650191573046) (lf 1499191) (lf 1499191)) (node (lf 65427317907527) (lf 1022425980218163268) (lf 65427317907527) (lf 65427317907527)) (node (lf 2072827) (lf 114359142055956) (lf 2072827) (lf 2072827))) (node (node (lf 53328528793625) (lf 963882479369502796) (lf 118759872987196) (lf 53328528793625)) (node (lf 16980091061) (lf 138553766936676) (lf 16980091061) (lf 16980091061)) (node (lf 69825498701911) (lf 7305631306099873546252) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326229) (lf 7010609507207108591638) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 7674737329858134196246) (lf 1138821)) (node (lf 1351717) (lf 1135023663390621780) (lf 8560289153779092930622) (lf 1351717)) (node (lf 139650796044470) (lf 8486466160781729382484) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332690018385) (lf 101164465455116) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11476770955) (lf 3342681) (lf 1153049058291286042) (lf 11476770955)) (node (lf 3959775243) (lf 15033171998) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 1022399588717477908) (lf 14564270277) (lf 14564270277)) (node (lf 62129454227497) (lf 8560009904213916385294) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12013723795) (lf 1105950) (lf 7231871364596804927524) (lf 12013723795)) (node (lf 97318457376912) (lf 102266661453876) (lf 97318457376912) (lf 97318457376912)) (node (lf 15101206733) (lf 1022418281623388198) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488510992464) (lf 7969714097152671875092) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12550627475) (lf 1008908580172857402) (lf 107763951239216) (lf 12550627475)) (node (lf 828762948696850582) (lf 7896161328929044070458) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332287348821) (lf 140752723837016) (lf 53332287348821) (lf 53332287348821)) (node (lf 115457101795695841518534718) (lf 8559982887014198624278) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 106501) (lf 3211577) (lf 1153049058022850582) (lf 106501)) (node (lf 8412526037914533249156) (lf 119855828041818) (lf 8560226107782356140102) (lf 8412526037914533249156)) (node (lf 97926090784102505085681668) (lf 8412724223781565628506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 8560226075896518934540) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13758472331) (lf 3424613) (lf 8560036935707285307424) (lf 13758472331)) (node (lf 11879620749) (lf 981902372551442462) (lf 11879620749) (lf 11879620749)) (node (lf 14698504387) (lf 1022420479572934678) (lf 14698504387) (lf 14698504387)) (node (lf 909355) (lf 8191183109130111352846) (lf 909355) (lf 909355))) (node (node (lf 12147957909) (lf 11678031918) (lf 7674728330355460833316) (lf 12147957909)) (node (lf 6863008549520194945170) (lf 7896161325630509187124) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 1022435874480783408) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 8560036929110215540756) (lf 1859763) (lf 1859763))) (node (node (lf 12684796045) (lf 14362402902) (lf 7674728341350577111096) (lf 12684796045)) (node (lf 833265998702641304) (lf 139651667968076) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564384969) (lf 8559928838321111941132) (lf 14564384969) (lf 14564384969)) (node (lf 3293443) (lf 6493992586751244533782) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1630343) (lf 3195205) (lf 8560027925209495666714) (lf 1630343)) (node (lf 6715398561535624495238) (lf 125353251962980) (lf 127558247841886) (lf 6715398561535624495238)) (node (lf 1630279) (lf 1022398488668962828) (lf 1630279) (lf 1630279)) (node (lf 59930430971941) (lf 5682272792713718054926) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1140973581) (lf 3457393) (lf 8560118000500578123808) (lf 1140973581)) (node (lf 34637904994343) (lf 1144052852273938462) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062963875027697804) (lf 1022431474957811738) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056395) (lf 1153035863346249742) (lf 2056395) (lf 2056395))) (node (node (lf 819738705199775878) (lf 12080685108) (lf 7674674288259443916838) (lf 819738705199775878)) (node (lf 103915996995749) (lf 9372080995515052818484) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307415701) (lf 1022431477239513148) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248886969) (lf 7674701299961603538964) (lf 17248886969) (lf 17248886969))) (node (node (lf 52231030448159) (lf 1089648) (lf 7969849227131725791292) (lf 52231030448159)) (node (lf 9224227824150620029082) (lf 123159932829786) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066907) (lf 8191029985643268849676) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 96767089967126) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384581) (lf 3244369) (lf 8191210137324945391642) (lf 1384581)) (node (lf 11342766245) (lf 1008905279020367902) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 1022398488803180558) (lf 1646665) (lf 1646665)) (node (lf 65427989127239) (lf 6493947546356924235790) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 14026940557) (lf 3506557) (lf 108862389141536) (lf 14026940557)) (node (lf 131404458745999) (lf 125356003328046) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845455) (lf 1022439171941974048) (lf 16040845455) (lf 16040845455)) (node (lf 1941709) (lf 82473304375316) (lf 1941709) (lf 1941709))) (node (node (lf 10805780631) (lf 918834388467810358) (lf 127554489745446) (lf 10805780631)) (node (lf 34638307581975) (lf 7896161326730020814902) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 140752723673156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 118757188632596) (lf 2072701) (lf 2072701))) (node (node (lf 1297089471455674392) (lf 1008918475777507404) (lf 17181409340) (lf 1297089471455674392)) (node (lf 34638576148527) (lf 139653412798566) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938719) (lf 8560009903114404757516) (lf 52232909938719) (lf 52232909938719)) (node (lf 3277079) (lf 103364159832086) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 114359276273686) (lf 1138823)) (node (lf 10773348921001831055364) (lf 1008923973201428566) (lf 108864805060676) (lf 10773348921001831055364)) (node (lf 4765294659) (lf 1008922872280514644) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315920) (lf 8560136003903971360780) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13624270987) (lf 3473755) (lf 6936714450018637217824) (lf 13624270987)) (node (lf 1400971) (lf 16912449566) (lf 1400971) (lf 1400971)) (node (lf 15638143177) (lf 1022420479438716948) (lf 15638143177) (lf 15638143177)) (node (lf 15638257893) (lf 8560027918612425900046) (lf 15638257893) (lf 15638257893))) (node (node (lf 7748434236364146507923) (lf 119855827861534) (lf 7674638258362913259556) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 117659824472116) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556937) (lf 1022425978204897318) (lf 123709085556937) (lf 123709085556937)) (node (lf 974965) (lf 1153009475469443092) (lf 974965) (lf 974965))) (node (node (lf 14698373275) (lf 1144016568994218042) (lf 8560226095687728234544) (lf 14698373275)) (node (lf 31339772813353) (lf 981886980865081402) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287332425) (lf 2097379) (lf 53332287332425) (lf 53332287332425)) (node (lf 140203773386943) (lf 6493974572352735019030) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1155205) (lf 3359035) (lf 6789122479731647971354) (lf 1155205)) (node (lf 56628003266595) (lf 1026943867054456839) (lf 17181491270) (lf 56628003266595)) (node (lf 117111747289283) (lf 1144034160576168026) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976446263456) (lf 127552744914956) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1171471) (lf 3408231) (lf 7231916398394055458848) (lf 1171471)) (node (lf 12684927117) (lf 1008926169741606942) (lf 12684927117) (lf 12684927117)) (node (lf 12249124497688531386436) (lf 1022435872735952918) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 109412288176133264657432618) (lf 8191201123528620867598) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1237015) (lf 954858787440328750) (lf 7969930278730879074340) (lf 1237015)) (node (lf 29140480991253) (lf 8265105214304626065460) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 1022420481854636088) (lf 14698569923) (lf 14698569923)) (node (lf 8389566549) (lf 8560081965106489327636) (lf 8389566549) (lf 8389566549))) (node (node (lf 103364831690892) (lf 14630838362) (lf 7969930289725995352120) (lf 103364831690892)) (node (lf 94905178124558541550665770) (lf 125358553464916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622493337) (lf 7231790286609372577804) (lf 123709622493337) (lf 123709622493337)) (node (lf 3547567) (lf 90170020102166) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335889) (lf 3162439) (lf 7674638252865355120666) (lf 335889)) (node (lf 8486322024707295297670) (lf 1135033558995271782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 1022407284762116108) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678076773038304280612) (lf 6789077437138304417806) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214731789) (lf 3424627) (lf 8191201133424225517600) (lf 2214731789)) (node (lf 91277957943850287122169894) (lf 100067235512366) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966989003) (lf 1044959918455324698) (lf 14966989003) (lf 14966989003)) (node (lf 1941613) (lf 127552879132686) (lf 1941613) (lf 1941613))) (node (node (lf 963870385950048390) (lf 918833289090400308) (lf 103365233573926) (lf 963870385950048390)) (node (lf 103916265447573) (lf 116560447045686) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112082825364) (lf 140752723607612) (lf 117112082825364) (lf 117112082825364)) (node (lf 17181769912) (lf 7674728321559367811092) (lf 17181769912) (lf 17181769912))) (node (node (lf 34636696870927) (lf 16912449543) (lf 7674728343549600366652) (lf 34636696870927)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (node (lf 1126021967331868826) (lf 84671790792716) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244303) (lf 6936804516513626652694) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646737) (lf 3424597) (lf 8560172040397571784730) (lf 1646737)) (node (lf 11879653541) (lf 12482723870) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 1022407284896333838) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563297027211302) (lf 1153006176531857422) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 8191291205416773091360) (lf 7674638256168252850316)) (node (lf 8781505959783715651726) (lf 918829989012013102) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159822) (lf 1022408385884373028) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584210991) (lf 7010456383720266088468) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416393365) (lf 1008906381149601846) (lf 7674674293757002055728) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 1144014369366868022) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 1022439174492110918) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065690684) (lf 122055723565076) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 15100813465) (lf 1144026464464650316) (lf 8191237178713918963774) (lf 15100813465)) (node (lf 69823216705583) (lf 8412670172889455689804) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195735) (lf 90169349013516) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277083) (lf 7674701301061115166742) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p38268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fca51eca3d1482021a9e8c069043e4f3e40587c48f931f2409488cf0fd54f362d6931580d24c5444948778f8e239443b480d91ca20329e5c0f1010d4f260c38086a78f49a439f86af0ef11e2e3b7878aa78b0f0c42485d4a7870e6c1c9811502f205629e0c7730e1a1e9a9dfc7730bc21b3c3d353bda73a178c36e85410a7e0a7c9ddc29b006549c61f49270a7730cd4199934ca6bb1dc4387935c9093212442788a2a76f1dc438387a2a76b1db41fd9374a53b188c94e8898a7371d4c9cd53b3852a08723c2c76f0f094ec607c82029113239c44453af8a6617729d6c0fd010d4cae4278848906720cc461c8d9118523ee3b683fb26551e4647d883f0ed21e4439383bea7574a8447653a98e320c1417d53a78a5617a42e653a58eda06342f685d0a74723c445553a18e921c043c7539f84aa0bf29cec6d30e6a178a9cdc14906fd4d2e457934aa73312c436e5397829240029cac4a909a14e4e24c8086a6a312b429985e2a4c31dd493083db24c60ccc19a9350a723201c9c7d31500d149863ba86db054e0aa4930538d900a20e64728838912b225441ec8a710794e2e2958576a70716bc9c147c18dfa1f02466c6fd0f1d1afe46686bea69f1dd439c8333066a4d3c2f253898a7e00ca9c3c775033e17842ef86db0e720f723ddc7bb11dd4cee3b584a50dd64cea9c2c44b09a11f063b588af0f824d2a9c1c5310b194e0639c855aa6ff1dd4207870f0f4d4dee37b937aa6fb0a741f4937b817a0b323e0c8990f1e1f0438f88ed0ef14de647e8898a6971dac2e885cf0d6a4d2a3cac7690f294dde239925ca6eb1d343c948af8ece23ec47f87c10f7623b444d93748f7b1ef4457531780d24c5c1d353758ba2173c35787210ef14dce08a815ea6e31bf43a6878ea6df165c2bb536d8a6a14dc019536b8e0a1da43a684050f214da625a84b100654d9e3b4877926cb20749b1c7690e921c043c8467f8c9219fa9b0c64f0e1211cc344535f89524d023c1c6eb0e7e1e0a9aec40f0f454d6e20887a2a6b309f413b866ea6af193c329825891971f0446586be91431ef445053558b7e021a99ec77526794d4e478889aa6a312e49a7c4b700654d3625784ab00654a6e94d889a91832304480534b8e4a1e3a9a4c6510ca600ca437c8d910dd4d1e38c934591de23c44695343a4ca23429a0c6f725dd4cfe252876926754cf61f5878aa67723fc3dd889b11f61f0447687790e42173299cc6fd266f1da43c853358c9a1bc49775333817a0b2a40ed32111f51efe3df881c9183239c4605331859e4cbe07a8316a65b02f4167532b86420efa994c29106420f1a3c7c7690f1d4c9e2e684c3264b226447e886aa6472264990c8fd11d9206e46c881aa63f095c385825aa63b043409e531b80aa095c38592c0a6330e94034931790764c5646787c8a627010c13b820d046d4c461c483b6a61f015413c82e904ad4c363f3930b91d6200a089c0df03e5044608981110e754c2619383d4a60f0c941ca53058e72162a981c57b0e754c0698090bb04ea431a980c27104e6435a97fc11d0aa2175c2a152fda5fa442424490faa5fb122c2439100a5f701040bf8086a5b31a0424992d8a5f34bbc36e877303454bde13c827705914bc697890f30902440297ad2f508f611e487652f5a1ea120487552f3a5e643e423c90f2a5e711fc24290eaa5e3122424290eca5df1dd414e86dca5db1c24975c4a90db94b5e14c92d6a5d3099413990b6a5b3015496c52e7870e0ba420952e580aa09ec04352e388261c3c20b52e184e20e82787c1ab035e3c3a96fc5d90db94b7614c86f7095a1b7296dc8eb10414b6612d803108e94b5e38582fca5ab015c2498086a22b445438a9102a5a73c7c3ce8f1aa5a343143ce90c8a59f193c966c7710e754b2e1b583b6a59306940d4836aa58f0d741db52c5836206d41b5480b91d6202a960c27725810006006800104394b0e0c18202a5830154106825aa57f03d407b90c09c0b03cc07c8e04a57b0ba402a827904b9217e474885ea577190431e81ff04024ae628f8086a56f1d9c95985d10782226439192b58f821e064768780a5671d9c41f88470f821ef447688a10b9e174439086af0f014ac63b4874d080e1e5a957c49d010d4ab639f87690e96149c956878111da1f0441f88db077e1aec39652ad8d5a1ac439683bf2557237c4738842a55314cc940c7730c024a02953c07b0b914a9629385970ae94a8e3888502a54323f441f529fa512187a94ec8fd11514a6e3dd88fea4bf497c2f252998ed20ffc38282910f2a49f41e15297864e0daa94ac5970c3d19b6326866ca5271fd447287dea5231dcc25685e2a51f04ec0de526b8ee649aa946c4970eb94a2e0c683c6a513499445452878efe1ac41df5285888200ca941c7730a72182c940c4b30bb949fe3b985390c1612cc2f252798c9a112c33952758ed249fa420c76924f21f04476927510821eec47f927f8f261e5438f86ab0ef549d61e0872324e949f647f927b91e2210293cc769107e23ec1e087270f2549de18e83bea4eb0f0c358877aa4e71da444c889b0f821eec47688ff0ef21aac3c75271853a0f62937c18d0522173c39583c6a4db0cb420d526b896614e42f252698ed614a42e652678ed606341e1526591fa23ea931c5e30e720f6a930c5e324bf14fc2a08032a4bb193c38582550d11) (ReplayFast.packedGroup 6 0x239602a940091c70a149ec48e18ed24c8246dc03b276523663b593a691af05e498848cf8dee4cb2464c3f72651231e3b49374917b069c78748b78af64bfa45ac281258d0f0e3b683c28cbb191c32e41278072049a33dc6490cf5088e01d8222843f00ec10f42218076088210ec03b043910de01e8436887300f421c40ad806e02b2054c037015102ae01b80aa815f00dc057414f8096053a0a6c04b0299052e025814a825700e409540c580920312064c0490191031e02480c6819701240654245809a0912123c04d048d090e0268242825f00e4097443b807a10ea112c03b044909260268248825b00e40964129807204a222fc04f08bd1186027846088bb013c22e4463809e118a3c9c7690f2522c647888b4905323f441447cb91fa1f2a453c8fd11791ed646787b490b7233c42d4817919e205a407c8cf101d1f5646787d490f3233c4634825919e20923f0c8cf0fc12196467887890c7233c43247b391ca1eca42cc8e510b1205647288148feb23943fa47e991ca1fa2427c8e510c520d64278834905b213c41647cd91621f32445c8b11115220e458888290e322c443846bf91b21afa211c8d90845229646c88d69057239c415487f91ce21fa42ec8e7116d2136426885c912f213444b487b909a21ea434c84d10d1215e45388c89097229c4254827914e209a40cc8a7103120464538810864723ac191485591d6215a3d8c8e90f61214e47488a4902723a4409472d91c61cb2428c8e10e5920a646d872c8847214c21147cd90aa108a3e5c85108450c8e414832280d31f3403447c58f9601a23e1c7c500d11ee63e18068802b1ee400a47b58f6a00523dbc7b700291ece3d98014a8cb10d43748743098a029c16782170cc5226e2fc8401031a0f04395876907861af439386b70f2e23fc478889b0ba90efe3b683be878f1db41e343c18eda0f021e2c76d07891de63b387788eff1d9c3bf47978ed21e5a2e8c76b0ba117563b585d48b9b1dac2e645cf8ed6173a2e9c76b0ba5197e323865e8cc3191c33046638c8e198a9f5c05327d54df637b937ca4e31dd493853c18c1e4f0298dc27726354c7e02a931ea6b319349ac531d80824c729b9c05326e54c263ba9308a5b309f496c52bf81e64afa12bc05504ad096602a825884b7015412d425f80aa097a23ac05708e91e963b887a48f471dc43d147a18ee21e823d3c7710f4d097602a825c8bc31dcc2f045df8ee6177a1eec77507b917963b985e48bbb1dcc2ee45e38ee6178a9d7c773275d1e263b78788842b194c10a44318ca210c2344c64f0d110566029815882b7014c0ad415f80a6057a0aec05302b9034e02880d2827b010409e415780a6055a337c64d0cdd19c632686708d0f193c34346858c9e1a12341c64f0d0508de0218236889f0114227444d808a1132229c04508a51146022845088ab011422a43d58eea0f521ebc77507ad0f663ba83d887b71dd41ed46738c9a19ca3c3c76f0f0d2e863b38ba0a6a31dcc9a85439808650e29cec77327394d5e02a9356a8c710242fd94528f631ec400a517b81ca03a4867409f81a6027404f86dca2e345ec38a9170a8c311d4328842d0e75517e39d811f28b1517636a82a9054e1ceca2dc53b0a7a00caa2cc6d528b14fe60b6803d27f1516636980a5269119f6380867ca8af014402a82fc97431dac3b68ba098771934337875f05025112562cc3b0be617ac5624c3b987617e4566545580ae1642a29c7030e921e5aa28c6530daa08dc1654c4b8c8e1924625544f9d8a0b648b2543b876250eaa26d257228e196c915544b82a65102a24c5b10ec14fee2e293faa88f05ec0bc8760a88b1d743af8187076d510e25484fea88316e42c8543f8a661ceaa1ed43707360e4c9e1815328770ebc043543980de008c11b543780a601541cd5435a08a3ebc0ec8e92a86717043ae483f8ece20fa9d1c6490e061d44a1948efa74623baa19c2410cf91e463b38790a85f0104022942e8f031cf437387670f0150c639e86e70ef71d9c3bd542f8b7a1582a16c3e70082010c94b477d8ece1df293bc29124ed50ae15586dca64314ac2fa85ce8f231dec9908790a56b17d43c7483fa56a20fa9b2c76726ca1dea9fcc54727f150a62be873aa84f1b6c26c5425866e1ceaa11c76d05220fdc1df52aba5561cb2a10c04100860c941d68368a83f098c69453f3a7e601a2a0ec06927e602baa0dca39283314cc2af4899913223f4454861ea82f4c9425f54158b6a1d72a09c5b10b1522e646c88b8a82316f42ae47db809223a43ed80c6a81f1dc43ba82ed0831503653f840716b1502e380867a8f8f23943e3806890ef144c43b8068a813074ca03ca6907fe29fa9e7c069279e0872a02c8b711ce23caa01c7db11d22004089540185d209629ffd3db27b21d829fec88d0fe323a43f853fb8b8e021a9ecc18327b1237647888dd0e591f263e48068a7c707d49f187f4a7f34fdc09492db911e1f9e47587e68fa31f4496d8310a7ef120c2d653f580d202a49f9d3df0f894fc640281fca7df040c0a653ed97d62f5c2fa8bcaa7d705ec0ab53e99072208a985d30b0fa120c64738830a7cf1d1446fc8e711be1cb2448c8e511214f9647487daa7c7239440253e1882e0bea422c8c310894f7e47587d0a7bb0dd498c53db830a4f6607c8086a7af015c27e53d589361d729e9c7d111d6)) (q (ReplayFast.packedGroup 6 0x31c3fed6190fb906560858195029a1fd43fe5619a7be02aab0bc737072d585699b9613a4fa0efab08c27f046d4d1e9a38778abc34da4af055558bd65552b07c0f9258558360e681632bfa042c3ef87f502994e4e0229392ac17033c20c5609895253d2b03c5390b1958163559336ac07501432e56018e4e0efaaffc0db01b24302afec091018d57ee07380dd1d093c9601c803d00763c92afcc4871b1557de6bd8d230cf23652a07c0ef05da503c04f55f58712057234ec7c510ae1a72af9d45b0b194e9e24693a6abe3081c10e55efa512188aaf6c7752b5d57ae14e83d8ab57149cad555d1865a57422a6c5270a9957a60bb815cabcf1c24af2c2530d11578e3f387f2abc31c2436e55df8e0a1e5a745c1d91d15577618d955aabb70d1c6f455d9854655f2aebc26f271d56063749580abab1f543f555d380f60c5aae8c40b05460f72191c3230f85573e2168542ab9b129426255cba71e224c2d455c9a8ba0f52ae3c25507355716375877eab8704540ac55c18e4a56fe35a85ccab7b0eb4acd55bb853a0fa41ea55b9920a23dcadbc7950f261aac38f8778ab6b05241bd55b3881a1e8a933c29124cd56c62008b90ab5f0cb439d55a39146228499589052b4556b638484730d05231e20388c6ab570c6c46f55a98d7a0f1aad3c8ff24f64a2aad2c4090f25568e20087950f261adc39383c6ab431024ace559f87c223aaacec7050f29566e1928366ab331cfc3be48f18e1e23c2acbc32f04b156561fe82912515564e1d68760ab230ff414888a326564a2aac7c325075a0d92ac6c2990599562e14c82feab130a6436e5587831a0f12ac2c5290b9d560e2de875cab0310d4331557f846a0daaa89c3e7064e544caac557d87ce4c22aacc3e72ab155ee193945d261155e609d8366aaef09fc18b5575879a1ceaab9c4a5274955c6120939aaadf20e41d3556d8ef220743c9556b8a2e12a4a7fc70929fd55a635c85cc98171bac6055567812600caab2c23506d9558e3759492aac31ab43bd555f82ea055aaaec2350cdd23063a6889d1142237c48286b3256120ce46093a286f320cc1bc555b8c921d4446f5559864e0f5aaabc3f9174955564578792aaa71af42e85551831a0f1c35e93a4aa9f057c9b9811707ad553641488ecaa97039c9c8d39103e55526190939aa9a353442bb554782921d4c9b7c52726dd55160a4938aaa871b6c166554182921d4c9c5553f86420f02a9ed2b3078154ee0bd815caa7304ec2ad55378a62156aa9ad3230ba14fa621f855886234fa4188553380f6148aa98c32706cd529e1f494a69db3409c0e68ed8aa5f0b0436e552d82ee055aa95c7e70f8554a611a95278de219caa92c6ef08a1548e39f9477264649a2930c19f24c1548625694f4aa3f1bd4a8ec3f30f15546e38886dcaa33149c2a55517853a0f52a8ac3270e75544e1ed82a30835544647f87bb0ef1543e373873d0ef1543605e84d8aa170a749845509854e541e154936caa0b04ec2b0550384560b22a75c52929d5540625685dca9ff11cc27c54fd8e7e1d2c2cb94f10c4153ee21a84bea9f310a422654f78e0e1e82a7ac6f7017a135a939d2730b9a1abc35a8779103a1e3aa79c74711bd53ae39f948d24e6173447f94eaa9e322ac45487bb24ca53be3bc86ab0f1d53b693285cd29d71ad43c754c18c9e11cc29894490b625302a74c69f29b9539e45085cea9bb1a0c34386c10e164d64a6e8256a9cb14cc2ac54e3903a1deaa70c70b0d05537e44188f6a9bb083433754db863a53661f094d6a8d751ac47b54d78ef64eac1e054d5886a152c25f94d390de2202a68c88b0e59533e3838491093e1a0aa66c5310ab1532e0e29006819b0a9406682fea99309f412b54c791ee1de2a62c17f076d530e1098256a9831cec2c78117295552fe39f9476a48b165c92254bd886e213403454bb8922124c3ae54b98f76221aa5bc6ef088e19b2a5ac76908020c743cb94b391ba23faa58c8a10e59507621a941ca95f026c06954ada9521d72a55c17902ad52a614486a8a94f0a741ed54a587ce0f6aa51c285076d528641387c4a93f0a8c1ea549da9261742a4dc31d078152663e28827061d4f0e37493c2a83b50749345497846a0d92a4ac8ff26a649a2a49d3230ef55246299948f88961562a46d3530f764bfaa45c4350b2e149c3a1854aa9131fc43dc54878a2e12a49c2c6ef2709521628b84a909f1520e25288d8a9031c3c3d0547f863a0f1aa3ec65d28f7152ca3cc883117551de3758778a8eb1bbc225866ca8e71bb43c254718dd6519ca37d3230ef151b625985dca8d71ef430f54698de61e12a33c52b28c712942e654538e1a18243d054519d32073c739543f84e24c62a1bc2870d5150762a5887f1139502e08a8156a80312942e853ef8f8a209c18853d98b22162c29e8156a78f17fc9e2c5390bb94f0e21a865ca77b0a441e353b38e1a1e822bac8890ae90306060935a89f71b3c27d53a7884a11d29bac16f26314d6e3d887b8a4d31294934533f806e5072996c77327794ca63b693c4a64f1dac993526f87fa49ba943c767250d027e028809ea6431934a285311a86e4f0a97fc767278d497e3b9925ea58f1b8c99f52638eea498a945c76d251549de3b494628cfb192433e4f0f8ed2514a47ec773287d23c63b8935a91d71db493b48e980964fba473c6492815) (q (ReplayFast.packedGroup 6 0x40c0a54d75914a227a6b8cd711aea12046c5541faeea507c689578f869257c2bc6c17102d2329abc5c0eb2f13024c0695787808600fc167577b8daa1cdc3268653059a0b24b94977aaf0b20ec1d3578381be5e0604680a8aeff19343299610aefb03a406d8c88aef70d9c11b577986922ce2bbbd777193e0d0464d577786860d1c682577584de09a467f4d71891212146b853cf840e4f3abb9d7730f8531b606f80e718d958de3e387c30fa61f9cb1b57738fce04babb8c0ef2edf0bb418b4d3b86c25d72640c04d0092320268acd151a7609946944d1584e609a468a4a45809a2914694574189225d0264bcca30ada325abb1c0df011a5d8abb6c10527f15dae6c387151a715c8e03997229ac332842a38d60aed3059c2b593fd829a4ff42d25767963a2c9421a8b1aaecb4f94062576381525d8698581f4aebf20043f8814aaebb1934329972e99db196c676575b82c60532bacc04f009632e29f7c0e527dd5d5e39a858f09c61632baac7370c9e194c12d825908220e52ba9ccf52ea3361c30e8d90ae9f1af42e9574d8c9a194c1418236a8fb1ba421a947cae97142421a8d709aef35dc2a38d96ae9333b42a38cf2ae8f17a4ba2c52b0b9d5d0e039807d01ee03f4990485790ae1f12ba0c64f0ca2160423a573fa7be02a2b9ec495089d5ca60209728909b01a4426843aae77125407b84cf0a45350e326864f00e201bc3544a499a06196c6a14a458c9a193c51f8a450d1a29220fdc7c703f55ce6a50830aae6b061c04382852e695cde98982faae6b0a0416557338e6e193c3298081030e09641cb5731891e140ab97c281046d5cb60b482692cdd364e6bf8d930ada330ab95c289076d5ca6087809526915c9e326864f2e4b020c04086a8ae4701f407c80f326415c86451932b07815c7e0ce819900655c76051811b03454c5698a85a4a5c31f1441e92e0ae371b0436482feae33084c19b5717a6265c56378866cae2710942285711896613fa2c4c5890e7507ee40281faae1f09ec12d531d82ea4c72b86c333054e0f52a64c68929921a0ab85c673050619b2b84c6ef088219cab83c6f7059d5c1607a80fd09a95c0e07984d6ae0303b4a5756ff895a17829a7c739269d5bf629585d4adf710343d356f9829240b2b7bc4352d955bd63a69336ade700b411b56f18a621ceab77c74b0a5649caab1d56328cd5bb6a71878eadd705dc0ac56e9a646174ab73c31b0ea620a29e8c26f27a15b963d49468adc7141427c56e191ea229438b534f8bca12e49a756df8a72162ab6ec4730b154ad63a592b4a7e31f1c9f856db8de20b32b6cc68b0e2d5b5e93293a0ac3b0a6c14f961ca4d717fc93556d5896613e2410c5ff2a010c3613980e10152208418656d381c20c2c0548821a7be2082b68c32d07a95b3ea7c844d084a162ab66c8b9113d5b2e32e84bf2d9321c445d528d88aa126494656c78c061e82b62c49908a95b0e24c844ead831a7c3b156bf914223dc3bf437b8e461c7c390883111120dec2bb839d0b2a1d82b5ec7712d770c9439d56b98dfa1b942848716ad6f17ac9d056b58d160c1438c56b3841a095aa83c7392cf6541c1ed53958a2e4e52b58c2350de20b22458c8b111a55abe0c296ad81f6080ab55d265266d5aa6195813306cd5a9e37784d109b219b407b86a70d4a021ab52c2d1059a08ac14f8032ad4714cca9c56a18d1a1972b4fc3ad260d5a763a0969b87c21deab4cd3430f1d5a5e284861ead2b14e4948555d8de25572abdc7752af520d639f877886ff4e8c12088c5106a0dfaa61c6a329861a22b49d68702f605649f596918afe0e3e1c7873aad1f148c0788502ad1b0764b0c568b81b2071c0f95689868e0872976d2ed08e95a1e08c81170e755a1625487112b111f8e009800b018e117443487e2ad0700b401480ed02ee034c1278156ad0305ec2c281588257151c081812aacff1a2435444db89b61b1c269567d86520cbc1db567b86660a9c1ed5679824e59de1d0883d0fd9595e23c841f0252595c21b42458cf20912b3ac031089e59ce11696718de219ba975c451089a1bbc97548139026090c16980d28ccb1994266844eacdf037c01b804b02061f22b36c6c90db6135ab35c18301da4e4ab34c3610279140643487fa89f713ec28056678e0e1e9a9e8c04d0076081c9e88245102620243dc8695043d1f6621b884d0fb11ff604587fd01894f5624e93d4accb03f429155d38102574ab31c14b0022090ab30c70d0db9597e18b8285050e1d92b2ec285062d596e25693aea8871c34a2156598d821b3c26b55898dee5622b2bc84d0fdd4f4601d86910d1a4f429adc0910fb54d1e371934685c311fc3e34293810a0c5a147c4890e2a0b7c170828f052603749ad5655864a0e4ab29c70b04aa1a12b28c6c70db60b22b27c6f50f155936136803b009605949c7564b80ba017cb24c83d0745591e2a8873aac8b12a426b564391862142b20c11b0e7558fe0818128ac7b1fb441e83a6ac77084411b563980ca0184033821d10221fb43eb9637824e002c054562d80ca018400680112c5958d6377866eac670e1439d563190221f5ab17c80d0fa602a2b16c0a92baa04a2b15c105025158a647496278fe658963f38128ac4720443f6561981165862b10d3df0fb9587e37886dd056219baaf1c1272bc60532b0ec32b0065586e04580c8ac33) (ReplayFast.packedGroup 6 0x5c261f69708b0ff122cc3f55198e7e5462be3c1d92f8d5fbe3ba97eea7c7042c9f157ad82c65eb2c13c269304d5a3606b968c8fc703743f1566f82c659bab45c16f2d150dfe3a8837ea83b1d0ca0e53218d864c82c51c70729915bd637e96f4b12705ecc49587b82d661eac3ac49530e95ee60b597b8b1430374afe445f890a117ac40c64d2d7558c60b39630af1f098cbc7568982d204a2b35c2892cd504ae0b3812a848b09a4122558384da5a223e5c7ab2b05192e32587ca8847192c21147cd8c961f32c35c2833101199624e8664b0971254c35581b87e21e2abf8c4af30955f7614097dcafa305d4bf8579789325f42bb2c27d303557c613195f0ae471b0cb9157438d865d0ab99c6c32f2d59a60bd9732acab05fcb34561b875a5952affc0d72c3557ee06e95feabeb03a4afd48e982f257d233ec7490cf9239e0b088e891cb1d2447348c984f2239245bc76d1191207e21488b6861f036c1879765103d5e260759788b13f1eb4a3456b384ee5acab89c48d2e254c6e106931a8147590405181a29d6f07340e88eb6b0db1034b685511aa225bd2195c32b30d94ee69a693b9032e0f6a9ddd4e32de94b6e0b692daa65b02f432684ad265a136436e8199033a11049dd589da65623e43be589ba5420efab84c235119e5c2414f829b00660cac099836ab13321241e25897a5361e5ac4ac6ab0d6258529e4c2852791624e1c5857f02b562461c3930e8b4f1134b1a84508b47168c03285a6b11f1bcc3c545558aaa1ceac46c711295d622e02581670f8d6226134865b040e087ac43c6c709fd62162da8590b1071c4427e58818cd208dac3fc27502e61f1a21bc03d10b21f1c004c009086d61f607794aeac731b4436d8502ac5b58b4b1c587b868e04ba985d30b03f961e617986dcb0ef1b0436882c8901b0194030880cb0eb011407b84cf010e61ce012844e904b209440352af850e4abac38c0a301421b72c37c0fb0a4561b61948032b0d71334335844eb0d303ec0e1586781ee070a3edc7db03e9619637584a5097d54563ba9514b0c70ca41959368b0c3529c977985f8336065c9a4585da68a1c6abe3d7cd02165f1a180d3e50fe2031c005814a85f30c0436882f8b0b7192437d88cab0b31a7cb2958578dda1e2ac2ac22d04295496a9284d689a7134c26b86ef2e25614e47a88b90cc56146196949ead4319443268450a5131b84b504625919a4a24312584f8a7218342ee584d8dc65a72c25c0b7053e0292b13c1032c4d58fe0b0963eb09305e41c48156b08f4e3c44985aab08b13ec9d3980f09521c2427f5843889a603c21384f8b0834f7cc04583f8c62080ac1ec63704051fe61d187f9029560ee32d8b24b0735f4c23a5641823a5902c1bc08b306d49e63779278b04f0b74c13583781ae02aac1ac2b10db9601620f9804b067081c1215831807a12049c7535b83ea4d6c4005761aec202aac17c491010d60b601b80e72fcb058cbf2582b8c66080ac14c4852721609e33c8248b047126cc115825868e0e9a168c49f2c490b1e16386c905a1608e0c280fb2fd960860a7981f8a021182c0ec7f710c61172be3d293029558960c297c68b5316a4b12888eb0371a0412d5819883e1172c0bc49908a160562498474b02715ac2d25811ae2a08dabafd75f03e5603e212848d0899603624b85c8b017038c25e80aab013023405558078c225efac02c47b08b94f8e0b181c527c60532c01c289010d600629985e2afff0614bfec0ed04055dd60b2827502960e943fcc83d0ff1589e0b096272ee9586606b9618aff709ec1db57f98d8e140abfbc08b01ae031abfad68702b15fce40181fcaf47040cbd157f1821a056296ac3810e7524be14192d48fb71f6c400492d925e24b404342e1809e0b82bf7c32726055fb600c8021010d5fae1088336afd3005c00f808686a70d4c39d57e780f601f41c08351076d5f9602597e3838a4e42bf0c427089d5f7e027841f29792036033962d043e203440787d30fd602a40058128afbb0d4c11b57db827a0d5439d57d983a25d6abebc51d27f55f569d397d38e121a12b15c1692c55025e04b80990db922562c197c8800f00e40fe8803100a1f9c3e38007025116b62d68895074d5f46334844eaf9f039c06e8e86af9b0764afe47c980721f22be5c03902da121c3e4445f883e19e422f57c982f6570abe3c03f01e6021abe2c4e109da1b72be1c49b0c6a148abe0c479083e117421b885510c15efe38687a6af131c44bc457bd8c224dfabddc61127650fbe1f7964e85e310a422942e785ce0bc436e56318ada0532056c0ad2c6257c2bdcc105068e049ab24d6490f895ede026847f0cf21f14123c819048d5ed60188236af6700ec0b3804b0916575abd8c163021607149f1814aa5b704a496d85a48b0f161c08c8158af5f04549f557ad84da0dcc1d052a780fe4a9abd5c02901a55ea6131820704415e9e14482810cdd5e9629885b10ab958a60b0810303ba58a2bd1c1f5261a04a2957c0fd255d4bde97b88e5072a096abd0cbe30d1a2f92bcfc09b2691583606c960caf2f1b54bcb579d875a5d729eec16f27b95e6e028806b06060c5aa06d40d172a2dbc1fc8aa0a81b50341fd840114f9340e2008a72993b5ddc6818d3f06923272bccc0d919115e5e167977f05995e5638a8cf0af2732640b68cf2af2312f407180aeaeeb)))) (q (q (ReplayFast.packedGroup 6 0x67b629c95ec9597671456559eb8c1e65e22bac575120167a636882ccac0b58143bc59e7833a12e42f259e58e0219fa970c27125c123ae1f088eab3c70c74aa6969cb3c31c343d159dfa6465612ceed2a12b0d676e0de81c3012a068acecc3fd3151499e1fe9266b3af067ca5359d58c1a642ace9c2110e7564e6197993886af0d5c39d59d1892a13e2ce7c20332d9673636d85e2b397067c93f59c9808601041b559c788e61c24a6459c5831a17e4ad185ceb3873e0c92a8547245d6706120867eaad3237c9a99568b37f17d4a7559bd833e5bfac4ec6fd268d5aaeb5588ec91d7627447559bb8bf253aacdcc4930b2165262c685910e621cd429e853b00ae6522cdbc4ad309d66d6307990a852701fc149502b8ee21c3c96e4edb9db6073481559b38c1e4ecacd8c60d0f416526ca486dcb35f2124ac259ad864e0f9ca4f50e59d8640040e690e4b35712a426a59a985324deacd3c3ed064e0a74c3088cf04564ee2cd2c18d31e15226a44814cb347636ca6459a1b22a1362ccfc185040561b614e986cb33b0a64467549f881e527accdc325026e0eac1b359998e0e1a0accbc49708a922b645288acb32b01140218672b32707b40dc59918d1656b2a0ec5292839663e05c81c2b31b1504948598b82fe04f2cc4c1550a7a047acc3c6d30e7566162459846b3070c9ca2e94a4b3031654cb8597f8e121a0aa4bc3ed292d65f6195873aaec705c4bb1597b8d1665c2cbcc4b30bc165de282863eb2eb1ec43e752178e2a485acb7c68b32dd65ce2b488deb18f0944c635971875a1d8acb7c39d0ec565b601f804103755d860e29760a94b0c9ca52596b89121f1aadac71109fd35963a995b49ac335846b259698ea219eacb3c68b2ca5659602a80570d11658e36d82cab2c30fa4ca7595f8dd6657625284c2b2b7067c95c595987d24982cabc20d072d65561f39260b2a7067c93559518a16037c38d86b50985653e0cf98f2aec3023406f976090e704140934853807200f42a745fd8bfa214c43958d1b1a21c62c93c649324d1ede40c87b6b18b0cbcc62594d896618042f0594b805e00c4a125949854a0a840195479a8f2198aca3c4350e86191c25286e5117221bc35f93c30e2612faca2c4b9096e0cac019822b06c9650e1f680bd2cda4deaca0d6c92b9964fe42985fc8e5b152c441872cb27b14e439d593b8bfe5b7ac9cc331006562d638884b30c02630415098b4b26f174cc9ac6bd078564ce38884b30db964c622884dab25f09541cb592d8de6606ac95c71109f16266c4c98f09087210c2e999298d72237ac93c74f11bd646e05e98f9323562de19498b6b24b1c1c3425923821e04f235dc76d113a228c46f932b0d760f1ac90c497089963a6b8498e8b23f180cc60591d816606fac7cc3ed03fe04dcc7c591b8dee1b44b2c97072f0e08c429059198c125efac8bd1111d2e079c7d958b7853662dac8ac6c70db60b3ac86c429321963a632686f12a5263a4c8659138542094410a591189b61234269590f808600fc163590b8e1e10443d35881aa525574c40842932156436a94955d321712642264c0d8dca1b8460659098a2e5912c83c02f03456416b2081a2b2070b1c0d5836cb203470425e8e16b1ff06ac16758fda18a40f40ee8f9eb1f708ac16750df83560d8416350d59d1a079c7d34e919f5a079c7484fe99d123e8c0f390de9d7f0454c244eb79d263ebc0f3910a9cc33adc7fc81d51cc13ade0e881cd1d7d397e72f90d51f42079c7434e5f9d6e3fa40ea8e5eb1f302f40e14f1b9dd63c6c0f38e46aa170f94a8558f7881e63d615183d8b1e7177c2f087390db60f6ac76c743086a63b4c78c52931e1519645c886f28c963c625285d2b1df20a445958edad9a198ac75d84902ae04dc1b358e9884e1b72c73c42708a5639624b8450b1c71bcc9ca58e19d7a43740e68ff6a50b1bbc33692850cdd6146205985090f7109c226451180d221ec28858df8cde19c424684250dde1132c6ec1810279636e02b84710065636613d8258b1af1b3c2f258d58d1a3142c69c50509b5634645388d0b19f1c4417d58b5b16a1772c66c5290ba54e26217854283431dd41ee873b2c8206849c45359a6b20962c65c4db09ae01149a65285845e4a12a81c29b2a0563260bc8158b18f1c2c17d96b50d094c261519308a903181ca4058c58542093c10a58c38dce1cf432f58c1b17e5c7c2ef85e10a8212e401958bf8a7e12dc2ee58bd895a02f4c5dc6f709b154d625295352a1d62e6018842d314562de1158214b16b1cd436e52b9864e529a290c521257162cec5987390bb962ce2f085dd0a7e0d94115971eb1630a7416455b3ab661b44c3653a98e16594c12a868b2751626e47686b7313562be14e96d0a65317e40c687950f261adc35a8725265162b628b9608b1571dec40e88c6904314e441058a7865a0f6ab08c6f72e0e5844166549d894a5272a71d4e3266d0de63a8824106f2629ac54d69d2756567ac53c68d2745629619694a6800f05a400345ad82e616b2af0c64f2bc157263ba95c881471b5c05155118dc654429ddc6e327755e8e0b197a28b5305b42d457df88f25f7a3fcc1650ff102b613180acaf6f09a4bdb57db82fe5f6abcdc06f2f355dee361977aacf305acb3c561f8c9a587a460c769118151763ba945ca8c3015ca305327894a4c9a937c76d24dd) (q (ReplayFast.packedGroup 6 0x4cdea5f94052b011e463c893370e46584a99bd3370e3e1e42d77c3fb2de96bb6371877ab5d71ba439e877ab5d30ccc15383dcb5cf110c2af5ae5a6f249942e885cf0d6a1c943cb5ae38e925bb2d70c52b0bea1d2c939593d812a00cac4dc77332796256c4a99fd31361dead6fd25d04aa13d417c5add808601041b45a3d8e0e6664d1e8684b5b73aec7f681cd21b14f3e02693ceb1af635c3d35ad9831a561c39585ceb5af14ac0c685d4a6671bdc9995ad5a75650c2d69c06f00d60c5ad68d10f0f3a442ad05da0b113d6b3e302858ab25f64bc20c5acd895a1342d61dac327856b2e47994beb5930ffc2028b58b58f0f7ca185ac5880e2d8aa8cc435297e537ca8c5ac3a80a52fa609c40533f12ac6932936a955f304c55885f5155d304e2fc85fb182553b69bc94ecb58311b427c59cd833e6734a524b018dfa1c145805211a422074c76e5abf8be65682d5ec81d0f296aee37388348a9b165c2a65ab987fa0f0ad5bc3ff0f2946268c48ebd05b2457aaf3da1108e653fcaf3815526d158063ca87930d6e5802d5ac6db09e20c0ad59d50f11e621fc47a886f0a5210d4a9198650c2e152ab02c7532c091a6e293869ab56314a421a854e8d37165c2a544c5894a14a437484350ed2191cd469269283a227c44e88b910de1afc43f93c3098a12fc380854f04de1224071816d0d35650621a99412b016abe407883ab55b142c26380e10e350c26184850b0e356aae21a922aa82f1b8421a84a524d21424a0b53b58e9a4ed2cdfc74b337d6aa637e8794b54f149c2cb94d18eda0c840a4875329a16a96ae993b0b547062c2ea54678bee519ad50c3212ab56a7e0c69a94b3bf677c41a5a9da78650143bd5a9b8d1a1efaa64c46f29916a663a699ba91f71d3447d526fa6f24a8493759a78dee669ad4bc6e310696a56c789a93a64652facd3d91b334d6a46027804d33c9625e41a85ed33bd23862fa989711c1215e2de87608d37215c34d5a8f8a124a7ad46d2692d9a5602d45c1d31dc16a2638684f8b50f1bf42fd874b0f1d6a1627c9a83892211d2d40c8ab0e821eeca3b5905887e62f2aaac4e90db951be37587250e3e51bca3154c7b0e26412457d5d52c7d1aae457934b2aaa1e54450871f0d56531ad3fc09b0345600e24e9802b4fb3b940e69034b4f717bcd3cc74b119953ae2f594eab4ef0c6c3a388dcb4eb17acd39c795291a23fad38c81d297d69be0c280870922126c27d5a6d8a6216c42c65a6b8e421de2b31c61309f14f3e13193ce8feb1fd440a9662b4d3022c0625a67892e011402880ef279169962bf873ab4c7081cbdb5a61a78610d4ca05a5f84822fdad2ec76b290614aca585a5b8f6a1ffc0c95a598dee0a741f488cf017a112c11693b909b1695e09d836ab4ab067cca65a53883656ead28c5f728e1693e1f3813b2a61546e151951ab48b630ca02950eadb32294b6c561d87da04eca949a452afe110cb0e5a4d82061f22d25c4a50d7d69261f89856b48f0f84596489b8802226a96ec77325b95bbe2f596ee8fc711ec3f15a138c0a684aac0c7432b0167963a499e4a7871d0c9e14c0d8dc63032c49c119312559ae028966aafbb0844bee5a3587d6067cd1a9262851f1bfc1475a458de20fb409d9529046a0b3cabf844301660caad21c1690f91181e30387a0b4831bd43c248438a52210a813c5f1204d1e963d092e30f4968fe0a49006b47b5accc6f5a3b8c1e51b2ca8c0e532a168e61f88788a9a7534c2625a37a6a62362ccac3f9078d1bb63769994b46b1b1c3c55a339156187a3dfc6fb0e2d0b8e3df82e2a60b1dc439d8593260a05ecd18d68702ad210e1fc8842b45f1c5c26182732da5508e1909422abc7040caf15a2d97ce17ac5ee5a2b8966178aab2c13b2ac968a614d8256b44f109422755a9a4f64d4cad45a258a121b9438d5a238dfa1c5ad10c0df27215ad641281f2a84f509c9bd53fd82ce4ff29aac55f0ab611249aa56b1aaba5ad4b5855a9ab521752d0fc6e70cc56876227855eb4371b3c26c53b586421db42f58529276968660729390b42f125c2af5495a92a1e5a994c4330abd226e44d927d2651685629885af2a71241e9958907108e228429585f50f2e1ad42ea5a138a6216bcb6e5a1188e6164a321c6010c8523ee19083fb312a1dec47d99fcb41f0a6417e5a0d821e6372b21c6492c864e8ad05c8c327451cb632384350e5955ae302956ab41302d425784d6b40f1b6417f5a038dde4d34d018032adb70a74b6d5a0582ea056ad01c44109a164ce3b99932b3fb6254a7146ad8a521ab247dc8ed0d6e4a8447d59f585225aaa460c31b118155a601099fc90870c843b5818d0d76210cab456ab907e0efab02c5f733e91ab6b0286ad0d665aac3bc598d82be4dcccc65a01853661aac6dd8db0d1167fe3718778b3fb01b409e48c18bf22302aa6c6472a9a543a460c8c10b9d5376236843083f319b4c0794dc83ef07dc02e81f8b3f75a1c0af58c78542631a422c8b7108a4e8acfcc6fd2a2167de14c96b0ae9f1834b6f5569ae9e0f1a9dad3b52ad2240435988deaf5f11ccb6e97af0b2567d61fc83210eda14a40c686bb0baa4aae35e86b925564a2ab02c76711ba237c47f88f32c094bfe47992fe8d770fe4190818d0d7567ce94d92b4b3e31bf495a55698ed61e3c480956911fd67be18e834eac2b0ffc38282912c29) (ReplayFast.packedGroup 6 0x5dde0868156984f1e1c69f83392a1a19343298375196e309c0ab808102ea08dcbbb4c2786721e1c69f864d0ca60434bbb974d046e357404286791aaa6d7c3b14a65a7ca20040f9499f80a60154dc4496f8f0e19343619b3736de50e44b78c9d0f1629941f08c27133d6dbed9b951f36de2ff2d9bdb510f0e1b5439b864d0d860d941b3821717e26cdc345951f17fa1b9cdb998c3059a21741828bfb11aa6e2e37d8718b66f1e1c39b83670d861d8cdae878b0f0e1cdc1b3813b178e19345f88365042e1b4c3618bfd266e6dcc26c8bb6b5bb1cdcd6e9b369a375434327865305a6097cdc584152e96346adc5c2d32a1a1cdcd295b89996e0dd468c5b87810602141db5b83b70635e2dc0db8119dd57e6afc848b09123612afcd5f91b296e1623f847d1b296e0e6c586791a416e06671867919f134ae6958da4b6ff156cb5058538dce1cf4c29950eb6fb193c329970e9adf35bc32d8d089b071b0c3c54d2b9a5619e46c1478797f61e1cda58d9cae935d2464c5a5f99da33e2ba5da5f15f9309e36a87370d8663fc1ed4787aa1a193432782890eb61d5cba59727295212741db9b7d0f0e0d846118737258a1912611c6d50d860b3a3c3c7570d866df43c382892a1a5c9c3268d4336a64e4cba5875b0d161cd439b92cb2822085c6bb8c23348a309ad4ec74335396df66a19b5305125c9c9c987352e9654341db835f28221d5c3ad9b7cac2f1b5439b9616b6fb35dc5e35a5fb4be2dbadbdcb9507ee2dbaba5d74b17f56de6326864f29516dde5fe9b75b48e2e52db9c9e90082194c3288133016600cad4ec6e7353935de6bb8cac995f0d741664c7b995e31ec0e68ccab6e302cc1675b6f93ca1b2c36987370d86691cc308b94b6db06d41655b6b80fa6da60408202b6cf06143b04d4184da09c46804ca19a0e35041a38ca0b6cb18dcb575b638daa1b0c1644d319a02196c6985b61899e113adafc64f0ca2161423a4d1d99fe196c68e585fb0be0f72daec5573699585ec2f83da91931cdc3278653072a2324b0b4ced99da3382c6ac1b1034a5162627d8d5189d6cce326864f366559e61a39678b69f17a4a385b41850624bcd9fc49f2cfd6cf63298651369d6cce5a7868d16a56b1e3618784ae8703ac043550daa1a0eb45fd9b4b13c6279c4f489e50c9a2fc4d9f950d2eba2cb4a8f8bfd075e0ec4d9e87570eb2344c6ca821b36be2a84d999ac728765d0cafc9b5cb6671cd4da0858f19f2235cd995ac7b69619345f886e1091a6b1adafdb4b1b2a193c3268bf10dc26d7c6c093a7358d6d7e5ea856d0ace33146d188d72b8618cc6b48cdf19f207245505b5d8c2a0354b918cf902e24fc2d9ecbfb369636945fd950d2a3e2ff43268bf1165a1d143709b4b0da61cd432794a90eb6127424c9b3d172a0f84a7a8bb7353a15645e35b3d93d22794d9e5b5b863a0f841a55b59863a20a2d9fdb3f36af547c3d75b3faa1a2fecda58da52e972fac3268bf10da61cd4361864f29521d6c24e84990ab22f1cba59b3eaa1b54346cf5b5584fa4d5ada9c64d0c9e6d0e03f807d0d516cfe2688bb6aa1b547ca865ac78c9e2fdc37d864d17e21b4c39a86c30ab22f1cd618bb709a2141438b88d30f76543aa86cbfd17f66cfcda1864d0eaa1a2c36987350d861b8c5f89ac70ab22f1cd61950d176d6b1e39e868b0daa1934361864f358d6d463278bf6b58f10cc24c865d0d52217414188f3358e0b22d57c3a3355e57c2da1c64f0c9a6cfc36586d3050e50dcda1849d092613f2da7d71f27396d3624b96a0b69719343278bf10d1a2fdada4c1ad026a06dca2c5b478e2a34f2d9fc6cb0da61cdc397864f2a3e1d7c3b19b450f5e171431a9b3eb68b1d7c3b185b50f5d6d0e07783170e6e0bb41758392b6831cd431986390b155daebb58d9caf2b33e4bca8ce4b67f18aca3084f8b67b1b2c36987370d866182d9dcd0f0cb635cad9cc6d30e6a19343618651092a125c26b855b08a55a260059688b66f5aa40599348b66b1d8424f9436b66735a40e981c91922337cbcfc1152f3d6cc6326864f04fa1d84d97c49f0d5144be1a18347225d6cb63269b22aaf76724abd5b2b82d207ca9e5c49b27956ca62e793232b316c9e887924d0c364962d92d10f24aa187492658878d82621ad91c5312bd96c86378869f0cdd6c7e2d8875cb63b17b42e85b1bb2721ceab63c7ab2d8d5fe636097f8b633145c27d5b178a7254023cbc4b30f2d6c5638684a90a0568ced199b13a6a61eecd88d4630e4251dad87c70732c96c36248849b09f124be021892eb61712cc9d759ed80a6015c2c957afa4fe14e4cf697ae9ed3159c7b45b098a2e136ad83c32f0e7568f634f9a3cb60b067c93f8bd0ab4b1004ad2927d2779129e25385d4935726ac4d780868fb7022c3ed555f821a557ac17c057305d6c0e254843f29b96c060cf92708e5b1d0c3965aff8a725ebac9ad1e11ea2151c8f752b7b26a4adad7ec5170c796bee0b793f0b5f31c143c85af78a3618faaa4c3f92a91241e2999a3a8f2f1c3428143c78bea14ac48395a9078e23fc35b8796b5eb12a4ada5af3891e11d2b55c31d0e825aaad78c74b0bf61e5acbec7730da612e4cbe59878ee6661c2f25ab98e921e5aa79c52929e520fe41f83c4ac27198c42e88f3286150161489ab8898f570c0de44c1898e1abc260538da71a07f2558cab111d9))) (q (ReplayFast.packedGroup 6 0x1440229b3d37226e3c36586d30e6e1934361864f0ca26184a7a8b8f08a66dcc09a934918f20f7c61e943111da4994950960108022a6a61ec64d0c9e30f444d8ad0b52303240f6863f0bce4e8448188c3352257de6b98c9300a26e44dc795f901925d4402286d30e6a193432894f508a66dcc2a29539026a4d240499b1926425ad4a0f9b832bee039c0b893ccb7271e74c8c5b91810a01bca2f5b8f8da61cd432686530ca208dca7a953908a56dfe0278047190e1234a2f5b7182e2352e0b78d4ab6ab123427e5b4784de4fc2d8cc03b006e317a9adc0c9038e4d6abccc26126ae507ab81c0e72f31326e01c803b1935517e02287350c9a1b0c32896a1089e156cd0481352691324e02880450e6a1934361864f0ca212349d3971309ea113c2c6855b3412205a064cd73192633d4064805101da328ca2f817d036606c4b81582b8d1a2fd2b81c0450da61cd436a864d0d86194416682cf2e6609fca9c808708a6125426b545f994603b436586d30e6a1934a2f855b2d425c4c24a982b09f1328e0768c67830a18e410148158126026c0e040c999ea324c0648d7318ce6dcc651863b0c662054d8c4ca398ce328ca2fc73501060614dbf4ca384061934328807f28bd319edb884952d42328c6334cfb99d63384b5a8ce3040e040404980eb19321cd439b8cb1023e0ddc0d7881319d21f9469f4c938192324c67d52fb85124beab46c3632e99517ea2f844e9b4b6d1c6d2545f8da61b0c07d9702992735cc02286d50d86324c24b945f2d1a03ecdb0875f19465cd2b46c6c336ba6dcc36984d701e60614da685bd0405517edae9b73030a6d3436986c328be135c2de966b81e6080aa2fc49711d26d8436a864d0d86193c35482830595324e6b9875d0ec259ac6494ca380a232320bbc1612bc503260648cf51ae619343289b91092a6d84b50844f0976517c635854501f602fc39a8ca31972014c0bb8c67371d328ec1b87d30fd25a34b1f8cd5034a328aa2fc64d0ca2125422796a136c203ec05f80450a2e6d5402b87350e6e1cbca2c81350ab66d7ca2f5b919ae602fcdb880bf0d961b4c40a84fcb7131f5405448158d961b4c39a864d2e2613fcba0855a819335ccdc4881501916dc60d89b70902b205436984570d9602fc27e59098e6a156a40ac735092a03ecb509909102a156ac84c64d0ca212542279b6101f605f43619908b71f60f42ad5a4d82c26932c84d90904056d5639a8203034a06142ad587f8d961b4c27e48e98c9a193ca1b48158c6e667a064c64d0c9e1944678849536c25a842278c5d097600dc04580d701561f4c3e793e501920b4c40a9b5519c60b64a1b8ce4902b1fa44278545009233e423f881519e66d7464c963f196223a4673816b04ea1f1a474c8e9304f0e2cdbe48e999f211fc22b9b8119c6118c16e856311d233aa40ac47f102a012439a859530fe156c6738d3b19c209bcc458cb1021a557cc24836f071633acc138ce2b71b36442b68cc0b717149c2a75b898da6115c36580bf0a0a13f2db9c7350c9a1944229844f092e156adb8c6d30c9a1b0c32884d708a6113c0389b3918cf04d463353658dce1cf49b25b6f9b4a6d1c6c65b618c9a194424a9b60b6a336646be85711981364e6c99b510ace15ac65c5b519af615c465f5b4b82ee570ad9bc053022a5b2ad9ad7f7366758840545b318da61b2c27f5af38e6a64f602980570b1d635613e875eaacf0144ab3585f8cf22e3a40bc10d2691090e0b2837504860e9440b883a9a33014468c58258c9e1944d795777a7be5e02b65c6530ca200fcc9e56b584f20bac9ab553d811a0384054550d900a20e40b5826d3049526637496caa7c309cc17052bd811602a26a9c2ed295d34fe1a481269a63013413487c29a5f003405447f581961fd43ef4d1b8e6e0ad41b3977e8487099c1ba8242990b0394b5a830a98f31b543619b7098cf0104c6a4c27b6621d7a347cd2f038a071c63c430f861e0fd46138afd18ce1a3c36a873713ca2a841fc985f1729319e36586d500a201541814c278d1e0c3c2018aa08d1f54345b7430faa1a2dbc347951f061e19345f88bfd0dce0c141ef943111ea22945fd864f17ee6d2cdc5499f8c9a193cd9a875e8f0f193c329827904b51a3ea868c270d1e267c3c384168d1f1a3c3c3cc85061e0f9c596468f8d161e1c6428c27061e346ca86864d165a319c69f8bf11a621d8c3478d529a631a2c3c3864d17e234c4dae87629aa76d740d98cec9a7f1e1ca86873718ce0da2524c12f009e11fca95468f81ca09cc34587872a1a1cdc326864f165a2fdc5f889e313ce6d2c633868f0ec60da4a4c9b5d02de2922697ccb103b231f2642cc8507d20c3a68cc0410ca6194404d810f0065267e36586d505f6267c6b44cd1811a5b4a650c18d0bda54f2642c6d5184e0c3c3c3950d0d86319c16581b7082e3282633c6cb0daa193c96093e0984f346c57e499f8c9e194c4b7c27d04b50c3e68d9b5112de354c3c3950d0e6e267c65b830f2abe0d9a187c30f1659267e18787871a7e543439b864d0c9e194c025837502ca346412d825f05ea4af4960826104fa321469783651aba036c4b58b4f36661a3ca4c430f8f0e34fc4cf950d0c9e194c1cf8c271a32096c12f82f5257a4b04040827d190a34bc64e8d5d2eee32dc1878cd12e52319c04596d2861f02440ec9b4b061d) (q (ReplayFast.packedGroup 6 0x6dcc25d9b4d0a8a1d6c695cc732fe6347e9ef87e72d1202aa623c2611ae602fcda6827104ca353c68b9b5300aa170c9c940079a8a367462382e11a3e001c13a82731a59347e244847f287a35e440280572629001e68f8d73017e32bcda68545000e0322623c0bf0eb236343278d73017e6d342d893a70d861d642de818705c23514dae9b730da6135c24b80451b4a311c05d92e51a55351605f875b1a3e35cc05f9b4d092e193432786a90b62098414193a728be032465781691ae602fcda6854503fa001c401847b0fce3512a2fccaf1a8e342ca86943c9a8b32bc6b980bf369a1514684987b1a8950f668f80c927af32bc0b481fca6b703940fe53158fd21b0c6b980bf36ba6dcc36984d7019232bc0b49b4d0a8a0114365974109fe024c9a481010251326e0e69618991f35cc05f9b4d0c9e16c49d343a1817e0e846439741191d0e8627384eb1afd0b861d08d73017e6d74db984bb369a15140648caf18de037c98a8d7d05c2326c66d53159ae602fc1d08c6f0d866d74db986d309ae12ec24b84e72e826d7c6468d991982079cb0c42e1819235cc05f83a118de037c24b9b5d36e623a46ce8caf02d200e425d9b4d0a8a11fc98a8c8d306e1f4c9ef87e905c234c4b1f82751a4a3304c138d4ca62b35cc05f8497074223a46ce8c6f195e6d342a280c9008a0144b5a979f1a4a5cb46604d5381be326eb1595d530110e866b980bf36ba32a41d081af1ae602fcda685450192326c98a8c8d19b658ac3f293e50199326e0648169074206bc07a8d7336c202fcda68545092e6d7402287350e6e014404996b52692040408f817b36be021c6248d7d04c20a1c6a987c908f611fc6c543a181ea35ccdb080bf092e011436586d30742699c9eb93c88743032465781691ae602fcdae82b719366d342a28c9d025e1fac1d08d53262a186c6878d4d1b3209b4ba08d7d009e4cfe23d938ea62b35ccdb08d869ad311fc9c74d539ae63506db08d1f8192039c6c34cd985da034a1d0cd73017e6d342a28caf019205a415b9b5d193a04bc3f6883d01ea6d8466c805f01ce5c0c6a380932d6a0e8469083711a03034c1768d6299b335cc05f9b4d0a8a32bc0648169056e6d7464e8cb5825e1f9cbf94caf9ae602fcdae8ca89927345415b941e99231b543618d01195e5d7260cc0ef1aa52916c2087c2904f3124c139758904b193432786a8902f09cc13582711a2634ec6a747d78c9a193c60b8c150d1a30623e7c053102d03360e398a0817f35cc326864f017e12640669b6137221aa2066c0bf1ae612644748d3918de032405f8d7309321934328844f11d2337c39a98170ab604d425d8139008a194c3e780cd00a6055c019808901561f4c41c882536e21f5a412c49936f11f5e1b783a51a9903366b980bf09321934328844f0d861b4c26b87cf18de03244748cdf0976193cbab8c7f274e033465f80af0fae4f7c413880302260c2c0e681c505a66d4c64594af19b11f3e326864f04c21aa2066d759267e11f46be40c583fa209418540bf9ae6291439a84952d42156c09a80c5017e347c6b9804500a6125439a96a10ab66d84a2c84e72fa213ac2c540bf9ae6291424a96a10e6a156c09a8651008a0314029864d089e04e4db080bf28b2502c28c8087019a3afc3b140cd9ae60114066827b0ec5033639b943c818b35cc52284952d421cd42ad8135027254e43268651089e6d8402286d50ca6324c05f80c528726d24b0840c58192193c6b99757274e324463f975936c231bc6b99b613632032406c864d0ca2125422784bb008a1b2c3278653011660dc3e987cf0f8e4f94130941f2f32015412d82d30066021c06280fd019a07346a083871969324e6b98a45092a5a8439a855b026a04e46494d1f9a323232649cd7336c2193cbab93a7192231bc64680c901be00dc3278d73092a5d5c9d397590c9a194422784bb36c20114329805101e200cc043808904c2324a66fc0e501be318a649cc7f0f864f7c0558c6e99236e146bd848b1b0131fe0b88163197d30f62b69314948b03246b997512bf26e44dc78a452e06324461e8c8b18fe6dfc6494c3d819235cc52286cb0da6337c0b88163197e014c61e4cdf819235ccdc89b8f148a5c0cafc97510d961b4c9ad8cdf283e015461e4cdf9ae66e44dc78cdf00920324ba893f099bf00ec64d9b1903563332648c0c9148a5c0c3b18d7337226e3cafc975119223654689804902e200ec9ad8cdf1a3e07d4400880527ca1f1cbcc82d30195347e0e681d3198a3afc6b44c9382e200ecda34c3db6aa517a522cd7337226e3c0649751008a193c0288c93187a29149a4809318865ad45f295f71893013c0268d1e98871b5436182ca948b35cc0228c9300a26cf461e8a4530c21b4c624810d1885312636987350e6e19343288c48b0c3014436586d30e6a5e7c2c79662948b35cc3698a45188753d4db94a459ae6291402886510ca6011404980330da619346214c49823e310e09a94f508a530e6dc68d7c95931b2c36984f8948b35cc64986cb0da613e40288d73008a517cd9c86510c9a1b0c36984d708a61cd4a9c80c91a321d74ba88c3d0f526cf4dc886d50e6e193c2f3879d07ba4c84b5a8a452bee30246218ac9189230e45c7818d2a6930f6064875d03da18fc61e9b93061d30f63ae87ad0c9e6a445fa9a91019207b431f85e71ae6) (ReplayFast.packedGroup 6 0x38406b80e30002035400384330e6a1cdc6788cbb191234d46c296b51a424b0c6a388c906ea080c0be855d194a346c1b485471a160d1c58640cd98de038c066800119e206140708d3501924ec2066c0d50192667c0664131ad6a3232066cc6f01c2035c0008c7d19ca13ac273800107425ad4dc08cf919de0144658849b01aa001c21987350c9a193c67b85930ae230c45138ced279209fc68d81812795032663780010192033431b8cf4819b038c0008cf10c723632064c735019218142c640c998de032406681f71b2204c466041f7800e10cc0bac6d30d861362098c61501c2035c000805d00c2001c326864f026231f46728cef07425ad420f856d370211846008c3110be10d444685a4826318ec6cf40cd98de038c6c340c98c2a31bc06b80e300c2001c21986d30e6a1b0c3278651304a605426a8cbb191236146c584f51b1215ac0648cd71a32157465285470fad03262b580070c9a042c0ee93fd157210d45514059aeae609200ac56b0b510006030800701be0364064800118da31541d096b518e631842738c6b083e19e400a8c5900b2316c08581c5019a1184280975a819b139c635857109d631c202cc00709ce31ac20f8d1909d6315c63881d10ae2607c473401581be00040648c6d074231cc06c8c552d6a31842738c6b0cf20164028979f00290166003864d0c9e010c02c8a52802b000406f80c901b23154b5a8c6118da0e8463984e718d619e402880070e6a19343278c5b002a01040ba97d109d6162c63893cb039609fc56880598cb6317a00ac0df0002316c06480d918aa5ad46308c6d074231cc2738c6b0cf20354003864d0c9e664c15a8c5f0cb6005466c8c6903922b4200ac00101be032406c8c552d6a318462f8207000e31b41d08c7318ae04142738c6b083e016401e8089002a21a422f40018192039c06a86d50e6e00fc15b80012e060ae4685805101265ad46ab8d21048a04c466b83db019a1f3c66c836b194a358c1a483bb039229c2098c2b71a165ca4bc78ca4819b039c0008cbb0192001c15b8d0b019a196c6c582872e06014401f80932692035439a873719ae047c0e282490fe220040fb8131010e127cba8424981ce0004064970300a200fc049934902025ad4690805d01aa052c1bb8d00848b039c00080c9056e342cb8196b51a42081c028803f01264d2408082b900ba0354404880f0fd6091465d82491a0109166ab803f05c1033607380c9056e000468597032d6a34841038051007e024c9a481010572355c02e80cd1ac60914404880f0fd6092465d82e18f9e34fc652424980be03541bb8812848b081c02f821e819b032400097030126035466c400181b23234000805109d66cdc01f8093269204046608d9903a203320a8c3492bc505363a68321078d00060a68051007e024c9a4810101925ad41d082b700b2017402f8007007a139c0a88d81198a34a4689841f0f9e081c6558245024e1f943f587b1101e0002122ccab056e344c1a482b91ab9054606482b70742024c27584e705c2035412281cb02a10916b5a80070d961b5439b864f199e333466a845f040e336433c88670f4e0f746698b8f10320c3c1ff824482a3032415b83a10126053427584e705c21cdc39a99872d6a017c06a800708661b2c36a864f198233643d383dd061e034c16981511a3a196c6b7845f1a0e19e44338b8f10320fec124415189ce13ac028803f01264d2439a864d158217d455c858b02a20c4c9e542e181925ad406a80070c9a193c6938d1119ba35fc6d182e10cb619e456843a1893a23a2170c1c901a60bb46b3414d8126014401f93490202336c0e280cd827e0174030800709d6139cda88d7d029a107cc0e40c981ca34e205fc1350abd001e6b980c905c2001c6a08cde800f0324657816918ca07cc6b980bf01926d342a29b5d36e612ec657800718de354c66d8045019a330402988952f3e36640ea8c8c819b35cc05f87f31b3a0e840038c6f195e6d342a280c92cde074423f80cc8fe702fc3eec7551b3d0e8605f82e11a72001c1d08c470eb636721d0c27304ea09bc6488d2c819b001c6578d73017e6d74db984bb369a151406480cd1aa631c4ba08c6a819b03246b980bf36ba001c63187f30d866dcc36984d7195e12ecda685450c9e0e8406681032c7e07343f5975b0faa158cc1b93a718d503366b980bf092e03346bf9b5f19850336ba08cb9112a3352003cd73017e6d342a28caf01926d840039b3719b658ac3f58c630fba125cdaf8d7d009e05ec0298169007201146c3847b019a4e3c64682612e85001e6b99b61000e0324657816900720b8405f8c8f0fd6361c69c8cc10c36012c6cc8d9f2e8235f423d938f04e609c46ce87571a99323e6578d73017e6d342a2963f198131964018c639ae602fcda68545195e03243f3962b36ba6dcc25d8d1f2c7e31bc66d9b371981001e0648caf02d200e41708d73017e6d74db984bb369a15140039b6119be31946478d2b1006201468f8c6327c231aa695c0c91ae6001cdb082e119be4f5a632c0c91ae6001cdb082e119be32bc0b48d451a565fcc0648d73017e6d741708cdf195e05a4db984bb369a15143f38d1f025e319419c83472e9a317a695c0c91ae602fcdae800736c20b8466f8caf02d26dcc25d9b4d0a8a34aa6a2c0c91ae602fcdae800736c20b8466f8caf02d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf4371877b2dda23d44768749114a49945068c5b0f2925f6a10896107be0f84c2889909237246c4bdc9cb12f30114021952692ef010c022952714ad24ae0259a4c923701d4039807700f2246ca1789aa923731844908041008a2654bd2891b12f225f43a585ef0abe1494299897b1302318c47f935328c625dc62389830e7a49ca48dc9c31242011402097a5123631ac48088ff11124d4ca87892b188e2c342af89bb0a4a518c4d1492b80820114a0d804500825e9451589210e9a010402285610b2a55144954c6b9242011402097a518d6246e2f7891a98d724843a688cd13ad31a639e947698c331844ca491b8be6246a632cc65143e17ac50d4c658bde17d45174c61808a0104bd288ed24ca248463089791302318e37e92b5161a25ea630c8ed24ca24846309aef13ad31864c389210e9a011402097a511da499447986470ed250b44ab89b313ae0c6c3a288cd0bde237c4e185252821317e37e86e32dd9316e1fa93a898b317d4ab14c57aba20cb49bb82552621315628496e0988f00fc02286f3186312a426c4ab98c8e4f9a490cab91241300694e9482961b0104022941895a31b8c3bf4ab9957250bc4e14ac1920e068a55cc6150082011403a8073007e006400b820303762ae4a0c81a2957300fc020861500ea01cc10183e903852a8e2849a3294a74e9435e9ad894a31baca4e4a3b83c207647d84a399d2a077472c4a31a13a0d248654a2d8e72157a511d0411d163e9250cc26f13ff1214b37492193ca265449089ff0c1e4dfc4c349ff8e1e248450c8a23336a183cb6383b900ea01cc101807913fe01d400c815700e6010c02285392c0e54043aa97c30ce2244c29c9501008a275c4d189cb0a1210d4876900b03a24892511c70f2d8e270a50cc3b900ea1c3c49096c700f223c4cd889ff8b9227fa490c07500e6006400b8a1926ba068c4908615339d2666b9085ce924328649ae88f112421cfc4e19481122626ec4ba89872c0a26ca490ca190032005c9ae81a300ea01cc49099cf0032005c50c935d034601d447881570ee2010400e80452902150c5118983133228ac51c818d2c0a05247c785491dd1288e00c801b358e68e4a124921a6ba23c43b8801900360074490892b29026b1cd1c8543284928663d589c313ae1ea403a80730f56080c48989bb13ba17b437199df031665b21bdc37b113927fe03a801902b6261c4ba89b3122627fc4e14a018dee0b2a4ffc149008201142f88597197a3bd48068549354d265603c807500ee01cc4d5492d8d1619c4504491f8116035cd999a688f631d0ca3e47878f0e021c3d8891290cf0c743a386eb29b11f5e192989a8f631e1c04387b1123e12cc9e3892d0f625fb4bf48787010e219c4ca87d6925b1e1c04387b1123e28042f3990b13fe17ec49689ee940300fc0229b08932b17ec2598711123e179c94087350bc269544ca84010532547c97c8a2b0dbe1bc439f8a2326ce6b0ccb38a26925b1ec42598787010e4f1c48fc91f0fad219e3d88787010e179cc8584b310ce4ebc50c48678f621e1c0438867123f17ec2f99283143d219e2f3990b0f0e021c3d884b3255228642fd93c71401217e37193668deb0fcc37a481988020c741f099fc8fe70c94ce446f585321bd4bc347d78bce642c4f247b18f0e021c2f3990b137627942fc89128f0f179cc85805300a2015c3c392a3096628ec49685f70bda28b4c428a508f0f015c02880530bce4a8c25987870f62247c2f5988512451ec62f3805700a617e42f9988514611e1e3c385fb0bf228723c3c91d0bea247a2aec27d09261a043544501891a689a230d5832c465ee222fc2d906150b8657e824988022b9a123c1bb058a06f2122c1c502c65d7a0fbc331023d054630896dc82630d1c7aa41298ea2590a064c6e92ded00460088cc080b30dd4bba40118022000402c81b119e90166008800100b2069c67a405980b2000467a40598e6a1cdc08f8059002201740038433030a06d42af80c901ba036c6c38637093617242b18d39056e32a466d8d5b1a1e07640a840c9819a323202cc0590262323439b801100b204c40fb8129036a0adc96280dd1b0e364400882b70e6a001c219855d2eae60941d08ca9000e10cc3268547019236046aa8d091ade5de2064c103019104a6000805d000e33cc64c8c7d1996151c08180dd0d1e04a467887e52eae60943f8963119dd07de32682b70e6a001c219855d00021cdc0d381af19e632646708c7d19d20dac2a3834901ba2ce467883a134bd04c600882b70002017402f80d50e6a1cdc066811f034e52bc1768cfa80b3000402c8ce519e6326406d80e9020631f467884e719de03262b680c880b3004439a8737034e047c066813103ee322c2b6805883ef158c06e80db1a6a34dcc12856d1a6501666418c8700b25df2098cd3901b631dc08180c91915033601f86530ca2559a064c061000e151c2d4401198de038469c81f7019a5d5cc1280c918de035c00080d5000e10cc326864f07420914008836f0f0e4b0c6588c7d19e633e46719b8119de0ddc2b68ceb18620bb467694af056a34ec0dc401198de035c098824503ee0e840669757304a0324000805d00c2017c06a800704924b0c6798ce3370233bc20f856d08c260844338011048d092612280c9000203549618cb0848b07dc1d080cd0ec507de06680c918de) (ReplayFast.packedGroup 6 0x40c211ec18d2b464e920a3c98f031a6714ad1955312ad0506298898c818714c42d8855a8183015c02a804700a2014c80f916b24663b440a08147047e08f422c845b018603024e5c6c10d8e13f24e1ca612a1e296222fc2652942117a4ddc05100a6407c76881cd0c4526ce028805321de3b240e6900e934737cc87e84bd21dd266602b80550e92297c34f8686932312b49c2498d80ae014c2d8858e930f3b440e6901e9307145ca4284fb2f1259624c0d2692d9a4f0a4bdc8f310fe1a6a4bbda97103a69ea4bac32511f91186103846092e313dc27986dc92bb03b4961458782f2161cb199a3092af1004392872b2b4e1e4a4a9c3252de1218e00b98028ffb0c5c16987fc8fc300dc522445d8fc2218c063800f08b9107e20f847908710d561aa83b6928f0a041b096f32ca924fe240803d01ce05bc3e14937806e035c3dc4925b3c2184a489c5312825242e1cc9597072923e624d96648fe7120424492208ef30b6c16c91628d5b3aac75082d71d8502de37b829f016e0b2a210c17934610fde1c49a30873b00ecaeb4379854a0344052428f908e4cac45088f90ba61abc3bf4109858e0b34107823680f3005c29094f480ef005c04393c9050e1d7a03ac01701fa4abc9e4875e80e7481c71184bd23f9010639f94933199006e01e84bd090252f200cc6c10da20b3a00bc97b00e6005c3568019003601dca10825700ea275c4f2893712ea0c841fb8041073a0de44e899250e0e1d5c021c4130f45010603a8019126e005ca108975127e25ec020804306da0f7cd6a942280eb261c039d42d002d00fe3a099fe802f1ab44f28019126e005c4eb830512ae1fcc01f804313ba244c37182c733b20fa44c340458dc6676201ac3f73151005e4eb893f12ae1d0449289810dfe250437183f50e1a006403a8073002e006c03b807931520c5c4c389c3081a034c489820304ae25d418d80351376183cb8885050a461c6cb2d88d313561eec41a403592161bfc37183f50ece010401a80450bda1de49a392d111ea23cc34581ef10362294c92871b13a20904aad8693229a3cb42108109051d2496c03893f0e1a1e9c9e085e71249250e0e981e51f3d24964ab87410032275c49b89b3122626ec37199d928e2261c49289a292831eaca29493f8fe6277249ac18d0a562662098c131235a0d247a449338f5a6902496d2d50e76249e1a894448d5b1ab43f9c01900e601dc18b87f292371eb43c4490f863a5852356c6ad13b91fce1f9990e82630d0409846ad921e24944eb86e313021ab448d89868d5b243c37b86ad13021fcc4eb86e3007e010c022895312760f7ccd0491b87c224ea356c92d13de243c4938019008a246c49f893512660c843a683fb0d5a62f44a1491b92ea27bc487892713ae1bf401f8043080a246c9dd830507be0b1a496c925121d249e39f873d12ee282248dc90f13ae1b8c37e803f008a4dac48d8902924b0064039803f008601dc37b829d062e0b2a487c981121e10144ba892d121e246619683f52b75243e4d189ef00ea01cc03b8079121e23fc3dd94bf1355243e4eb9aa926724d8c3a589b313de243c48c89272b5a1a2c34f9ac31249243e49685e713de17e44878a0d12822812487c90f146a56b4345869f358628ca487c90f0a72251c9408a42928f24b44a0c64f2f5d24b600c893713de275c4968941132225c439f8c1292830ffc4f7807500e601dc03c89ab13ae1bf439f951112e924b64eb86e30fe624b41ff8a10925b24b44f78991297e23b495089830fe7275c37187f307be261c49dc3ff139524b64eb86e3131a0ffc4e598a907be1fcc4ae490f93ae1bf44f7890f0dc6010c022890311fe22943dd9a9713d61424634892d0e2d243e4f789d70dc61bf400c9a7b13ea24ec49f89410a1252fc47a88a50e2e1a2c48780190be64e84ad6894693eb6afc48949f38a1249324f7c9ef008201142b08595285e275cbd2855f0a6631944f99a79143e2a8c50d49f3920a4cec3de9697145d27bea1789d70dc601040228a2713ea5e942af89ef0e7214ccd3d89f311fe5bbc3dd87410efe25741ef99c8944f011401f8a15895262ea4cac74b13292846c54895693970a44d7c49958bde1e3a4c1c98712ae0ffcacf4981803224da4bec31b157125e639f86eb292649a2490c81d33fd1bd637e84072a211bb695092650be61004b00401d92062294d1140198dea0074a16829928420064490897513ae261c4ee9aef103a1bb401f804335da52fc1ef970713451bb63a1873f13961bb44ee497780860114377867292c31414d1147878dfa1c6200ec957124200fc00d80430532275c4bc89cb003a268c37b961105960f7c18287870dc21bf401f8045286223d448dc8a531a61c6a00ec9d7003a1e1e37a89dc803b191c00c874712421da4a5f9ac311e61a2c34689d12ca656b44ba89b30e9a56aa00cc91b0dea25844ee8019008a0104bd289770dc61e1c3bf83df05325e1c37889ca8033011402097a500321b9c3c39431285e15842af87390a6625f400e807908ea0f7c490878d00e600fc02182992e0e6454bc385230d82598a4bed65324ba09543ad9681072d1e1e03b807500e601e43c3892111ea23b44529265274225f44eb86fd35520fd414c93a892fb24845139a7914b9258648d86f5142a25f4a1089610e8201dc03a807300f21e1c49082991422)) (q (ReplayFast.packedGroup 6 0x5732672c73d0cc5338e5c183e116350fde0bc83f699c34fcca9e4cdfaf1e0d2440787eb024d005e00b9b488f9f005c3e74cdd802e4f2a66cc0172f3d335e00b961699ab005cd9e4cd3802e65f2667c017305d333600b9b1a9997005caf34cc5802e669a661c01734dd32f600b9a589977005cb0e4cb9802e4d52657c017334532ae00b98da994b005cd014c99802e64e2648c0173291323e00b99589917005ccc14c89802e6552641c017323d31f600b994498ef005c9424521802e1482639c0173169068600b81a098e3005cc744c6d802e6302635c0173165319600b93b898c7005cc314c61802e5c22195c0170655316e00b93c898af005c9964c47802e5f5a61ec01724c1304e00b971e961b005c9574ab1802e5cd2551c0172d49298600b950894bf005ca834a5d802e5a9a52dc017269d296600b95e094af005caf94a55802e5722526c01728b5291e00b945c948b005c9904a43802e516251ec017287528d600b93fa9467005c9ff48e3802e238a517c01726d128ae00b934c9453005c9b64a27802e4d2250fc01724bd286e00b92e4942f005c95d4033802e00ca043c017010d284e0b38c3c942338348ce84bd232d283e25e8dd4941b1cd4994800694131cd439899fa940b6af4d7642598e1e1c1c12c49fd802e126c9d649fba8a207940e98fb493f305940a549f58e866aca4f7c6e532a1116e027845a93db1daca79424582160912121c267048527ae193957a93cb0fb4d6e49dd82fa4ec24ebc3e12d550f1e3a583c693a300ec9e748e18e962382421c73f1085251639e894493871dd4a8d424988120922412c49d104926ee3a09b5a9367194cd8349ab8c166bfa4cdc743356126663889ab4932f1ba4d3049938dd265024c8c5f72a81263e37498ec92ff17bca7e412782c2049a4bac47930310de625a83788817102c62b426384c660ca253c52d094d25a629d94dc8f2f183c3cb495181ae69a24a7c33133112526025902c928b1d9caa6493dad424baa475c74111d524c61f690de921f1dacca3490d87da640a460c3ed3235028e36980a28ff700f4bef477780aa5e6a32fc5eb24e5152600b849f050e4f6a093c103024d006e25e84370fa602ac002800f0035116e073933e83d7116c874911303d63a6222dc45b2432074c772445b83ae0754762423d8f7649ec18e969d0d620efa0a7c01725720f9409d819b252e08ac9b64147956251da08cc39b07260464c6440c180a2015c27d85e7139627a40a38613096613f4c4186cb0e12245c0608a4b129e28a45f984091e1e240447f887f10621eec0a7951d14c1053e204814f0e461d0439f957112d2284c4ba8b6a829f1ddc4e1947713f613449c284330d36284a060c9e9028e015c02884fb0c26245c25984fd0e121be43689883139601b4035806f00e2030411e8a21128a291c93b890311fe22e445287bb029e2934371877b07be116c51e868d0cbe1e1c10b830530ed116e3718549132e6764b588964829f288493b890311721d2c22d8a413492615c4b283df121e053a22dc68d251210cc26889f72786281c29998010f1606b42af423d80ae014427d81470c2654840288057139627a427d81470c2612cc27e86d10df2245c060845b0bce4e8447f87bb0ff624143de87490c92230411e89f113fa27b4d1a981b0a4e263ca5a895e9183014402b89cb13d213ec0a386130966620c48b80c108b6179c9d088ff0f761fec93d98010316067c4c5840113c21e2cc0d83df07824a6418e89308ff751dca9089a68a93067c931445b80ae014427d81470c2612cc27e870913a503064f4814700ae014427d8613122e12cc27e87090da2620c4e585e70e3e1c8c0608a471292233447f89050f761ef422d8a5f0f160f7cb0a9a35171d116ed4b873d047a283c52a899113f1030639189e9028e015c02884fb0c26245c25984fd0d961b44c4189cb018228844a2927708122404418957112fe116c52687410e7e25944ba8a0688b71c8c38f878b07be58540a7da35132d030638f89e9028e015c02884fb122e179c46689050f7a03040a7823d13e1030602b805109f6179c4f481470c26245c25984fd0da2620c4e5814f0e3e233448287bd11fe1eec39180c1352e1d0411e893d12be27b42999801339a062cad2898e847b14244dd40c18182547c4a840c18e3e1c8c060878b346a0f7cb0a898a818327f448685090181053e02b805109f6051ca908612828f245c0a39283137d051eb048141138e4a0c4f4805100ae272c27d85e70042007c0a781a3028e08f40128071089a547422d423d894a548c11e899288b712944cd8a17031a10049d2907d35ca228447689051331053eb048141138e27a40288057139601b4035933d08b6080c0a7445b93da116ca7589fc88b701543a4936113f1053e0128071089a26cc2b1805100ae272c27d85e700da01ac029806f094a27441f4814f08b6174445088f7120a1e2c4d5414fa1fa50d487b8faf031606acc028f1910c221a408181610fce1fecb1f8127029e14a42a488c093a326cc0288057139613ec2f389d121fa12f46f949d1894a26cc036806b004201bc038845b0ba2228447b890513a2070c09e981b135726ac4ccc435297e296c4cc88cd14c127461ef83eb135e25e44f0498da0623b840e6910e92af40c40ec8ee088b7014402981c508b3071c736423f838a) (q (ReplayFast.packedGroup 6 0x2d62419c83326d533760288cdc8447049c3f587d5101e0894111805f1a5d4a4e24a9664a50f1ce42ac52858d9a1b5c27e438b95262a842fa8a9484b705ec13d838b199e096c98f8682a4f300e4b1b52778c3a5d8a939c1032fb1498eb4396eaa4c315b408185a8a4bf06142e452338ece678a51dc1c7147539de73b903d039a3e2a910c59734f617bc94f51ad8b2e69ec2f79a8ea29b44cc8d883471eb143de38896629eab00a47aa50df8426096a84bc13f286a07140e68e7aa0fb51846d2847498571d14615503981de021a7c7cf8f1b82038479d4f8f81c603a46de4f77a1323a047cd903906ea5f1a55bcab727d93da67b48dc101ce36e27b4c0e301be3c527b0c05300aa0e627aac027066d3d0e454862098131a346044f2fa4fa6aa2796c05504fa021a787c50133a21152575caeb0ec13ba694f9aa89dcb11cc23494ac9d43147428d80869d2b1b1c360805100ae140a5a7c7430e8e2d3a575c59115d61d7423994a89d1709d40b7938d074d30ae3a99a5c8cf7634433d4ac7a0ca422438a9096957b0584be34ab7956e17cc2f885ed18552ade55b8ac70bd22af255bc5ef0bd62ada575d9b90eb92b7601e803b006e37ea533caeb14ce101c56e4da5805e00c419b4da3810a02042e4469d9eba0d1c8d944e18cb6121434e42f385e6138436e4d8b8a1257ba6c4c74107c223ea6bfc5f33551210620088408d5710042f9818d0d5535e625b84b9006535ce0c588669adf14e49664d55864255240c68d549ac757a48034d57875a1d7a6aad5a9105d354e13893f09a8f188c477877e9a8b1cec2ac8433000d350603d83b69a7f372c0e68daa9a6f1c0cce04d359e9a3d0c1b88f2e8e3b1b94284871c9a67095c13d98d49a5b14a425284352b026a3469588bb0c2e21c425f4d2b886a51ecac04d278c0231b268fc0832a653476141828906d1344639e94709a171d04da747bf8dca14243df4d098dd65afca414d07819e0c54d074cf7924269ea678c509175533be18e8ab899db685c2ad4cd385366152665c499173710a42284b5b853268a2583c28505020b1a582c1052cf12c0e01b80e1271d26ae0719808847b0f8411e47b78a7249fc30587b713552c063088af095ff1ea4bdd4ae9b5922b7c1fd8ae68fb3602c25e87d895cb01541068c6c94df193439d49d5854e17aca73494d8bd60a9c3c98795114257024a5c32506c91fd613287f4908f06042ab980c8df30ffcaef42a78bd624143c985eb120a0a9c3ca44c58d3e1d7a153c5eb120a6aa43a68b6b0bd60a9c482866335522fcc3a5937717a10a9e2f589050cc66aa45748bf30df2659438286b70e961d34393871f0c9e211c5838b03129a252c572876f08e656b4af2869f14de2c1494589d536460a9caf68b010a7a131452c86f315fd2ba648288f70bd656da4edc72b078127565748b5b26ee2e6a153c2a705521dd45818ae5149a56ba331c70135710cf63238349067a63bc33149cf8a020bc4ccb858a9393638cb89898293831294b749476831307fc0c449a1a5265fda4aac49d0a4524ce384996526c211ccad6825304fa1edc52684b529fe140c24e80f12896021a3dbd5ad26c209f412984730e126594665858b342205540bd8a2f19ba140a131c04d0f6e098a1f2c3e525720a74193957f0de208d4c7f48ad8c3e22b438b49098ed6692a260d0f70c3a48ca1f7c375048902d62ff89cf016a26c44e08cf713720fbc4ed84c11342275401d803d30a6334c4e489a90a6216c4a4744c187de276c674886b10de4de447a9b110bda24421f7c9d507de26842608cf110d6272493294730f52278c67793a087df275448486f30f0a1ea44f18cef2742240c48088b910fe33b44e489331352214c3a383ef12a933de05a9283136133be2f59283137102d64e080b5139233bc4d089d519e333b4b6484c099df33dc4ed86f30f0a27543d48ced13c622cc2f796d6816b02d4675d51f13b5130601b803d098102d64e08039016a26e467589e30bde4e8448088ff10fe1eec2598cef121233c468489a099e32424a3b874119762552675cceb134233c4479860f1a0d342622594910b862972683d65b13526a5c4ea4cf1807221fc307965b19df26a439f854c99d712cc3078cf1275e26a205ac9c1016a26846749325290502d62f48909007202d449989a90a9a21f443f937925fd24ce01b803d007251d422586a70d4a38ac7b080bb0272021a05ac9090e7e1d044d480b512a917fe49985ff19d662b44d04ceb894a33ac67489a910d621bc2de937911ea33bc4aa874128ed33be01c9539342a04ec29289b10ac23ddc2e693a71ed133963738ce499a71cfc42994df33fd17fe2ff92a91371322614083b692e71df439192868bff24cc4e789a9137217fc4aa897334aa26124b9c73f07c233bc41588f32b3117fe4848c89130a25cc4d885390bfe4f1cc5f8cd292e71cfc3b38649007600f401c874f0a4e6e2c440887d117220a418c832112e60eb4a4b9a1f139102d609d8037007a00e422592790abe36fc11780b5145124ce49989da9a0300dc01e84a50dca534c4294cfba94e4bbc19a8a2e99db1b846764cf982226372678c73f19e221fcd654cf7807600f4c294cf1807a00e4dc54cef807600e41f099ee99db00ec01e868d0cc1130628484c090a714a44294ceb8e7e14a4429888110de33a601b803d0dd6) (ReplayFast.packedGroup 6 0x5ecc89d415b80ae12340439a7f01fd04569e78d491ef502ee058813b2a7214c40dd81150b5902c69db82730e2a442426785ad02761514a9c85610a6a14dc29883ad076a056c7b780b11f564bf487d8103125649842d480db21ea15ac74784f521fd02c638a81bd06ba0ed47b783b304e60ce40b48a49025e1fac43c880f2776130402b848d274e021c33a80bb016214040198655040a1a64110848b227d4eee38a93cb1edd4ede88484cf0b5a04ec19c85452a7206f429b853106ba65c41da815b1ef64f5c8864f7ba70a3dcc78e8efb1ef63cac77a8487279e012c01d826b2799442609d81af012a54e429a8537275a442438a95390a6204ec2b097d50d0e133c2d683390a8a04549e493b7098229247d590b3277643ea524c03904e603940b48a48898313049185109899e4e14a9c853102761584bea85ad0672151408a91091f024f5e6a493cfa4961874929411582f20eb408a4a139ece3e3c6e08f6d1de6284c7b253cb867235229dbcd49276d4f267998f6d1de63d949ddc56d0cf22f3a9dbcfab21ea4bf487d81030ada4b6a9d6c055237d4e1607280e9220149e61d6815a9bb7376c93c8e30a05304bc093816d20514db61d98086a6b705c424593f29ccf0124733534f81b603846d4517b81ca3bec6e28e5322f60734d9a44cf87da133a986d0a91f6637dc135962d12554ba610a8a28a4f311fc4955263885a157a509c0370096284a8eac03d30513b9e81b81cd1dcd472e04588aea38f07540e69032a37f0cac019820d06d53be60ea81cd1df13eb60b681611f59299653280c69deb058c0b88ef49ecf122c23f8f66a2f7394c0458dc4a2134ba488490f908fa4d3277fd8b7016628a2267c5ad099e3bfc802c0fb25853bfe2d684cf1ad218dc3ae4d6981f618ec96144cf8276070c07b84cf093635a4731c0bd0a4535a62de84cf8276070ca9c85610e7214d424a84cf2afe113a2dfc1cd272116b62d690050e2a16fc8e04d51809e35a22dfcd5101f616fcccf87629aa316fc1f68efe9a9305a4097930d26b516fe09d8a0d0b5a401438a83050a8a68542df91c71a923d146a8934f0c7218cc39c91bf1cc655e493181a91fca41a42b596289aa304ec80287150b5a3d1430a83390a8a433c8bd8cb48b7f685430a813b141a16b480285450b7e18ec31b86311aa23d2c8e591d524c6122c7f681030ad64b6a65ac16919693e160b6848b025e49e43f58005371116fe1f6813b0b7e070a7bec715060a38e4a9e8ac69eb737246f68f37890a24aa725c0f125a116b62a285ad067240141398f5c822b04540ad45bf827655e41b687392a72157c2df82312aba61d22d6c13b200a1c547b78e4b01f616b43b185c304053c16abc87392d5e54e2725ce4b02763c62004c03d074e20dc41d885500124e3a77fd5790e724eda2d6ce4b200a1c5409d83390a8a18542d68eff1e2e3df431d8f6c8b5b09cc24585ac9dff3bfc31b86391ee93bfe78a86351e3d3a2e24593169c97401413983390a8a05bc79b8e4b200a09cc07293ad1d160fc40b7813b06723d6c9c281f3038a07440e78f051dfe4db47814f5b9f063bdc7abca0d0f5e1d8c2e180c31cab1dc4bfa4e4b86724014139816f0a8a3cdc09d93ad141a0ce480280e5349e3a2c1f8816f0e2a4eec0f993c91dee07440e681cf1c9639543d7879d0ee25904728809b158139567ba8f8509d63952725cf5b1eae13ac72553c982761d8c06197c89d17039474553ad82de03948028273067215147458f3727594eee0b7827327094eb638a93ac9d170ce430a8e8aa7731e6cc3853b78276070cb9d855ea75b55e439c81ed0276070c2af973b1edd401680291cea71b03c40695385aade2012802c271067215147ae936a9f9303dc29142439f923bec802837104854db63ce87aea6ab04ec6769354a6d704ec7c053699bb254f47cb5355ac4a54e29a7c6392a714b865748afc9ebb05ac79bd63d025d090e0b59677025d000e182914b009624ac7a48f371eba05941ba82d725c2000c121534d9e3a24ac7d9534b809600e449587b90a8a1fc42e4856311cd4d263b8876f0f5d4d1e36b86cd09fd4d063b887730c254cfebe896912abd4cb69f297f6a6530d6c39d51d3809a0124741515ba39a1e748e8515387ee1dd43b88416a297454c8a5827304ca456a8a5d153229609a48c2515384ce09d41389152a15709a413a90aa9ffb42dc13390d6927f01246e78ffd200a3ffc045827530164f7c49f51838b1228222ecc6dd0bb2531a73cc17b199d388e13a996a9b67073c0e68e23183236ca737c32d148d398e8c191c30e2a474a4eac52913a928ee7c69041039a39e251cca3903be07240ed8e589473288c0e381c51cc51fd616c87f48fb3004c51d81c5039639ba009c013147628e2009ce751f12079c823400ba7f2151c00580130fb14c869619b67040522be45780a8a63f05ac3e45315a49a390425e922ea5ff10c419552f98f526902892c26d04e24492975c70d0c226b02972c43f00654b4624a8522a577104c9db48b7972622dc5b652af94564d020a6c18d02994a76320863d10c7060c07d8862a53314ac2fb85cea52f0a64697c64d0de21b725acc5f916b214a4a46959911fe23b43ca93792b7d2d662fc83f5080e1004cdd99bf2b321d2447693792696062c5ac927104912d665ac95d1171e4ddc5c34b59a4e2)))) (q (q (ReplayFast.packedGroup 6 0x518427e4ed780ba4692767d0c1218e3e7c75dc48912553ab671187de9cf339e47368e97839e3b0a73cc1d3039a400273bcfd71c9b07340e88eac9c875f0c6679b14996b151465a4e3f9dae07348124e3b80723a1c7478e591d2e05ac025812704ea1224a954e399df239140e88e509c6705bc0b18eee9c3b468430d919c9c3715c4be04dc180a203ac0434d8f8fb239da6bad5fb2bea3aa2670c1cd2fed30c653f83fb154102ee09d80bb2af12c0e7428f9f03ce43124a1c943039a3f42519c0df01b236aa509ca391ced0fde02e813b0a8a030c1f68c3103860704da58a130eb6127c3aa85c32aca0db4abc82830e721aa41fb8549010e035407685ad9e823f7470888af01163ac21fbc3ed00d616b41fb831694270fb409d8c31038654e42b08b030e7212642258d1d2af252a45098757146603e41fb965e98630fb409d80bd01722c0c3ad849f0b8655941b6957905061ce4043855f004a5b0a581c13b2a72158439c85352f2e0daa551c61314932adc92c406183fe0804043405d860a017403082890eb6284e1f6813b2a72158439c85350a6e12641b5957f2f2e1aa405e937b0dee1b44cb28aa2935737e478f88af1f69254e54c8bcd16ce2ebc5c68bd92a926c4c417480d9862148a34cc6c50dae135a343d4310e7a580a021c70d0085130678a8ef3039a3932030c545067204ec03091d109823e0a2d6c13b004a6594368937b3439169604380253439133e7a58fed1c36472c75d44c184e23d721fbc70b32c90f8e8449103038a4092030c05d0eae0fb403043bb8f7e35d4a41425b8e7254e2102c1691f5904b654b8a8f153e2a4c6848a948163036c747406180ba55e439c87552a710176182813b06721514267805d00c22b1c05882050e2a3dd4082812d0fd61f547be42058672390c7c380e1020a04b43f587d52f0102c6267805d060a018456385ad0162060c09d83390a8a06d407982050e2a09cc7ba8039020a04b43f5880f04b640940b083bb07c60a0466792391aa2036c76b805112ba16ecb1243e3a3da3dd41b583e322890eee030875c84b70ce42a282050e2a04ec03084cf1eea01741828ac7020a04b43f5880f016206d48f68d8f141a03cc2d680530982096c14083f71cf24d54aac920b2472624c1dd91710d0e617a12dd1ed1eea0dac12d9144898354e429b85312dd50f8e39c978f19da286c8b8425b86525e3c12d9170840b496c030c3e300c202c42d6805d099e04ec19c854503820d7434c82050eb209cc38a84c10b4a254c24586951c66203489f4953ac7e1fac0b0804b160638d22d2c04b04e60c147c78f011b823db401b848b02ce3382260c2731de6374c0708a1287c716b43ac813b016216b41f180f3036a0184139871500ba060c26785452a72158439c836b0502212c4d584c100720584b1f87eb0b4a48c46a880db12a63b3a2d2d63f0fde225c0b0848b2586185431985a50ada15ac91a44c1836a03cc09d95390e720dac140951f0306158442585310a8a3c047b68f671eca13042b6813b1eca1ebc1d6999925822f3c33c8f328983185431984c11ee126ae38a84cf203d254e0288815045628a2033cbb5348a2eba030c06700c202c42d6805d02760ce42a281c106ba1a64102875901d23e0481487eb0faa4da44a9892b04d6415ca9e8e0092a7121c2838e3b1356422a34cc7592a7108160c1820480cf16b43ac85ad016201849b583e301e606d4074818302761514a9c85610e7214d429b836b0502212c817895300ce0994524869922e5292652492c29a934c6c34192c09493040c30a863325b615b42b5924092a7040c025892b2f9611ec91d484b80ae123404344c182160774bb4406180ba133c09d83390a8a421c7b98105025a1fac3ea80612a7a38da030c3390a8a133c09d8f7300ba421c082812d0fde225c05885ad07c6408c0b084c100c2036c76a895d0c2a18e431992473026493a260c4cf0b5a02c41f19023036a03cc0c1875902763dcc2a295390ac2491c29a85370a621304495826522de1a6605993ac898311dc23e8a1b2faa48da1f1c759030654e4102c5370a6249e202ec5ad0162060c267813b0a8a069c506805d24b61c541398f751c72363c0708205204a24ac457847708fe1a540459239101a3b5c02b914501da0a04043405d8b5a1d644a986990e2a02c426081a70352133c09d83390a8a5a8ca9c85610a6a14dc2988a4900ba036c070812f1b6238743f688151096068c1dc83e2949309cc19c8a132c7e24ac3f5848b08fe1f5471992310152015cbea8089237d284e80e8f851ba5254e34c82730e2a02c42d684c1099e0c143ac813b034e370401b8ef31f1e06a42a295390ac23db429a85370a62122cc4587d30152022404593ad1c9a5f54509861512b91a662d687590d3121e6283850d17591a6626780b124964dac26081a7035204ec19c85452a7240a429a85370fd61f548178e3f01d222bc05780890a0e4eb4495826522ed130609d80c336950816da58953346102c626780b124b61c54926415b9de63c047af804b02c607148ea4115839e4e42058c0b10eb216b205dc28106d502c605d85ad016204ec0e1835d07ce54e429b81bb0ac25a8c2678305067215141d983b502b6045497e82050e2a43d47d58f1524c243ea102d385261a3dea08ac0e5022a1c547b78169149204bc3f590172462) (q (ReplayFast.packedGroup 6 0x42bc08ac1d90cb629e202dc7a90b861d642e085b10b7a1d5402d8d5104c209fc13c812f02621a7412d82b9037630643a78e331dee3ca40258c1901ce00ec08a914c8e9f38cc7a380e71dee3ca4b26883b2f5a0e8c798425b837a306412d469d8902122423d8f632faa3daa12dc25b1e8e039c794803b06823bc469a804b26e9096e71980e70fc904c628285451dd63c3478e8f071e122d0c025816500760dd410381311ed2096cbdb97d51e2504c6783803b1e1a0ae40de88bd00be5922097cd5104f209fc130805d0a8a375c3ed80e7025e04c415c81bb18321d3c2868481091211ec34e91392faa44f234ec3470d3a3fac0e797a28e9f039c4b2413181ce375c0de8c190e9e58fc49587e70a1a122440181f50262073c89a412f81ce00e46a8827904c203bc09787eb0cf614344958e05009a3f1a3edc5451686257c3ed8a3101c624ac7d083471f3528c6aed8de28fb7375c01c812f0fda1f9c41e8a3101c61f6a518cdc91bd20e8c6f2495f9bae0ae4518895e96871414978848908f65f5487c4a3194620d0c1a3909e92bf00e42a2812f0fce017c3edc92b269a34c47ce405f80ba143c591405b8b861d642e085bd0eaa016c02f87db03860ad478c8e3316862d14794803b1c9e01243e388050fa6257c77b4b45968a3d241378f22968b09b413a8f2a9687141c2448e531df6326c6e2495f839a07d428498371b851f6e02e82b7057206f44b1826104f21f6c7a38f2906823d4245ec8bd1e1a0d0478347db9b1e1f6c719805f0fcb3d1c7948ef72c9a5e123edc05f1dd63c3478e8f071e12474c0b28489073a02be41d83a280bf03740738e4680b714142e187590b821d542a28dd700be02bc0e180d912be0ad402d850d09121f941a38e191fd61f6c75c47e59c023a7c7e087db839a1f6a02dc96500b62d0c3f28feb04de3ee23f2d63f0fd61f9475c839d1d351f960e687e51c2d2d0e1368275073e3f047268e9e92cb24ac4b283471fcd2cfe02493f292cb24ac7df495f8a0a03647d7910d1e7e434a057c545056e0ae40de80af12c609844af8489026244b41a1913092c70adc07a8a0d0ee24cbc04382ad057a02f4b38870f0eee1b74676840f0a66028a4afc92b0e9f3f9c1a183471f750db67cd8fa106823e8a057c0dd2f9e039c1a18e8880bf1d646eb85050f52170c2e085b10b7a1d542a2812f0fd61f5402f81c301b20db465a85090a1a1d3c15a80af1bfe09b470b436d8a0a03642a28dd7025e1fac3ea8e3b12be383c4b18509306e0db24b1c05d1645257e2838489306e37da02fc5451bae04bc3f5803900ba03d402f8eaf0cf61424286874f04c2021c05e895e8e9f00e49c7892b009239b233dc30512ca258c5a28b3f010e1b8c1308279271e116cc92848916861bec3a7867a9d5f375c02e85451096383c6c7c50d1645212e130884b1b1d017e2a2805f1eba5f3a752d0c120be07147ea4e8ba1923ac40e68fdc9cb343240e28fdc9c9b0734b1349439286397472681cf0f3a3a9272bd4032fed388e4fd8ec521d20734803485989321404b3f443b897a602c00d87d30d2e216421d4e0f925638140248e589c171c34a634e0580725dca6fcc2751d15375e0b5816902c23e8249fc1cd03a624fc7f04d8fa1563ff269fcd3f1bcd284e509879d1b1d36ae2d28e0b333e1fac3ea8dab2f025e4482e4dab81da36ac70245a59e76467c8ca917f0b4a3f526d5ce0f04ea36aa6e7c165003536f60b193d093573a646fc808b135527fe0b7812f0fd61f546de80a901163b547638e6904ea27fa6dece371c5216946e94d5180a240e251dc0d501b20144043484b80aa021a40ad19f090a46522d2c2751e6d0fde6eb879d1b9d0db66fb82751bd1096e78a92f11e1a3bac6dc8f1d1e22059471140bb947228ec0e981cf1cad01761fb83ed1d5e017412d8d690eba060c07d983c80bb04ec1f6805d2a721ce41b5822b06da0fdc05d875c86db014440a8a2881773abc1fb955d027601742b095390a6a0fb439c80bb2af2060c1b686330402212c27d436da762650c227807f040501762de805d06da469475d8eae86db3abc0c283f72aba0fb4a8f805d02760ce42a287af0eb2169406185c12b7a55e41b681c136961ce4118855f1d76650c280844f3332009486f8087229603b46a88dbc9d7706149d84eaf87ee55741f6813b03863abc05980bd07da04eca9c85610a6a14dc9d6844f00e23bfa757c3ed0276070c05c80bd07ee557402e85a51e0a3abc15b8ed69d5f0dac1b68739030e33b62af8ced1d5d169605c80bd07da04ec3ac85c10b8655e41b6873904621692757d873010d3aa6971987908250e8e1ba83a29aa33cf47a080371c161fac75487e909761404757917f02d63542757c50712563f5a754cea91d5e3aec72e4f4181ae038c7544f3f891209d44954eed8eb23d5a711c27500351fa601b8049306e1f4c3f48e0b1dda3cec79f8f3902ca388a708c185040615147078e110eb23d5c70282751b793c168d2827f050a0db2705d63f025e05ac7e647e5a65a1f926decdbd1b5736ac7078e0b1b96037475d425b9e0a55e431b825a9d0b3a1406f80e71c153a166f380e3218136c651792a2946728cc74280d71bcd036606c8db101c603746d44db19be2035c74740d981be039c06c8db09e3f412c74c81d91f693c0606c93e29aa3467c6a8919a9ddf) (ReplayFast.packedGroup 6 0x52c925867ba3d209661a08b250cb6488a0a5c2790426096402a877105560aec51786dc804705bc02e99250046202433d9022804704d402e81ad07d20aac15d901f324a05bc01190871c6e45bc0e2810b2f060dd49e9814a804705bc6c3802335a6212a011c3150045212e3b8873b10960fd40e78373073229f2425c77110961e6c42686dc90970e6483e884a909b104c1978a2e80471dc4169870f062635440438a3b0606008c9e884111a425092425c16f22c238849008375040e037cbdb48118eaa04542ab8671012600242e185c10b7a03d40d581b704b6107c4088fbd20a2450c88c81c500b3042c02c481180ba20448059023025e3fca409c3411649204607a825b324a05bc404867b84da47ac8b783410cf520268f487db86822c9c3468b24844b00ec32d848510990456049816f0012170c2e085b10b7a1d542a281150fb6157c792853506da08947de8f271bfa44dc8a1804b0206037c24282750f911fee0cd8032844b151480f816f044a09e46a88a3b1ede0d1c4ff4225b072492c1128f691e663d941ba9a62844b09b41a3987b0fd6203c11295f10cb6459a3fcc3471eb91f6e5068771022a06ec0e187590b8216f43aa805d2c8e0f34b3882ab05760884b0487712fc2113c3ed86dd006209e412c47db8ee25f8422786dd1b4a1e6c1cc41158b8617043aa80f504b60ae40de809512c601bc08a855f0e721f5651486598536085208ac7552ce217045068771017a5f8415682bd2cc1024e02e81150012024c32c469d926e4f94aff467b86ea6aba32cc5570b8216f487e836d81fa23e437b880c822b01740048093038606ec15a85450b7a0db43aa87db02290db63ac8de9219e3e8478688f92c7e12ec38687eb0faa60dc7438c1909d61e9a08aca0d0f52170c3ac85c10b6216f43aa8545022a157c33887390a6a0db402a827904b627f406a8f1507474bc44958faa86db64941cb983906d904560c583df0b8216c42de87710a8a591c18c83cd2ce20aac15d82211e2a44048528df104463eacccc81148447140421292ec84431dc494984c92cc104561a3963f04461fac37086590d1a203c5a88b8f11b620fa049c5c30eb217042de87550ee203d415b884b04b6649408a8557035606dc20f8fab22024294876865b219e42cc10390db07460dd41a0809310262024110441f817a23e21d1d0b32086436c747837502160d040ec87f8822b17042e180f504b61d543ac884b0b6216f42a281150abe19c439c839728c2434c1b6c36d1f663bac7cd8fa71f3a3ea432d83470cf22d221b6c16506da0e8c78390a52146040c47c84bb2cad0e8e1d18f1d1e123c4c32d83750cf22dea1d1c165068e58fc3f587ed10b620f41d190b72162196c20f436d9e2243cc85090af21d60d1c1ba867916210456bea973b21ea3eac78a90cf22024294859847f2c7e24ac1a383752c961fb202fc04f009a3f0a02dc04d0092396a004c7a90b861d642e085b10b7a1d543b8805d0a8a016c2a985570f8a017c00480ef1aa2096c130811506da1a7220ecc09180d0db6073854502de19ec0b78add01ce1514025841d0902006c1b681c51b66377a20ec04b15ba039c916916909124f7208acd5104c219c402e8545035606dc08a8fe701ce107401e84812fca41aa20ec0e72376449c8338489026300ecbf24115822a403c7df8ff7205e04be1a0983a822b05bc6a8826101de096c073804b022a00f4240812f0a121feca5e841d30725f94840412f80966bea08ac04b02de096c07391e1025e00ec1a081148013017c02e87710f8a002409887e58fca44ac13791ce8fcb09b413a914882631514098869d9fce039c0b191b90902006c70b413195ba039c2a2816f026219ee807848100363752098c16f01ce151402581310902006c1b6850f83a2073c0e68dad0f3a36d21b6c16f2a9504c6025816f0a0a136c07388790f8e6bec3e985091c5660dc764400980be01743b887c5026a06ac07a82b904b600241308c93265e021c39d82ad0e1e63dc011877708220cda004c00922563f9c01d80e70096058c8dc8481212e4e42004c0f504b600247df816f01ce012c0979831100e3a74b459052825f445c1f7904e8013017415c80f50a8a04bc00483411fed00260b780e7201e12045918509001104be01d816f04b6039c025812f06824784c1887f720e2457cc70810b06ea27e2097c04b02de0456bc280e70cf614349c7405f80ba1dc43e2811501de212c12d805f21a604c428292f10ce215140978de32142038c00d412f8a0a136c978812f01c6143c2858df71bda196c60340af8a1e142c598405f836e434c7d7816500be1a74853405f8a0a4bc402f80af1f663e6c7ce8fa70076081c698865b10160882057c04b06da428484c9831015d0db628292f12c9a20ec1d190b4822b01743b887c5022a434c1b687db84da09d485447c5aefe09fcce9981086db151486981310a0a0364978812f9be6006c8774115835603d415b82b9109619c412d811506da04bc81f8e8721ae427486681d90e9f196c54c412f82ca04bc06e8f770d3b0d0486e412f9d020d0474441158ce20174097811484b7015413c8086825f19c402e805f025e04c60b28fae822b40fc7d08e8721ae427408a90cc825f474c28292f11eee00ec09787c51f663e747d388110cb65ea2097d64d10760e8c741903b216e))) (q (ReplayFast.packedGroup 6 0x20ec03e80f10e7636a4be68ddd035a37ac98c83a706ea0d046f28de304266042110cded1f4e43cc866804b02ca1c5487697c301e23a3404580db25e6138c87890d53669036e045803727e902ae06a80e501d2036c0708da91bda37246f897c3097613ac2738df51c3637ba002c12f004628540048759230216f42e080090046088409787590eaa01742a28131000a5f0c07890c30156465c24291a281573f5c0b7804b015600f43dc93e5044a3384755422582de34fc9c840ab809605bc7048ea7006e16fa002ca11044a05bc12c8005232e00f421b94bd0fa6003c0558e0c800b096402580051b963f547ed843b1fa5096612d8814844b379c85f8f9f25e2373c860422181aa148c742413187460892097c05d0eaa1d642e180090046155c0dd87710866001cb2381c3079a59040978433000e1dc4a3a843f0dee04c410897eb262650e41cc93b9006504c637b80b705960a6cb368337006601bc028806b1ec21e74721412f8eaa1704011855703761dc421980072c8e070c1e69641025e0abc160870d120e5c7436e412face2113c0158ac080b31bdca63402380121d642e085bd0eaa008c2a98557035606dc097805923021f143ea80e5236e3f948e29069007a012c0b18273090a5f8a02cc7550b7a17043ac85c30012008c2a98557026a06ac0db812f0ee2017402c8131044202f40728fc904b200f41588d71090a1cec811908704220fbcc08827722dd0ac6072827102de02e405982c305625c5498994390982021c5138fc5044e013422f80331cd25e249cc44c182de012cbf2931906ea416212cc007201641ec39d83ef0422459c13b9810844303941388671017a3f249258221226e09648ef4221807a1214110825920a25f947de42219fe65f94837413180ba04c405e871501ca09c443c922d007a5c54989902f02de012cbf2931906ea416a0adc6530e7504c638a80e504e202f443c8131007a056c1108341083f2c8c2848b1a84433f04bf2905682b741ccbf28ffa826344e4809813120fd01663aa85bd0b821d6400480230aa6155c0d581b7025e01740ad83a3044201643ea919e80b31dc420f803d090a016405e8fc91faa5f9482f405980221cec108981104ee02f47e48fd520be3a9402c914e883f1f548ca422184b608821d1d7172295096e2408489233108860739197007a4184bf28fd682b701742a28671044a056c8d182210faa447a110c22502de465c32d825b044212ec7e48259230d096e06a8b250682398c8c3422584da09d4891415b82b6468a111c48127e1056e073816f0912056c01e82230cb608842848a3f27e1088e7db97e52099088632d82250096259c1a08fce82b741747e981c502de3f4c88e804b00764e42097c12f0cf21f54867412f80ba430c04987d50ee25e547d5910121b6410c39d810b025e0844c08827721660dd4bba81db03ba438c3ce90fe825f440487690a50ce204ba049c7152219008e00485c30eb217042de875504b6008c11080931c66056c3ea8f4482b7088c07282710abe1ce429b85330faa3bcc7b98f5f009612140ad803d272206bc26099db293e5e2a111c7d51e75024e2a28093044603943ea91b71fca471424282731255088e3ea917e8127088c3ea8545022a03941388093057e3ef48a18f37226d088e3ea854501263f542d281af1aea088c7528dc1223e589c13b8375229d08863ac90d30046096c00487590b8216f43aa82210faa3c52110c41f2602151411083a30fab03dc7314221a602151406a80db022a3d741a18221057e398c86d42219bae151411090a11f363a04291810309ce12ecb2b90a2883f430495f8e628047096c00487590b7a1d5402e8545004619e43a780e71bae460438a8feb2376012c08184810f9209ac1b6d14b2e2e44b2057c2113021008e057841f0a8a0db415f8022815f1414057802284b700243ac85bd0eaa5cec12d91c123021f1638a91ce8e9f3ce438a8f488cf342ec38a90d684b75cec2a2825b0cf20afc7b78093812609c47ae834323d1024e8cf918704ea024a33cd73b0a8a02bc15f836d083f3e0438a8f3c86db0db48fa83431eba09c48d1436d81ce1c5424482751256024c7e740af80ba151498082bf017a0db40578f0a86db03a438a8879269902be85e8ecf068602ba12dd73b00464504111cf6f04da15143fc4221a6023c543fc90a481270d0c7ae40238a8a008c073809322921c5424482751e4224ac7db40938a8a024c2a28f81022b09b43fc409381ce1c542448fd704da24ac79e4023a602008c84d87152151008e2a290c30e2a1fe478e40098eb217042de875500ba002404981150046096c110855706da4702110c25b0eaa170408a87590b7a1514110836d1fca3d148e291b72252286470a42218b8204542d885bd0ee215142198007038659c415582bb044608848de8fe51e8a47148948e1508fe09bcb37425b8eaa17042e181150eb216c42de80f504b619e433887c50356107c8348fe5238a46dc89481c50e9d1f1615c80f504b6157c0de8739012a258c03787d48cf364942ab973b2faa0ae47a291a9238a46f48ab9129069219e459341158ee20adc40487c50aa60452404c2b70aae045615a81c28047024c00485c30eb217042d885bd0eaa04542a9855710220db4011414b9eaa068a011cadd0ce2450409a877100ba008c13c97550e76) (q (ReplayFast.packedGroup 6 0x28416640038b62000c0028639030a080c07680fb01aa06cc0d481b5117a151401aced11ede38d4841901f012222ba001c0050c7206141018755120e03b407d806b00fa01fc0d98a0d276206a40da83df117a1dc402e83e912c6154400197152ce2591c10b83192fd6040420f8639030a080c97c875501da03ec06a93b10a8a21e44b280bf102a1d04479882b06960d3c1cf931f125601240118e5c800718e40c2820325f22e843aa870d01da03ec06a807d00fe4ec43b88545129230344a986db12b2031cb8b83a3333213ec1f782fd0f3a00d43f487150006090c8e740358abe14944b280bf006a0c6c40a87410a1223ccaad8be492a718e40c282030ee201fc4a4855f0a6a4be43aa870d01da03ec9d884fd09fe60e42f3879d0472562c4a9841e8fd3061410180ed01f603549d885451c2228446d587e892a7157c2928c0d0b2a259405f80350e82254c2848647152e2e2ca688bca92cf2b842848ae28aa31c34506877112ce5c54b3885512c8e0abc10881f7145e34ba4b3c967096a12c44ac97e119325c5c1cb49678e1a13f427f85010f3a28b41ca496596ba14245b24963a8ea53d426d89592c76591a3f4c7e91c91257e161983492b31b1ccb149498aa209dc22749378dc61b845f748db971e1a345c648bd800a18e43aa85b125f25f447ab485b82d24e42426c48508fe48723a7c1690e9d212e05c81ba8e9f05bc3a7483d82d205bc7a2483b8426097a41cc1bb057206f205fcbb50a122fa2002c8390b6200140bd8e5502b21cd405f48398f5216f43aa80050aae3bb240ac74135d90e6601483988f8b0fbc3e281f48fbf00e401e80371b7d056ec08963b02b50fde1c1873b0daa0fda3e3c7df0f8d204691b8479244d20260278e66900f13ac51948019bae3bac0b28f0c8ff309c449547f38aa64b523f6c475351104c600d8130815f02bc70445a58ee20fa40df97330b491f7e0728e848f8f3a1407480e11be11f16073861b12924e4233dc039007600dc6dd45bf8056641a260c4c1043d16961e8873a8a1f6494967850784260e3419b44c18e2a124624881c5039640ca248cf9703a2424a22fc1dd1f55096e3ec8a1304b6116e38a821e8877126c406443789f61244110403595da2ed45ae8b83006a2c6a1fbc2ff26ad0fbe23d87f2874f073c7f2412f8cda19c406389ca817702ec0974399805a068a1b6c5370a66676a1a0c341154e29dc5438a6d159a1b94c5443418a1229ac5408a7511d62aaa180c50d0a0e2a9a158c11f144d09de328994a84b7471c73e4225b2165e2a111c771324a41f210fc21f038a072c81040938126430a02dc04b00b5088638684ff09f612c423a41f581ce07d440288070f8e116c3f9421fa10a07447c841f3807a039c111405f8096017a0e9c0e51ae904be5118a391cea07947c44009801235d2065cf8b03963f62062c1c5039e074483b40b180ae13ea055c0e5018901960b48e32804739a438a8e70801b1dc41e4873a801303a40584005804604bc50a805d0eaa1d64004812f000a006c2a2802301560034110401b84e609ac138836c801b1ea42e187590b8216c42de8755003601940068481090a11e492597c300fa03c40658e191fd6096475c40cb819639c46ec901b09c6471c72b40cb80ba151406582591dbd032e2878e2f1b6e07cc0638801100a38049f28839022a5f341d3917b1bc20d040d68e1e818f6044018820d30710036032800d1ba2404c38a847f2016402427384e31cca404404581d52806031a006c06503a65f0c078800d1c260964759400d80ca003412c8ec8801b01947168daf0a1e1a540f9880110064f94180880b018e032c1b78375001a0b4c701821f2d6637ea0e9c25b015e001c03287710a8a21e4913847f243a074c1128553026a1cec12c8ec704ee01f4158836f06ea0dcc8b391fb04260bd412b4277815e09647638057010e09dc158c3a5107213d4402922503a2044a13bd22700ba0dbc1ba916704ee084c3389137066e0fa433d425981160734089973f1005074eb1f87ed0fce20f440183a536560dcc0e891fb0f3a4892057ce2d0e2a38a200dc05d015e00f412c801b2f8603c448381d31fce017415889a5138a277c4da89591a1626f2158c16f01b639b20e9cdcd1b4e05bc024939103a607541fb401b8562006c7f587151fc9006e2a2816f0036407a158cdd30e2a376212cc03d0b2a012c0b182590a0a5f0c078839901b60ac475a439982c6012c287939084b315140b1803d0b2a096400d91c10563058c025938f10764e449f89319074e07440a4861f17526a045e9425984b2385438a8e1884b3058c025939127e24c640a48ba90a1238d2057c771015e09647f1901302de1c5480597c301e2399402480da84b300dc025816304b25f0c07880db272207440e78ecb0f3a3b0212cc25904b746dc38a91ba84b3058c025939127e24c640a48ba90a12488a112cf5f0e2a3d8a057c0070a8a384c6e88e2d02ca012c49587151b7e38a42a997c30e7601f40788daf039a4e440578adc84431514011812f000a02ac00487590eaa4c041108225090a4432112c7550eb2008c09780050a8a02ac004930104421dc41128faf260209640b290d284b31514025801b21fa5f0c07880db1d25089602e8221007a151462e8de91bee372438a8f5b009605946f88db90f8e4e3cbe185530fbe) (ReplayFast.packedGroup 6 0x5e2c14c86ad05f60adc15e82e71b3a343c4f28d5b0fb63532356c7990f3a1d643b8975519f2257c98390df06c910deb2884fe81a3000c3d5893f254e5f0c6d187550eee004c3b880b301a2193ca6787073332649492f86ad086e599c485846f037a59049d68033018e0944b2894af09fd10de3b880030eee1d5406887ab299e497cccc864f016624fc009879d10f65904307846f03465c3401940d180061eac49f92a72f86368c3ac877700261dc4068884d034e250c3cd84372ede52bcbbd937f2c820bfcced9a832da9250e06897be909b000c3d5801314f206f2356d99706ae587a068c0030f5624fc95397c31b461ea43ac87550eee004c3b885950f3a1e6442680d110f65c5444a86ad2d5227fa356c60f0bce288c3cc879d01665b2cced986d053a56ecb8690df0e7200cc517843125de13d415e83030126250c3568afb15ee2bb4578951915dd27fe01696413022001c64e9766927f01c403685c890f7004c0de484d80061eac53c47778f561dda404c22b00651dde009877700064a9c6d1884d0f4e20240c08ccf0b92126c43d47f586ea1fd2404c0031011242e174831690f713ecd44976f10292136387831710011dde00980030c561e743cc92a71b461d64426864f0e6e1b5445797332e821ddc18b8367030227f4b548203144e21ec0ce8378909b000c31592a70f32004c3b8884d09365f0c92f85c90dee183c9af8e0b030206e2426c62b000621340c085c900e21d546d192a7199e66643b88cf90f3a044442387590f32004c101887b18fa06fc0ce85d725fe1cea43dd50b037e2254d3f930712160c5c14c887b0605242e40a84fc90f74b044b18364909b000c3158809a54e004c260d99f03850346ccb8357266a368c24b999729f211341ab85c92aba09dc697817b0532242a009c0130ca2193c3699a831012034431a9a8881a3004c00192a70eaa130406848098006004c3aa80d10c564a9c260c4c1017a5f0a260c2b92ed503463d580130d9603443d3864f0ca26a0c00186d3254e368c1f68a45062e118617692a281a3004c0019b4d0e6a19343b8862b254e368c3ac80d107da06cc98e8a4502b60044baa831705a633046928d0f1b3a36f467a40d1800618ac6d1801301a205ec44a83ed148a047e9d881ba81a3000c31587591b464a9c3ce8013369a1b2c39a86d50c9a1dc4baa83ed148a056c3bb831705a600443ac80d1035201946928d0f27a23672068c6d50d960c0c39a8737023e0344513445b8096202221dc1f5109a07ea1abc49710f5096e0e88ee280271eac00940af807a00dc0574223a12e3e4a011c49108b6032a009c013035e008a096c4970852169a011c7710006004c6d18755254e008c12d870f05324dfc1ab97c3084e5c540968223057664cca6342238e1e1e9c9bf990b0eaa2564d8684ff35120bd41f6822286af1c3c3b886f72056531a12dc0230ee2000c00992a70eaa096c37b870d095252bc2a89b152ce25c4c21d425b8006368c953831700461dc400996410eaa5f0c3868427295e5c5427f971104b50bfec5f85be825b0b042a883570bb6531a011c0130f3a1e6401182990ee25904307812d2b160aec1f485d8825b0fa4d3f40238f321dc4009964100461bdcc38860f26be068a011c003254e1e6400987550ee2109ca5792a72f86368c18b88950f3a06a43d487590eaa0f7c307809313fe04b449f8e970045096e4ac938906ad004e3868771002605ecbfa401380064a9c53a82b30ee20b1436e8ae1036a2b0415f82b90eb21d5417f879d04b602f400983ed036e13c417a81311e4a0194ccc805f0126118426087c48027000c95381b50eaa0ae457080130f520f7c259812c84b70bfc53a82b30ee20b1436e8003254e06d43ce875505722b84bc583f5057e59c43d483ed07d22a04009c25b00251f160728aab0f8a213492544619e7a4484830918108c2454217fca7505661dc416286dd036a1d5415f967105721ea43d38add09e60bfa570c4cb2f852b76bc580bb0bce183c2548a229583000c3aa8a75057e59c405e9996955702d49c84a81926e29fc5348a7331522a7a065c0cb03a207148314a79a54e667a21dc43b09b529de15d942a826304c400d911b04de461253ac003254e1dc41f68cf9333e06ea48fce35123e3b421abc35702b5024e04990fc94db211c0dd4427892e665c2269671084e1542535c17b1ca928ee03e815a879b0f3439b86cb330e0f2c3d343cd8ee21cec00683cd31ad28e61438d508ef31c343bc4a3185820abc1068a588ef35a3cd4446ad8ef21ab2511ca99151e2a4c54a8d11153d2866ba0987e94272a6c3468a9893ff28444a18a8e93f31a345b4496582de4c5a4b1c27921bd254e0148236929356f4b1d9313072d22f615682bd0db922be36186d505992056363954290031b04cf442439452090a032c06510011fa637886730596591c221829f19322d6a2a8c2af2a5d0e7eb2384da86971bdc26b40038eb216c40014243b5ce00ca107d7ed2fd2068a048c70f05f9001651784fc800700140c286390eaa000c3b8805d0122154c2ab81b1041d024600281850c725ff4048420fae2a5ccc10193b10e7601f4b1d82c6812300140c286390eaa000c3b8805d141a170410193b100fa01ac07d80f3058e0704b208091018e60444e5820f0599024616396472c76084437884430066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2834345877107a20f4c0cd96470e7628a41a09313058d0d0610a82171461097600b877108762834b2085c327621e7c009825d26ba23c4bff999f00fa01741b68a7511f9097609780170ee210ec50696410f3e5c041a0836d333e01f4035825d36850db62df94c73506272a12ec3d1081a066c12e8cd304850d063b88a0d2c8223f41e8999f082601acda1819d065e090a19bd10f1dc240c40e68340825f0cdc05e812e866f04bc19b836d0f3e004c00b92a71b461dc45a48c19062e0b9415e8a190abf4d742ec436d8026368c3d1870f265e2d2219bc0130ebe50cc00b812f035e02544088771141a590421d892d034601741b688fd0abe4b5419b492d8ee21d7c1e8840d07a61cec02e944500de0a0413d92e8866f59d419b434b89520d2a097cadd025e10ec00b8ced0bae368c49f80130ee23354496875e99db10ec00b83cb002604bc9538da30f3e1dc43af80a3030e333c27e8c1934fe6dbcb204c5b9c7e440a097c12f15bb20440e1412f802610ec40880170ee20f2c50696410c1e1d7c2e194330f3e69fc05185bf034613f40149839350662440978387257529b603e83b6902310ec53c8017002606a40c293b136de1e7c3b8943300ba1d7cccf97ff00fa255ca2285350bae56cc1c3983915b910ee00999e0802f182400b41f583ea07ec21d8810802f005c05e8c5b14da126c2e4818124be06ea670ca6914fe2a7c4758a7294cb29947704cb58dee0acc36e4a6d802e02f45364c7d8952620a63dc771133e5a12536cc5b254e667c00b8a6d09b5316e00b80bd002e316c62ec5571429316e25481bb333e1464a7a468f8d1e31ea403c807174303949a74b438dee0b32563c16302de3fb2535c715243528b605e81ba84c71bdc14d82ca83a71b04d0d400983a60022103c20704c5212e1bb837523690dc68038fcb06e23fb200bc609002d1ff63af81112fb5005e3fe80170bce4a9c55e999f002667840de97d11095255e3af92d528891ff600985bd33c2170400b85e70ffa06fc0de97d11f92212e08f884a8ffb16f42e180172762004cbff999f00fa03ec0798a2d038229ac2ab87f5a62a3b842d287e9ac3239023e4c0f5265e01bc03b45a592ae4242283c7f5233912d65a18ac7038a0f8c3f48715206d0c061809079039e3e62180c1c9299500d60328fb525a6436497a810304e21f2200bc609002600d400b8181108e0c0449f8da3254e17244fe849f174206cc0db931d33c25dbc06c82231c824c543fe8ee0860300d40098017036e06cc09d85c12cca154c42381810ee2678438685a5057612d200bc035060218a427584df09c6004ccf08181093617242a988470e1a2af4035807d0ee204ec09a80170e760f24bf3875f0aa2141ca939b3e981b058c72082591dc10c06304830098130604c90845529f200bc537835902790c0618080350302004c2e4849f16912e861af875e86030c04009924c860300d42de97d10bce004ccf081b3036e047c5a4910f06021d6c8e891a51c824244818827130592d265a4924c96f70fc467c4b49a34a1c5492d40358c1200d24a1cf1f128639fc0e68f98806b00d49538b49333e20e25a4c0350026368c9538abd145a67843b8999f03762d6c92687712d262d225add78b058a0a644b84b498446116255ec49b0a45249e39d89270ebd28b6327864d365e6dba4a1c1c7038a39ca425c45924991fe6286915b20621fe47c1423f81de01da08fc23f35a100d62e185bd006a0ae408f44b5896a28644cf805101de316a3f4ce5920c904be07f89430fd100d601a85bd0026678438683f307d201742e185c10a8a1dc4506884b037629ac16282b312e204bca2b82fd010e09f43f4ca1b0ebd04be291841306de04bc8128f7507c6589a097c3f504460d0201ac5bd00260fcc1f4805d0b8615140da999f2e4601f406a80fb01da29ac277812f006913be386829911e20bf4a2283b725b2620c4ac9313098a4b02097ca6b01aa01ac03e801333c21c342e0877108260dbc27796470e7614d43f4875b070e04bc563983909fa256410b8a2d0e2a28c698a8066945b3cf47eb8abd1d551fa639d85370ebe0e5c51689590fd2157427e4a2da626199c1168a3126b113be035807d145a5f9c1c68331065e1d7c517986b10b213f4d9093a6847f08fc84844b585560ad436e9527096212d42778b5b0826528c18982e916912d6e39d92d5071a32643af806f2cfd2d26b3f875e88b32a3c2848a968447088c84b845928692d163518086968744548644ae3a11a0714816439f941a0e7a570c4f505d61a2256ec0a309f92b06b8880a309fd1f663ec822295571a041cb4a819f5e0794749442589b659b42548497127a109427c425ba38e096c73847c58f8a38723fad01f238245ac76881650fe929d619b90df05420bf2522db4d0eed27fe26d802b095e54924e2c9c527e1250e79682f501fd21ee0259018909b462c85e81d11f9d1dde36186d309a1004e3bb80bd00250ac639b873505611f6e19583668d5b3ecc88881dd20910b9e0869a0481a32c6c5958b1d352a2c82009c7770026000c3b887ab254e368cbe1893f01a20b9cbdf879b0302333c27c84fb0d8e1b4c04c84b12ede33e4088950300650b9e3cc879d0bce1ddc3d58003254e03440d887551b4606046679999108e5c540d5893f0f521d6400987710c1e5f4451180bb09e6) (ReplayFast.packedGroup 6 0x239cc7287c480b316dc3ea85b92d5a16c42db81bb031601643619b4d02ea2034078928307e61ebc3088cf51b3232340ea82bc80b316e4b5681bb0b6216dc1f987af00b2148c0789283300e184438683cb01461de42c281bb0f5e1dc40c583ed0aa20af472f8eb71c72034412c834703aa3a7202cc3f30f5e16e4b5681bb00b20f2cc0340598b725ab40dd83f30f5e1dc4941870d00b1261e5528aad0bd62a9a170c2e104920ff45ca49578bd62a824a9c7710b7268c42bf96bc90f73cbc1e047c5942a2af224bc0e501ce46721f8cda11245058e2be999902c607d6027887a82c7058c3e281f4825b125c2ab96a10eaa33e41b1835907e204b496649498d9a1b5c281492da63a15fc1ac8da10e75248e39d835919f124361f68cf88edf1dbc0f98b7a8a03140427c48e78d4e1d7a44ac283042920f692491a10e2a495a41bc4973085207e14d8a4c902339047c18ee12062268447343a389f66cc4a144131874604c2403c7752ae91ff637b895909b11096b2296590d8a10921f8c3f10f5d1fe68c08eab1e7a46748d180492bfa00e475647e98fd23b823f9c6130f9312ccc004789a49238f425e922a8e9f1d3c41e46ad994606ea33dd33926861e1a33cc6510c9e1b4c3659a848ce7482490b919089df13bc8414665a222431438a90fe8b5b40f482487152085157e33c90ce8a0f629c20d425d862a0c4c043416382de058c7f3425984ba3b7471e91cd221640b40b7825889df418438a908e899f05a47a344c19af26002248cbaf0d1a2ec222dc2332ce110eeb4c871a86db0db457181cb03a23e4a1b6d0451f5e077488540138026412c7da81dd22250d6e07894ae8027004c0e281cb20690d5612e809b221d0d2e0ea81d11ce50d06116867284b7096cc8b41e79f6a444c0f38e9885e70bcc04f433789221ab215eca9f15222a54d4a8a8e855b478c25e8e1e850f39dc581425d974228ca065c4a50081026e6069030806b05a40b18efc80273e640e890948013002400993b2802f032cc7e4009802e00240d58035002e00240878181013604f412e88470b92126c26d425d8c0618a42e284db13fe291440f95150345026e0048c5d006b005c00481ab002e00240878013006a097404d860f0c1269fc953935d01a509760048017021e060401a80130ee21c3430786091b464a9c2e48abd199e127c50c84fd27121ff201ac0170012043c00987710aa600d468c873b0e1a183c3d183d134fd00d60048181002e004c156875b33c21e7c01a825d0d861b54da9899f184e6d04165425d8026005c00482ad33c200d42e085530b7a060444a87710e760f4415e81ad0f120b1cb3293b1286e0a1cd878087062a104cac783f504b90af61ad82832c7500d63cf80170012154c08787710c9a29bc37883d130e200d2156c5530aae1dc4b8a875f035a0ab43d182bd1a76308a15ecb070aa6060439d87f306a90ab658386cb00321cec1b0963a84870cac1b5412f941a5904b38822d048503fe37894c68013182407f800909361f5207fc00901fe4a9c55e812f0ee25a140f9db4d142904be009800901fe4a9c38687a30c1e2af424d85c9002e1dc409784132cd20162097c7a3079661a426040ff825e1d6c004849b002603fcb3280fd050e31ec18b40ff8c1e004c00b8009025e1dc4cf0870d09c6137c07f82c7115e0a0c0f9935d081a4cd4b599b3e83e75904a6381a300ba1bc44a940ff8012004c00b812f0eb6137c271870d33c2151427588950bce1dc41e581a90b7e201c5069a412c821544a6381a30dee19943788089144603fc16985ad099e4494b698e4081ff010c1b7867b00ca116c4d584cf01fe44949ba83a508f220dcb9f8e30825f004c3af85c30012126c00b812f01fa0a1418b97e92fda183c9ae81a2825f2834009801700121d7ccf08771025e0b1c58381f3103e2854c348abc83e71d7c1a98956825f183c004801709d606a44038013112a67841e587712c821e7c2a285e7034616fc05194c709c60224d2085510dee1bc4ccc867b2e7a116c51189ab0b5a3b9c13997a103de03fc24287c327be02a46ed8dc681ff3b340e69014801303fc00b812f093e00242e4972700266784307879f0ee2590404a849f03464d741e8834b2f161ceca30938909f900d630781a28013004c00b812f01fe67843cf85c3093e1dc450680090f920af4156855e8013183c09780170ee22834b20801301fe67840d7879f0b86069c2a280950eb6127c44a85e7034602e49ae83d1295e591c00494610d46333a004c0091e5a016c27e96510506021c01a8c5b0a0d00d60048065066e6b6c7458271006a1fe40f9922e866f248c3fc91a481ff183c07f425d866e493207fc12f002e1dc424f80ff24be004ccf0870d04ba127c26d966d068216fc49e434b8ee259049ae83d1081a1cecc5c854284bb004ccf083f50e1a04bc00b8771093e03fc2e497272c82497c3ad88950682028c12e94c734fe676c27e97250aba0364d2082bb05824b5c486910f066e261c283425d8c9a1a7cb209a7f06d903fe307825d038604bc00b8771141a590421d83410f3e170c24f9a7f06da531c351820f057603fa1a0c3cb038509761a585c3276204bc24f801304ba6c3c351808701da0d0402e84ee8683005c0d4812f0b8609743519b0f0d3e10ec9d892f90eb62254009834100862524163434180ba)) (q (ReplayFast.packedGroup 6 0xaecc03801b1d761ebc03a83e908c200d215dc01b1d7601d42b182bb0b06160430887af0fc20bb4c418c7d0b6203761ab8ee1249a40c4887922f247e03740e6848108ba1f8c3fb975a857716c403a801b0d4e1ebc3cd82bd0576503a15ec0750d4e1ebc3b8879b00363aec15e971109fe0e8c15c8cf907925c740dd46a780363aec1ef85632f761f8438882ed2e2213fc27d9af5094616140f39b271dc240c488786a715662afc566960d0dca010215ec7af0f361dc415e446180ea006cae993b1057653d41f683e90dae1b3ca638cf910710d2e2559930806b4a0cbdd83df09f6161401a9b27249a1a9c5678acd15662afc543850b221e40c439f88fb2f626a52172c6e30f8101d61f9807485b70b9417786dc80eb5abc00d834b300e1ebc03a850507be0b6c2f384eb1c460c142ca87c7153d0b6e00d849b2cca5abc1a598070f5e01d428282db00a216e41ac42dbb00e1ebc254801b07be388c23082db060a1fd454f446188e61c24281434b80ea006c24d9665097611841a58081030a574cbb882b92d0a332467e8c7519363252230c01b0936599425487f10f5d016675b8059205a073476e434b80ea5abc00d849b2f764a0c07e827926c20fd4282830507be16541a5846109d616941e5820f00de1f52230c46103cd0d2e16d87f506962b5c7748acc8feb1b8cc2e8ad088c303f424d805100ed01d61f9801b09361184c0387af02f6014c03a44618b0a160c00d849b2cca12a423087f18ee25eec3cd8a7688c311843f0c3e908311f5612e841883d707ac40847c78dc61dfc47a88f7114a1ef438d861f0dfa2b3a16dc6fd0df62b4a16bd44f05ae0b6c75147c58f8a1f1c0ed81df1ce51f1e73f81e51f311f16762900703b241e23dccae90ef36dec970476f945e64aa3a7c3ed26251ab62549a8886972b1456b41e78696079a353db27154d0d2e1a59a7c8d0f1bbcb224665a4b2443c0e890308b5b06ec01398dc88bf16b4332871508bd164e37e8a0482331ce408c44f187da3312277ce611fd109e613c890a829b0fec0a644d38dce1a1a265c38922a5125e50c9b3088ff14d4d73445989624baa0b4c1691de9109e2da993a87e318d447c43cf8d4e116a1d3c05119b10d8e258896886b3126c03a43558dca6ab21a3c3ed18d509663788c56848f037c3f041f38bda294a0cac7411031058e3b98c72825b32ec638410d8db63192070c3a7235d00d601a8eb703ae074480040dba1723f2c0e68ea2815f100443d409b88121004533405983a207547364035a422442a00dc01b0eb21d6c01a8b48807329ac905403580361d646d08d9f00361d642db80591f921d6cb9d85b92d5a158c0db809b015e443c7c191a524b640c49179259006a00e4139848524e61fc4072804b0f7102be26584e91969016600d87591b3e006c3ac85b100b20d7c6d08cf880b3006c3ac8da10b725ab400d875b0eb216dc02c809b1c82443c7c191a524b6496406f816904e640c41aa81d12696139c23f923e813716e4d3283853461016600d87590b725ab42c3809a8037006c0db80592f7601646cf801b00b206cc0d6856301b6038400980ae81c316c42bd83f081b716c400d8059125902be720910f212249648d2903101c2023456393e312ae065204dc4eb06a9024e29c860d0bbd016600d81b301361ebc02c93490b621d540d681b7025a1f1c057976b012633e41b1835912a61f94966930306da058a04dc5b1003601649a48b7b0eaa5daa02cc01b035a16dc0d9809b1f92148c03580f12a3e1ebc3b88611300e01641b6810d14864cfa02cc7552b5a016432680da80b316c400d951f00b1026e00d81b70135036e5098d9c8137006c2d8876f03e601663d787711219006e04d81af0036036c04d81b500b20d1c887924d24b242440e584588133072c0ea8e7a8037026c0d78059269216c43aa80db013616dca8f87af04b2601c386984300361ce429e857d07461de4028978b056628bc17a82bf0429006ec03976b33da4b34006801b0b265a44982401baed61c34c0384ef036a11b400d84f1044a091c754401b907a06d404981cb0e9e125c3fc84ff057a006c04c8c9908260b4c6424259813606d451640db813606bc06d85830b02026c02c85b90b6e06d488784971b4201949268f8323a2469491f90311b3e2d6c12c4347817a026a12cc27108f6425c9a540dbaa3e18443d7409ba506026c02c85b104b236847208f8323a249348d28d9f02d609c41a3964101b606a48d282711f0605ac72080e1006e49348879b2710f2271206dc0e11b3e15ec2c08807247e69fc027847b01b63b821a3d1a523a209c47c1816b1c8242441a381bb2ffe13ec2c2980f0fe90d1e8d280e1249a16042c1923f2062013c23d80db305a3b84bff910e857b13ec1d184ff00ae318a12cc3e900b24d242d8875501360fcc3d7976b0c221c3421383ed04b25904d3f8ac084b316e43aa971526921ab40dd84ff09f6080c4ac857d1475026e94180592cb216c42db809b2ffe12a426984fc81a357b4d18409b80b2136cb3686992cb216c452285b7084a24f42bd81bb2aea16fa02cc5b70faa01642dc96ad0b6e034429180d501e239047c1910f1dc205a404d808b14ca160c0ea925881a3016428c92830b6207cc2dc96ad037616dc3af8f2d01a2066c40383cf079615fcc6780d306a9034628c820f0b7e) (q (ReplayFast.packedGroup 6 0x2afe2b385711fe92af635284492e29201e29588069383062c4e04ab58ea625f2230d97f2fa611bc230440595f610145b64ab3945257b2288c0e30a212a9e37e8a8b8e9617d4a4a47c785421f1a543d5d3161911ae384846b0d421a0a126c24d0d461a12540d8e71e1d224644885aa94eb08e4b0d456ba3ce47942b58ff094db1a2cb8a4a6b8e1609443444a6784aa586a11ac2353641299639f87411639276e4ed993694a31d045284a5d8a6a4fa21e3c31d078d294e3a09232948b1d4c19088de9483112c52e46f98df228ee93e88f8924f355c3af83b3124d084e1098d3294671b2cc128502855b0ab48f540398072464a4b4da83274e498a122c24512d2439a0f4c1dd208207a47c44a3182d2081478b4a23827204ec1db4a199a3e5ab2503c8af26520b1a502c7370e6a35124d5c085010226aa0efdb871a3e29b429141db83b63b0c80081d920e9076e0ef8e7b03b639b24ffcbd3170e0f8458f49f7a52e0a64b9b49cb892a53e24e2c05302f228f40ae468788a21a1ca7c49ab943660e2122c9690489267eae98711133d268627c988d09f5267eae995891a3d266616d8418930f1e2c3d7496992d203147ca81d71f19078e3718c0a83bb07740f18fa492f305e4bfa4969839207148014963844e08524abca73153e0f8453f49559df239424a9c0011a325ca464692bd18dd02ae13880aa92a339e454090e4925b1d0437a43418de20d02491c4cd2aa92436373873d2c25114e22a8453010a5ed241fc741063a20fa485c4292e7923ee92a90310ada48fa122d04703b63ec2073c0e7048923e61ff93bc91931bdc40a937b09b20a7c14d92e485770aec46448eb8e224a5a473c5330ab5007600e9aa891932dacaab8ad485772dac1fd88c8806b0aec01a4895912a59fa464c407151521ee2a3926090f305cc6fc483d8e7e1cf43a08b38861b022c186481d83561582114c22906c91f1e12882fc8c331b2417e44c7898e1b0c3c58619103a1ebc6af8cd70f8d20e65f18bbd086a2eb230cc4c7103a33d46c88619106f184c6cc481d99aa131a403c6fd33e617523fcc76d19dd131eb2784c68fc32c84a418b1a8fab6d0c4aa44c78faa30f426387d50f5e2f2c5c58beb17d22f9c54b85fb0e9669e437e88ff032a1eec5918beb152e2e2c2008bcb0fc22ef4a5f9593175a2d9420b998d347d131e3ea8c3d0f5e201c3ea9255364a138c27584e9247e1fe496e8d1f098e2634818856d1525131ebe884c6877b0ef446f4819876a4db2404d1ef21ba18648f9461b9032202430c861b24852066882910b0c2e43f2270c26f09c1204614d80329013492430e9250900f443c92a861924b11fe620c8ee1221e4854170940915411fc629987f30bbd1f8eb1987628fab1ebc3f187af0fa91fa6ae994a28fab4fb43ea47e3a21e495430c87d48fc354e409d928f0e7214dc29a81c306d6025440447d58c2649623e3c7c117962f5c5f58be935c266fc39e8bbd19762f8a3e0cbe917160f8459141e5800e10cc05e817483bf077c0f28f9288f711ec240921e8d4f40840e792088b5b001c24284791b0116161fe88ea8b07281c520843513ed13de5e18bed086a2eca006d51f00190f36003803d00223304025816502165222006c3e9001a0f3436984d18c164f121e6c01b079a2f9a058c05101611186129803288bb3b740e3908c879b16c400d83df08ba2f0a15ec81d12990036006801b17cd003623083eb08c20af42d8801b079a00345e143cd8a7218341e6400d88c20af400d84d100360f7c2ca8bf917ba52344bc98070c221c344558bb3001a187c254857d2dc5134654e85ed17b9118615e8aff0b62006c9418bc300360f7c22ecb91153a2fe45ee818d0bda14a4d9444258e021d24a4a435788022e4a1a5d4ed11510bae34f9714857b0af42d8801b07e64a0c1ef8bf917f62f0c5ee9a2d12f22eca15ec2bd0f5e0fac941801b07be2f745fd8b9111362a7215ec3e9250651a42d8801b17f20af46128c1f156a2e643558c1c857b2fe45ee852917f62e4456586ab15390aee5c883ff15f108fe2f5861e806b2e9456a83fd1611006ea8f801b006a0ad411f86d30d86001c21984d1057a193432785b7286e0aec3ac8d4d1b3a361cd9d84970c226a24b5a82b90b0a349463788c9198212f41ba8b72857b1ebc15dc5b70b7201d424b423f803603f424d8035000e10cc36182b9101900d61f9803483d70d2c26b40ddb06e58844a8407580a208fa01ac5b1003601d415d98070f5e00d427b84f301ba0bac2c183e914ee1ccc6b6839b2819037607780512ba60a4c03b4075806a16042c182bb300e1ebc00d8ebb00ea158c71180dd03d60ae40d6881081bb620c63e80dc83d700d430582bb300e1ebc2c1801b1d76388c03a8581250a0a4c15c846103761fa46049314806b16c415d98070f5e006c75d8075006a07ac0d7987d084a4a0c3888837221e485492c931503ae261a0f5c0350576601c3d7801b1d7601d40f582bd05d66c9c926910f22f2424490a903101ce0ddcbd842bd803603bc75d978b01a60fb42d641eb806a006c75d80750afe16140f5871109f21b5c491883883d73aecbc583ed263a06ea01ac2bb300e1ebc00d8ebb00ea158c27d8585006a06bc0d681ea806b01d427d84730576601c3d7801b1d7649fc15e871135ea13fc01a86db133257444b183dc857b) (ReplayFast.packedGroup 6 0x134db1468f8da61b5439b819f19ae0f5434780510f3a28ca026d51f00991a3e55b8836809b1d5c0d7864500020132322c00708661cd4397864d05020d740ad404d800e10cc36986c309b21d5c026868f01fa0a143d783172cca077c1698477091e642c41384eb1a1e31bc6ce8c8d04de1a72026c007007a193c3298339076a0eb4b87940b283e5d5c0269825099e04ae3e187e7000e3644654812b198104160de8645020a33d2322c2b9037504166cf875703760afc0009909000e10cc3268d911952336c69c8d9d0906151c0828b993676282cd2143a1aea6042cc848127800e10cc3bb864d1071042e39b86450216049c3b1882501020a0c1d08c73035a0d921d0c1270ec6191441282830742042c36a86c30d966cdc16546cb824e1d8c322882504fa098430a80112eae0134c1284cf1839049e0858127035a34ec1d3c1ab1845049e08586450d961b5409380fd050a0c5c48f8ebf304e0e9c181491f824e1854322810b183e247c3d6862f0eae0a1407e831713ca070c15a86d300225d5cc1288270b5a364c4f896b5146527c6003803d283e1f0cc23880b1a1a348cc448d9493cb0a1439b9b37035e0adcbab836b18f660942d68d9313fe24aa093c12703860fb4347c6d50d865d741654127923e1d5c322862f183e042c30a8007007a10cc39a872f0c9a193c3299b3700225d5cc1288270b5a364c347828102b65e7419c970f19261f0cc2387e7194e049c65f468f821606bcdb142e7800e19344f88a03086a2892085c6450e6a1b5439b86530ca2279434787610ec620943d5862f074201bc13e828336c606dc5188133294a00cc521837909ce10642c5839305ce042a518c72f140a20941418c628d1f191448f862f0e5e28144f2868f037e0d7c98e9757304a1d5c2d688271742004430a8a3104c20db46354a318c8a1cbc50289e50d1e06fc1af817f2ad23a82347c91f0eae191431787ad13ca34ec30a81b718f21f3cbab98250b5a1a3c6388133144d1a3e028868f35e6364c48e49e58c2a28c248fc6450c9a193c3ae93d52951133e26780068c8b001c21986d30e6e1934361891f0c8a1d843b187ad0d165c9c6a189e516f65ca426a8c7306ca085c0338d87097a31ba639c10f0e5e281409e4b7b8c8a247c00384330e6a50443b1873706ce5d3464e8007086619343bb976693cb19143b18d43123e2dec4f281be96f719143b1974d18ea1cbc5028c628c8b247c62b86150e5e193c3298b7b02fe34ec6398c7f021e346406c8a050c8a04f43d58757075a5c3caaf941f19022e846358c85082e2542642ccd700ae61fa63fc91f037e31ce48f8d8316f6315c30a864f0ca606ac322875718e20eb4099970f019a324c640955f00222e843478c6a98e31cbc5028d3b02fe1b54361931d18e2528c1644c718daa1b0c1d78c7118e65ad41644c738daa1cdc1ed868f12ae356a638c6d50d8631c41644b7b96f631ca63ec0070866359c6b08aae98e7247c0e14b7b98ae1854327865318e631d4d9b801116f65e74b878c93009a30725bdcc75366e31cc3ae87ad183e247c62b86150e6e194c1b59b63050a4cbc63d892b16f65ad4c48895112ad2deed9b8c9316f6015cb65810118fa34346538cbf19be348a63ec00727f232a25bdcd9116f63672495c011000e10cc6ae8c9f1a0a32dcc9a826f125531ee39b8cd730a201b49654c75923e06f2639c7570c8931960038d5927f2327a613c98b12b60f844f04c1d983e001c01e938f27e2224c6798c1d27ed0fde1c383f6923f309c0d68c27123e1d8cb46872f140a0fb4631d31d0215247e6318c270c8a315c30a872f0c9e194c3ab817f1a760d7c0d68a05263a319414294a318e25ad4c6c868f05a6247c6c88cf518de49dc66d4c719742004439b941f009a0e6c63597710d1d2e8663f8ba098d7001c01e81fb19e9319669d8c4298c706dc6134c099812352c6794c2798ae18546134049809e01246434c5d87da5d3262bc0070902120c6c24c27801618540d78a30983f5e34bc9400b800e36446c38ca9001631ba60ec00708665d22132c0070866365c6bb8d8d1a7a32b40b680e904ca3812606c283365d0f36141836482170044003864f0ca2364467a8cdb1a1e3534660848304da593408581c50fee0f34b188563302a35f25bdc007007a5d642418011271e224c9fb8b7b3309302e31d875d253a1d82604c17302e2339a600c35d05952e86679816719610136026804b19652e6668a827304d66df4bce8d1296f7151c64b40db85b2036a132c26b04ca33fa5b9c07100d6148a1b8d20b0c3a483a16bc37106e60b5a5adca290ab52d163b992de967320041638815266a08da425d1651096401a586d7152fb9133e23c84831af50dde00d800885bb0b1cd0082cc85af0ddc8ae42c585ae464c8aa82dd1d6105ae0b5816f099d05ae869816b1e310816298858e82d305a410242b385660b1436e4aab95561d8a52bc59100ae295a584cf8124a6151c9164a31800e32a466d976d1b2108161028a3102ce3baa21bd877086d2c0e581868484f30adc13c821496071a845a24ae9890e16aa571d1f10ada3fe256ec07d1a812b5e0b68ef082131bdc0844187830e17222b2c56532e52b4e2b08542959f17a42848c00959b53b47a14acb8bde362cd3d4405880a2ff2563cbf304822be2562d2c728de2332560c6a5296d)))) (q (q (ReplayFast.packedGroup 6 0x11e00080110d861b540268089015a1d5400880470016000431b873706ce0334db140ad8022011c0008089030a002c07d849b010e1b0c36a83590ebe0a0c1644047800202240c2800b01f6126c04380110d861b5447180468113000400580fb011202b43b19b69104902b60448001200a002a044c00b000218c4605404785020b22005c001008e0224056800b13ba346a005c001001602242a480ad00221cdc1b28007086619346ad8d4d1b3a343cd9d88128113011c008800b000202b46cf8755000e10cc3bb873736c603341b3813b0111033600384330e6a1cbc3269b6b02b502b6056800a808f0004005862d0b6a19e2005c0110002002c3b1804711d2020c9d8800b0ec61d84008804711d2124c00086331591011e00384330eee1b0c3978a050ec6000436a8047009b06c416640479a9a001c39b864d06ce32a4ba6912f2ecd002e00081831b3e011c9d880111b3e011c3ab800118ae18543d58633061e01346118d3b00150136142800119aa004466b86c30f161cbc5028183000e10cc39b864d0c9e0adc0d881a701664b149658a27056204044a788d718ca31f44ab8401171e2e145c68b910d1a2c22023c757000e10cc3bb872f140a0222008c0010022061400680470c6e126c2e4804983662832023c011001a00040c2804700921d7c31c81b3141a4a9c1014049815a0042023c011001a000424f81b3141a497c31686788023000400880470ec635a43ae40478002004407d800708661b0c24e88630ec218ec0da880c802300040d98011008e000400384330eee1cbc50282b50c9a06d46c88d9d1b0e31bc6549b3b097a151c5ff4047800206cc00888e900020ae404180492761004600887630c8a011a024cc570c2a002a008c00103660124008873718ba0da2024d74d008f310c0da80008023315c327865336f21d5ca5d882700220ce41af959306ba5c3c132401180021b54361975d36d9000608580cd067201346cf87550002015409980570b5a011c0298011020900060268d9f0eaa042c0008049000e00f42198737024e06040668365056e09fc4fe8d71037e346467a8d9d1a9a32344a980d902de09d459f40cd809201346cf80010daa5dfc09580492e660004093804d2efe367c3aa810b035605ac09a80cd092d05ae00384331ae200f498e801119ea33043f297e519b504ce099827504d2345a099cd4f04ce34a2093c04d1b3e042c00080490daa346c093812b919e0fc2093c10b0002346c0248c9d0e6e01346cf8755000e10cc36a86c30c9e194c6b881bd03866cdc97b8d0f02d6349400889d0821f014424b410b809a02b63ac8d9e800307940008a0d0276000450680490c9a02b40249b62820b001c01e8104815b50e445781350166289a000c04d1b3e1d643aa8007007a1934085810f067233d469c8d9d1a9a000440b84850159043e003803d086604c498e98dd0022043c67a8d9d1982336c24297e4821701240268759000e1cdc32683672ece356c6a683431951041667a89651a990226003864d011102b64b289ad139a10d44d24049800e10cc08581050c9e1944026800d3506367c3aa85ad015a0fc43ac810b036e012415a81ad000e33d46c38d4d0fca31bc66d816f097a091a085c0ad000e10cc08582b902e9042e3278651009a0034d4180ad00920ad4003803d1b3e1d643aa810b2a3e33d4687816b1b3a000427083770f5d042e0568d9f009a0fc4006862b0cf104160db8174815b02b43278651009a0034d418007007a33d46be8d390002013c23c8d9f0eb21d546a68d9d04ea05bca1f939106de54ec66081d1039a36642758c8c815b02b400384331ae2193c328804d001a6a0c01e8cf51afa34e4bb58d9d009e09cc6cf87591a9a05bc9f740ad8fba0132044d76b09ed00362da800c809b001c219872f0c9a042c0268763181202b4082810f1a32049c0958825140a1ddcba985830356289c06c808919ea361c637930b301504ae39b808105060d9463940ad809a1d8c39b872f140a02b44128283024e0d9463181bd024f042c0268763015a209400384330d8601f424e880d036e04160268763015a209414180071b2235346878ca90a8e0452056c10b2ea61cbc502812680930124b5a8c48809b013469d80ad035a0e9a056c105037e1cbc50280ad009a34ec0bf835f263a04f4bab8101304a209c6cf8757099e2e840088d9119ea336c6878d9d198235f41ce81c50fee58c2082c0ad009a042c36181b70f161b5439b81b707b633d466d8d5b03ca02cc5b987cf144e330409981c512ad02b60268d3b02fe042c00384330e5e193432786530ca204140878c7306720eb4b878a050eee5d4c0d58583006602246c38d0f18de349425e80ac820b01343978105140a5d4c0df835f263a2e840038cf51b0e336c6378cc1097a5d82082ccf518ae013469d810b000e00f436a87370c9a00046cf87572ea64e740db83db1b22336c6878d9d02e209bc32d8a3f186e2e8c0c681fa809b33d46cf81050742307c085804d0386307c1d081051b3e00043ab8007007a10cc39a872f0c9a193c3299b372eae609441384cf0d1e0a040ad979d056e0ce4b878d1502551a3e0858c1f074204146cf9b372eae609426780f70d8601343c587570e6e0dac495868f0d3a0a143d7831703ca077c208990b12ae13ac73c469d82160e840828d9f183e) (q (ReplayFast.packedGroup 6 0x40420b7c16f01ca354a158cc41056249a213ad88f30ae113a138c27104ea1c6204dc09b0ef10dc61b890e8812f025c1bc496f909255ca33cc1752891027604e867892ab06f4b3581c0919f2a741fc8b90870b0e142c644998b620022152d5292aba12643aa96ce84ab10445334155a752095492e870b318e0a942388cab19320554ae3487b8bce034455b40cb8dd6032a434c06b00e2148c0604861afa2557c98e857f0e5d1fee0bf8c888db700346d146cf858e200440a89f68c3b50dc3b145b9a3920d0c7bc444183da316c30e8eda821b16b436783e9021a5c34a7a937d05de0fa414e88cf04fe03f418b410d85b616e408642db866a065ca53410d817a0fa414e9611021a233c9be827f0dee1dd436d927105b6110236dc0bd07d20a74b0888cf26fa09fc37b87750aaa065c220c10d2ba60c5c09e80f92e0a06e422087fa8b730a741f480bd197a58422dbc3f512a915f65d485f715590f4e375883d0ef5088e111895107a6083a29dcb13161e2c549b28b1088f7067c260426192de5c3c3b141f58e1e1e8a03acc31080e21ea034c57f0afa14ec29e857b0e6216dc2dc80750b62158c27c86db127a49348d2923f245e40c40fa847b01d225d401e886110d24f7c4f8826100d205840b28f8323a20eccc6e49f18b7216dc6e097911c81279681091c306ea45b24eec47d27d527462da8008939b511c36149c38222595433749ab80a651520ebc76303ae52aa4d2d5931aae3034ac7415f88fa057a4cfc4bb0866603c25f84a31333140c72584f892f3529c936927092e315ec004495f88965332073c59701cd1186cbf805708c1141e28383d88d9368d4364933c92ab062c4ea46ed8be610041f086ed047a23b447f927492a717ac566494f837e06f4bc5955f044522be298835c911708ac3fb4425880217e421240e791421ef444597470c42187c073938a856f22bc15b8ad48aeb1d2c95a85f50a5615d2495d35103326414408c29f1021249e26684c906c9248e28b980e8717072c1c5491f984a2e944098b5491fb5c4427d8709350522f62fd9002907f568457841cb839622f45f042b7907e0ada474c5f9117b17ec5e448af907e2aec2fd85f5158521ee1fc8b94907f17e42fd8c28848b53e453741cb8bf217dc5ea40c5848a072c062483987c22c82099c53d04a204ca0fcc69f0de207e204fc47329fe4f6427d86c700f6027a41bc3e72a6120ce2048af2904f6bbc53e48258e1253fcb6e84732bca14f451748178bf2201e40392689027063439f831d07c21dec02088ed0d7a6772406c40915d9201e450890535511fde52684e08fcb1bf4d3947e395f261445b547dd85225654394c72912111f5e2938ab48ad715ac55f8ae28f9f14c42c543a582922db2188c27106220e920f3c35b03cd00060008b448567000415947c780022aca3c5c001124d1dde000899e871f00041c7476f8002266239dc00112f11cde00089228e6b000445e472f80025aea16dc00105b50bce00082f28dbb000453b40ff800203fa36ac00112bd154600085508da700048c145d980021762365c001255d1b0e00097f489970004265469d800235ba347c00119f519f60008cf8884300042104679800225c2329c0011385194600087d68c9f0004666464d80026c8a322c001313518ae0009a308bfb0004a6345ad80024d7a2c4c00130e1161e00092dc8b07000481541a1800206822aac0012d091526000993289ef00042aa44e18002545226cc0012fdd025e0008096899f0004b2044b780025f121a9c00106a5126e00092d4892f0004bed44938002162223ec0012d0d11e600092ec88bf0004ac443f780025af21f8c0012c8d0e9e00095ec813f000404f43a1800223f2088c00102210e76000930286cb000436e435d80021cea0bcc6e33445034600085310eea5124d36817901a10cf62018b6e866f0a44a3f430f82aa295a17bc8ed24ca23d4461997b26c619f41fa8a7485cf69e45e442e58bfa144a15cc71f33fd00ae0158031096e287a15bcc3f0bee30ca15ac4b332550ac661a85f7188109ee3a0873d164909b63a0873d166509a62fc8ac484cb17e4172425997e62be4c2c8bec849b255478d4247a5721fa2103c2071d2207540e88e6a840f3b6488341fba97e2eca04dc78d013507a6d389a8683cb09ccb9c41dd896656d2011c3370fb25dc400b802308bd075e00087e28237101c5b640c5848a046c0f480c51f19072e0eb81e8838b0bdc20c4181880e2b7a0bbcb5d15da20cc5d841758002161a0b5c5f5100d056e1f0883e82970a244d5413381621dba095c77304b1049ea6186828237072c0ee410f86426652085c5f12a8d041638587c682031c2c12640d984f60fda066c745067902b601d84e081571d0c69640898e122b82026c11b029501260b780aa808f11f493040118e8634aa005c03b040d001e1368b048003002c0038433008e1b0c03580710022000431b880d0022000402386370092002c028805300e219340d881a7141a497c2b18d5b19b633046468ca903b205dc19c83492872343a024c0110016000400680470c6e012449f40478022043c00540118016015c0298001000e133c00881b11b2235f4660887b1951004639a80070866156400586d30d861364d79805700a630e4173400b80021b54008800b01f602240c2849b010e02b4023827f0255) (ReplayFast.packedGroup 6 0x764ba3472d8ac624fc06dc05700a623ea060c051016201b402996ad131902c639680db01822764d2089e113d21d1c05840c181b6030218bc73f0e8226bc02e895a81b71cb448b806d00d6207c10180db0042007c02880530162183c0d1894281b76784207893900d601bc207831700da2504101805500a2014c77091a501b6245a412c3eb1235207e30480b08e5b1cb406080b10f3a1cb4036806b040601440298951122d200e298993c8e5b02c4401872c832b06544d796a312b5200e3d689d913c21d1e2f38601137e2b14c5689a68e5b02c430489e884eb06b413a43898712108237cd46b0efd1b5e3a88d368c5714e43b98a6e8aff06fcd0681c289f343540ea81d11cc901a638495ad26c209f40349a1102f624cc27c8cdd1292277227cc4f90dae18aa034d5ad093e4d8413e870932ca15fc0438755001a01a407e8cdd01ee5fe4b1c82cc8aff15fca20406980d213ea0a9d5ad26c209f44d581531d4220922f2d3a7133116e6c8695288ae7241c5ee4515aa1e2fb205fc4a9017d0cae195835c87fb1bdc14d8364871b02f450a422980520cac40c822883d3014402b80b1362a2dca0acc47329d102fe37b8364809b1bdc1b2829f103d00ae4a08b8a803b00743e08941009a2fe402681e9003a1f0437c841907ea6ddc4ab87730dfa12cc940928311d6149459589ff17de6bc43a587f91201007602681e90ee618545fc8b2b13c200749418555022a27fc57d8957178a0ff437f85f10e8e149c015860f0a2900ae4ab9b770f5e10643a58d6b29690076941804d03d22fe40159b770dfa18543d7801d1a3e12cc05f8bb516560c743b989ff34f6240c47f88a524f6689418281590a664ebcc0084eb09d2570c0c58957143227ec47c8e2328fe2bec20b835d051a0e3417e4159a4422f12015c615003a347c259804d03d22fe45da8b2b063a27843b68773120e183c3868bc5100600244ff85270b2e16e401585e50a82272c0ac88111a5e2fbc21a872d245215cc80645b9809a241c5e2861517f22cac00e880313fe165c004860f1a3e0664ae18957143204f42f882070b720d6cc8581de900712ccc27401da506013400e89070c1e2f1430a8bf9017e27fc40185f112ad200e004924513fd1456c5e95210a2a596cc5f870d025611423b7c70535e1007602695210c2a007405f8bf88e6f58ec1ae401d809a6ddc4ab8357096618543b987af2416106414c85490dbe2fe430a87af36ee255c1ab85f32416007420b84190d1623acb29982b17dd07a65c9804d809a0f840f48b9088b31164236835b0f2d07a60f49b75184e1dcc39b8ce3317a54844839a3b092a1c3429f8541102224f239bc04d07c207a4dba86e30c1e1c344838b85297e23d4479886f114a21fc39b87c10a12267c3b787b705d627fca458b8c8edf2e3c3df868b2e2a236a39bc1e912826dd20f4c04d07c21d040f48ce3250662b44ff87c119ee2e420f4c04d07c22e4402683e10e8207a43e08cf728ee27fc47687b724ca2e3c4ab85f3274107a6259804d07c24aa49e38957170a07a44ff46f98df22ff44ab83570ee612cc30092a9315a4a0c38888eb178a2ed44ff8a810e6e2fba37cc04d12ae2e4cdbb831d15f66534941818b13fe1d2c2fd86f88e6f10d42fd91fe8ba310643b984ad0dee1dbccd4404d8ba22cac5328b17009a691c594800f16421cdc94198ad163e33dc3e04737801e2c8425985d1163a2cac67194bf11da499458b8b2b009a691c594800f1642255c6819a871afe2c7c9e387c08ba32ca458b8b2b009a691c37e800f16421dcc4ad853336164a0468185e70f821ebc3ca89050f7a045467185090c3e48542ca841709361d8208ac4b336161dccc5e952112561cda026c04d001e2c844ad860f18d9044e2f89294809b2ca40078b210ee62cac14d804d163e14e4306950119c6044c532947711ea22e4259870d0f6e34bc5938b252ece4a22089c00f120e2c82026c29b009a1f04594800f16422cac48386e30ee6299458e883511e621fc259870d0d360d9469786f72ecd01360078b210f5666ca007cb1712ae06342e58b2b022617443e08545001e17b43558b1f165a14c43b898070c2269b4457838f08fa612402697eb2abe41b482a81151e051c663d792588ba32cac08987c1162e1744d2386ab12ad17465958a6502261f0459499ff11da4de458b85d119c655cc4ab45d182262cac53287c1165267fc4768771162e155456c8957087317b49374113962e2cacc56895719c606340899a951639044e59598ad19c6255c0078b1f0c0a10e42fc81128873129458b818d0b961744a9a908d1b36568c5928b2d0de21c342fe400f962e14ac00787c112ae6714089c9411659003e58b8b2b001e2c94a8788ed26f25d1c0c68956801f2cac2e589f1115617a42b18545162e112c671811312ea188c2cd859d001e1aac38c8b2c82271424594400f963a17a429585cb0caa112c67187e10dd64c9c44f811301be21bc401986527be2154054800f0871112e05e844a93e34d4c3dd87e12a1e1de605e877892eb68cc30f8b1b115602f43dd948d2a1e2c743bccb250897112c50a471996521c644a087c08e3312ec2e58771163e0f7c2f4850928e22b3c38c873d03da029c3868b2501fe06fa38ccce332be1bac437932711ea69aa288c529094a535225ec4bd0a21113e8788ecb039a))) (q (ReplayFast.packedGroup 6 0x179ca0b8b548ca72cd432a8b4f0a22194c5aa49cf966a2cf45a38655169e10d425285971682273c30b94990d1656b45a9868d16a9273e32a8b47167a165c5a089cf35562cd2478c537066a0d72329cb470a122cd21f5c3eb311d12f625486528903120425e47a98552066c1ec43018bd617e454b415f8ee218441c79806823f047c3d48b9302be2e2c1808b8702be23c430699d517221c3c3b889ff120e2e124ffc7b7171e49fc28486eb0a8a52fc47a819910de22944cf87bf06c61a2c46d83bb0c565fac33848f19722142453f8b890bda548c5c2805d162e00fc47a861110de642cd3698652abe10ccbd243bb8a72679c00f430182be2e2c5c8850907762e14a5f859711ee1ef4180861e87772e4453f890700ba2e2458b874134a1057e3d5811f8e1e1e8447889412f76183c1dd811f152e29ec5418a851512520c3a9876b0a562274450897d11ee29c4a879a391519047ebdd8b870e1e1e843078b890e1e1e8430797bb1282179c3d188f10ee2057c5c88b8b159e07b408f49638b2e2e1208fc771023e0dc44c643bb8e1e1e8430797bb1282258c34589ff171e2e1c5c48b9107762e2a4ffc69f12c7258c3ae4371899e69fa180c5f114fd071e0c581ed038e0c040e48ec52a7613ac1b849fdafa254ec504855a92c700245c845bb8b7601aa1c7c531071e69b2125c24b12c5252651d894893f70ee417049f78bce24cc55b409d813a5fc24f8c7ad07e127ae3888d0693d30a6cc7d49e18e1253224ecc74328f2152a4e9cd1f0c35271e37286e1175d26fe2948bc6936f044426781b8935f06fc0e0817d2d5926aebbb888e934f10046bf42e985d20b224ccc1950e5d0b8617094071541252e127841884630ea4118894a9317044409e49758d161182179c0f105e50af615e950e92b7063418e83e12e425bf2395d9c50e561004aa8412d853204b2278c4f10219054e23986050d86054c2c846c38c0a01a6239806882f705ec36149498e0a6ada49fc44300650efe19083be927b01c422f415b8522056a195c1113315007e00f832a8453007c114404d803e013208ac01f0229055600f8154821b007c086447b803e11ea495c01f1255204600f88108fef007c3fb488b803e222a431c01f10c5001600f80049273007c5ad4929803e2c0a3e3c01f0f8d247600f8a869237007c5204819803e2062263c01f098d232600f88c884bb007c12e44c1803e130248bc01f319504be00f812e8fb7007c3ed4243803e090a030c01f00c11b2e00f86ca91f3007c750468f803e1a3a471c01f1a4d053e00f814e80f3007c03c4077803e01da1acc01f06b1230600f92fa9133007c641464f803e193a278c01f09e121a600f8cc290ab007c65d481f803e32e2401c01f19491eb600f8c988e8f007c737472d803e323a379c01f191518c600f8c768a43007c2904163803e058a0d0c01f034104b600f812c8c5f007c4604629803e31b21a3c01f068d15c600f8c608257007c095456d803e311a168c01f05a1137e00f8c3c8877007c60943f3803e2ac21b2c01f13d50d2e00f8a60862f007c52f4275803e296a111c01f2725083e00f8a5883d3007c52a4195803e29320a0c01f148d037600f8a3c81b7007c51a40b1803e238a043c01f145d01c600f8a2a80df007c514406d803e285a019c01f006501ae00f808680af390406e8ee080ab520c284889880a7007c9b095ad08e60bd412887550b1614f46d840518dfa10ea012c6e1353500862f5834b0c3d007e058805100a60094038801f136e008402a86311286245a02ac051016201c40108ee1003e1854012805700a6164431b9091221e3c0481840218c6a18bc4d5401f81b60154012806d0042007c035813d032a01c4058863b0ae1007e037801f00aa27844d799bf137d036e03880b10c5e18a406d406f80e20094ca6405580aa01c400f806f077227844ec86e30dfa0c5c02e8c2703d226dc2d7880280df050403885bd00aa009400f80b10a0a01b403789e1131627644db86e30dfa01743a594a724e20cb41fa83b726721d8cb6c890283d31d2cb7685fb122d015603885bd0f5a01520cac3f30379030694f878e80e3547c058801f004a1e343d7891700da014402996ad128501ae74a981a804b245c06080b100da01acc1f80c10bce007c3c680b10a0a015c028805303d2067c2eb8951082e0fd420c925d041e271c4e987010e92198c48287bd0c3e1654012993d136d00962ca801f033e262c01280710b2e26bc0ca88e729ca09d44f0420f80a2014c0608223016107a6060806d00d601bc038820f03d202c40288053044718bc4c641e980de01ac029806d00a201c41118775003e1e3405884e909be26341b288690de61eba060c05100a6245c02c8917003e02c4036806b00ae00940298071034a6d9410185910c76030492c85f9143a145c954844d3386280a060c05700a617ec816923d0ada494200fc9e90e8e03043d5806d00d6015c010801f00a2014c0f487970f3a068c101872c8e8f1d1c03580b100e2148c3c2c70d0b591d1e3d580c1818225044f4472d8176245a2b8ce950f09015602b805500de01c43c294730d8259fc3ae45118dd21442060c9e92f76030451080db0012292a060d7bb0ae2030448e45718162015c028872d0f2e014c8188057247e15c4282856d0c3e22ac9a980db093201447708a371252) (q (ReplayFast.packedGroup 6 0x14042ac450b82fe648a276cba90bf617d455244cd891616a2187cbf117c22f1ca0e8bb6804f009c016830e897b0f3cb8a86a500c112269d288492b0d121e22b86d688c74acc476937903e50a9e4a688ff24f60a9c450872a88c3165c3a585eb254a15d444386b5346d11662958d54889312b448d85c329210dfe44f88a326561f72171ca9516c605245e441d986420a443818241274621141bf88c503b20b8a055c7730155027637b809c88531db452243bb8ee60eea211c45924fd08a6018822887a702f446442b1810a0ac21d1c78d05c1025e2c48096809b1cc4026434d806227820a5c07d02950d2639886d284970a6c125427d8eea23c213cc0692db9095ead6936104fa11cc034859107221c2428182f504ae4f6403d97aa81eb03d413c431f873a0e8a179d0cb1f460dd485642e58b82170c03542d7833600ca023d203241a40047ac91fd0a8e011a15cc2d710950ac622498110ce109be214868684371cc42c64219893e3cb2104cff70ce23efc80f902f1fae0b1c38a8b4b069206c477b40f18ee213b407892d1099a0bca0c8d46d156d063e316925e82e7127428c806a82db0184c374125979617ec5f5412380ba2e9a071c33106b90336c32932528cd032647a890305722332055c5392dbe05d42c740a78dde12f201dc5b50c7d004601d8011021a2e52020d5d130a2062c1ef8040811f16d40d4863e807700ec550408db15a2faa01dd51f07722f1c01d86e1165a204c5fe403b98a61b9c48f4011978e023c16d951f176e14a4064868b04121954008832d294e062c0cd98f1007611846278c52802302ac1048529176e1d1421a80c9011e029c2a7812310a6547c37484a500221a2c323876b0b962fdc066812517021c24ad6831b0d0630d422b96e7156a1d4c459886b113a2144ac095cd31e20ac42118219011a696a066c08f176e08242948745086a0324053854b0b2a153c1f4868b0caa1d8cc299b87069211548f040ab8a522edc1048745086a032404780a70a9e547c37486470ed61a3405580cd01c622e4ac0833f18a627b44799aea81c71d1432a864711ea21441e9831b170102ae07180c8814f0fa414e951f086a1ba425285290d161d14323876b110221f443f88b910de51949bc88f32b02573436098f1042e029c0c582c7294e49c4b3d8319065a20a498786850156038e346875116fd02aea5f8c50811f00445ca403b886a1d1432a889f113a228445c887f11ee56042a7834907a5004606482090e8a004432b80ab11da00eca8f969b182100ee05588ed10fa21ac06480110cb6082410d865700760c743a28655094a0b945e385292b9a266c0b6854b097e038c1a4848b024a1f0c9ef97810152023cc4c4125aa3e298a055cbc7041203240088bb7094a4de432d82190cae00ec18e87450caa191c3b5852924d263c4414818f0322547c055856f0ad2192c288854b110221fc43788f32b9a0b94071978114c665d2055d51f041203240088bb726f263c40c8818f063a1d14323876b0a5220a4252865b0432195c01d8655015614442a58489110221fc43788f32b9a0b94071978114c61f4c42787b30c9619dc23140ab8412032400886570cb62edc9bc92692a3e66942528655015612fc43788f505ca2ff2055c0c90916082418e83b90e8a02ac092816d02e622144169b77069902ae30b85ab327e2232008cbb704de004435e86b104120c743a28bc70c8e1dac29484350156263cac08993351a20a44ec88bb0ad221c444184bf02da038c4d58ae8802326fc104831d0e8a191c3b5826f002220a2137c209116609bcac08bc685cb0f841e9426f84de547c608426f87c21e02008cbb726f20324323876b094a1ba44658bc7086a02acac08993351a669400888bb091615a443884bf01c61c4c17240c981922eda0c9c5f735ad03260c982090e8a191c3b584a5178e14a46808435132e26049e180c90f62038c45988bb0a12121c9bc888331e2266c0b6808d024609bc28585f70ace15a43e68829063a0c7cd2d8a4f14c620944ce450b8412064c5e38529132e1ec43a284a50192038c2848487278622cc9bc98f11176220c0b6808d0b565cfc447426f886a1b84d4e9781019a1f4c2b48890843b181436196dc83ab075475e4193978e2edc29482090e8a191c3b584a5132e26049e187b1019222cc45d84870c2e4de444198f1133605b40468123043a224c3ff85ab0bee15a4dac8192843b038c43285128413195459a8b3d094a2d3c10489972786032407188b311764de444198f1133605b4046887337121faa104cb350ca6202c30a8b3d0a5219545a786e9086a1294323876b0412220444f899b0a9605b4c78848b10e61fac3f7880f112e142c25f886d10ba560413785ab0aca082c10e450b967a2cd43298209113e63c4440899b0caa2d3c0b688730fd621943f384350a52152c245861512d625b428587c30d2e144a285cb350a162d52104cb3d0dd210d425288b910de560425f95cd04de038c2448875011e58bc1044875967a10d4374886f2b9a129425f80e30c2a19545a7896b12da243c289887710ea4f7c0b6887d26f25e04c66416d8a5210d44cd816d0a95202e3748b3d086a12944b5896d24d22604a0e9a8d113e2274137848b10de21fc25f95cd1336038c0b687c3101608244878b548413082410e4653967a2cd45a38653139e) (ReplayFast.packedGroup 6 0x2a7c3d789570dc647dc49d95012d2a06a40d7801b364a13ac02b41e9954229fc17b8a950ca229f4d7788ff0f766a5c0f442f795422a5c18080c903d364b454f40c98dfa29fc39f86e3019269d4a7593b5114a0fd41d1874914fa055454d414180ea2a440a081e9336e2a5454f9a9711e61cfc53f876d0a5212a43868611300e0fd412b8a9b05ee29cc19c9aa114f90ce602683f685ef29fc3b683392bba3384c858a7c83d32a4403a8aff02835b9454b8a93153e1cfcd4b88f310fe1a6c21984a911ee1ef437b80bd317a135454a85050bd24a5203ac075023b250455040759522627c54f873f0ece047454a852935c22a4c03a85170c0a55ac54d86490e922a74cff885f11e60fd446f8319007605040f481a907b901d654f873f35c22a4c2948a7f0f1a2a7c39f956b153619243a48a9d0dc667fc42f8a5300ea29cc53e85b505ed047608e860106ea272208ec82115262a441ea842b0bce0472215ca9d0dfa2a7c371873f0e965bb41ef84df0ae200721eac8210c02260c28b9979317e5c4cd66988709b6069cbc580eb0c7e036c1c2c10135050dd6410860102390c3e479890129dd047625987730dde5bfca8093951306145c26b98bf012a0474223847910066114150978a85f72a8454f8a9d124269e217cce250e2a3882178c417273e1062161d4f72f7608820f5c6f703d50916122845484471ce41c242198d821862104c40917f505b6b868b38820b0be4bc482fa82070a6416686c50d9d020679e8f3505b2393a003c29d05a20f6c03392b903620cd4196873931e603cca96937d010262c4378800703066e1c96197fb2e5604142c693810eba115431d87ab071651340818208820b61dc31c9b650b6a1e840828b49056d041631c92588207451c8f98f7f19be45d2003c08131621bc4c3b965105a259ec14e83db066a019c059803326fa547c196952d03621ce4c7980f30206319c2c693810ec65b14218855d020a1eac1c580072399041607982030f5e5c949bf834c82071e843b0875f264206142da821923a2001e1c59147211a3dfc082800681030a7416883db065a4ae4033830f02da040c16892b9053a0f6c196830f00ce59ec19a80b300661ce41118081030a58ec3b186690585088e14e82d107b60cb495c830f00ce1ce4079822304050b0e2588430844718e43b1854b0506088c25e410385a24ae414e83db065a0c3c03382c32cf60cd40598033020603cc3ba842b0daa0bc43cd898703fe18e44978762861f060c64442f180ce05b63b0816d0ebd0b460d380668207040c033416d85060b42082d02d22ea0dd48e64103834e57aa033d94f2db60a745a18067020a16f4ccb85b50206165403d951f02da18d43c4830f17522e9c5d599bf176905b60819258820b040ca8f807b0e31040e163951f00f6019c40a880102061ebc55b887b020a06fc2bf819b11150416db297ff09fd040e2da838a80cf2054400810300ce04140b6895d09fd05b614e96db058e019cbee83db020a06940818b43102a20040b685010ac105b603387752db60b1cbee8105053a0f6c081863d06ba1d5c5838061033e0b6c5a182f1094210b42348542820b0a74b6d82c700ce5f741ed83d5020601ec75f84930c7e69b4263406782060414033863f02da062c03d951f033e1ebc31f9b2717d62f9c5f48a9704ca2f5a082c2c72e1a542c082416d858e59ec95c810596720a0c3b1406780ce4ae40d2953080cf5b6c163829d16862004082849d08a60fd4081807b042e547c396816d00ce1a2c3b140678a26019cd22878917e217e45ec449da6261d8c141854b0a32069418b416d97fa2fe45ef8bc5176a205c54f4105820a040c31e410580f6547c3d78760820701eca8f8105020605b43b2863b0f5d05b614e8b43020603ec583818300d6146c50c4103820a1d8c03d829d2a3e5b6c1638b072fba0f541ed8ebf02da1ebc08183b111f1040e08182c68927251c0e1416d8c822bac263410580f60a745a1881510025b6c1638283093a1aa40b681052d1e11cc2634105858e0a0c14e8b4302da19043ab81052a6204dc47c41058eea5b6c1638283093a0a743548b4300f605b4320854b0e720f543ab880126262ce444a84e7020a106c1cb84932fa2070a2a5c2830eea138439b416d893a0a0c0b6451189da15f4602409fa95e0d6c03f87ec80f720043d0807b102a0a745a187ab013e0b1cc36807b02072c1c1a481c2802b040c00a434986c2531204fc95d0a9501ee40087a10f560a7416396db102a2d0c3d3851107b64dfc2a796db1002547c14e8b43058e085c9bf986d2d661e9c3d088150a220f6c3d5807b0d0a1d5414188590eea0d7434483490d16144c0cf805906b6027c30d806717962f5c2fb8788849b3c6c77c8e4503a2093203dc801053a0b1cb6d881516861e9c28883db00f608ac3ba84cf09c24dfc0cd8033085a140c1ad9a8880f720043d087ab053a0b1cb6d881516861e9c28883db26fe01ec2a7d7010a97286427f45198eaa21642b0407b90021e843d5829d058e5b6c40a8b4330da1e9c28883db26fe01ec3aa87d52e4a6d0ca0585188a272a64d228a9e80f71e843d5829d07b64dfcc3687750386557c28999230cfa01ec68f8519a95e186c02c8a968a270d742a987628a231ce41e88335064e58ec040851136d606fa288c7a1037e070431c863b027a))))) (q (q (q (ReplayFast.packedGroup 6 0x10e64678b6a886b149c3a1842888575124d8f828914450cc61d08331065e1302213c7730ca22734b4f43ff831a17b421c88ed33fe1c8439195910b9d0fae3d683a087bb17b42f98be0824b04942f885f317a90f5634693c3116200921e6d283170d0f1e3088bc886471dac191401180222fc21ded90123710eaeb298bda872f252c1cb43a5880206341e3437583260d5694d9af086a31c3cabb8018805f00bc09a8450867f01bc40f8139026a00cc03784430ab25c2c2dd433d8f562eda147c77d0efe1c8439186b1051e0f12128c25100dd0ce68d5879d234d047e08f8ae686470c841fc852b2556064c29586ba86131bfc18442fb80ba2c82175c3ed046263e417542f7a5062e22175c6f7017a14844f48916834328b4a7a80bd09b612bc25581a081c3157c17580e10e2a46cc0e78fea85d73f340e7917c80cf5e2cc3e8066859b557ca9b89fc847f1254b3897e084732b1c5b542358da21b0460082cc843f0d441ae41cd843e408435381cd18323b4a105c6a1010601fc38594e11252119c128803283d3102419e418183022bf20ebc6cd340d057e25c8032812f1c4404b4151a9ea02f44ac41378c0a054c9b084730d86671c27d85912d0618fa08ec08500fa347403588c10799045e1d28bd2820f1f6404e40cb876a04dca9840c987520eac035409d953a547c04e8141152a015c06488ed24ca12642d88aa133e22a4a04ec057013a23b4a8f80cb153d0276932809d02822a540838a9333e20472083c0570a62229c932809d2a3e2a7c3718141152a1dac4a0860534266b3c55093831536115c234936333ca23941fa82390d16284cda29487151e156c0a384a52abe0b84c2d80dd0e220a340678302813b547c0a08a9500ae2a5c06488ed24ca027455086fd256a25341808a9326e24e8453e8a9b0c9a4ddc17040c9820e2a7a04ec70d2a3e2a5c54f86e300ae229c04e87a707ea045c54981e90191045e3b880570a6222bc0af9a6d0f9e054408b8a7d03ae115c54d868b0df665a20f4c74126f2050454a876b0a56236435e86b913ae5b9c53f96fb14f902769bc870d0ee20504a8f8a9700ae2a7c54a876b0c222a4c295948311b25d1c54784a30d72062c02e8a730e825b9c53e8a5d07fa027405e8a15127206863d684f6828f14c4a9b83a72abd0506094890700ad04a6a8f928315262a7402b92a9152e2a8454f9a7b11fe1eec083c057019700fc064c05d14e501d63a4865e80af0324a8f8a9f00ae2a3c54880750b2e2a4c0658107153227d43db8a94820f032c54880c900ea165c549869f2b59032e54880c900ea165c54985952a3e2a7c54e9a9711ea229430a8057151e2a6c3df868b0eba1ebc30880ca80eb2a44a8f8a9f01922a74d4b88f70f7a23b49328057151e14240838aa134f608fc03a41079522547c54f80c9153a6a5c47b87bd00ae185454785090c3e179c065870711ea21bc375899f05d62a644fa9519152a1edc54940cb9522547c54f80c9153a6a5c47a88a510de185402b8a8f0a121bac54d87bf0d16284c386899f2e2903260658a69153a1bfc02b8a8f1522032454c8435152e547c54f873f122a24444a08aa1297e051cd61933711ea23cc476868b0d2a1a5c509886f114a21fc93295ad06aa2a4c293874b2a326e2c4a293390b32082c083833f07fe0c8a065c057151e2a440648a99152e547c54f8767025229cc54e8941019652fcd618a7f11e61a2c509840b2b5a29f43eb8a928253032454c8a971522547c54f873f00ae2a3c4a08aa102520c9c1518a9d35864cdc3458a13042e102cad6991314fa2a4ccfc99bf07ea068454a4129952e25040648a7f01972a8454c951f153e015c5478a91153a52fcd6188ed0d16284c9329653104d032654b80c9152a1dcc06584b311d5032e54b80cb028229fc53480c9152a1dcc548951f153e1cfc3b38057046a54a4aae85b91536603c345872f084e29f454983210a4e04a20a0c0cb152e0324cad8a9481972a5c0a08057151e547c54f8a9101922a5400e878311da49945398a7f03d2032c55087730dd60bdc1fd8a7d30b22a6c32487492742294c2f38525136618a217bc31d00ae2a44a8f8a9f151e219c956818b24d62a4a0f4c0cb14e6015c547951f153e1bac534814114fe0b84c5441418192695454a40cb8f56032454a86032765032602b8a8f2a3e2a7c54894bf01921c340648057151e2a44476937924d2179c3d587a08193015c548951f153e032c53f80c914d22a3c37582e1315229cc550870515162a4c39f85b9153a217c10e8a9a8197032454885292a3e2a7c39f8057151e27044bc40c995422a44a8f8a9f0e7e032c0a080c912ae67dcaae8a9d060a1a2cc4e41418196015c54784a515220504c66818b2cf61c44378868e82832a4402b8a8f2a3e6a4c54f40cb87be0fa4064ca912a3e2a7c5508057151e1bac3c188f311ea1cfc62c8a9301961294294876714fe032454d847326ee53a2064c6490e021d241de86be80eb2a549418a9280af015c03a86c900ea015ccde80c9153e2a4439f80750bce182c17d8a9281931e1402b407580ae01d45488785152a2a8454b83eb153e53ac3a48a9b0e1216b202bca9d00ea2a5c54881411542015c549897703d1015e0a08aa100ea2a5c5488057152a0c0406481e9aa3e2a7a02bca9100ea05040f48aa114fe2a5c25d85392a3e) (ReplayFast.packedGroup 6 0x2b2055c4fb310e083cd4140a58ec2218c3ae401f845e090a00ac01501ea029400f87590c1e0fb4b5184c7022219140e181bd065202e421d80ab103103d600f801501ea0882150c4f9089d03d61d983b532b60fb4314820d2cfa0a6c11598b706d60a840df80f5277d0a860d592e700321e9a110c0a5003e00543ac83ed317e0eec26341118ee60d7c08884970a72131a106c6292cfa08acb28836b12621782052c01507660ed447c8759003e180431f4091938e1c6a00fc4b30ee600541da83ad07661d643ab80a5006200a4b3e801f07420244106822132b61252110c031076a080c03f8029005a59ac80282a1089a4ec4115822103660b1a110c22100e62e9a150c4db0c622e6a106c015014a0ed41d9967d0c66178411592c88123029400a83b5076659f41d6995b082e104c3d5879d05424ec44ae85e1012208349644495a78250321b0c4132781029600a83b5014a18cc31440a58ee659ac9d883ed058e0d840528352822f547c08b448daa3e6d1223dd51f36ed0076a8f801c801f547c0074477aa3e14ea08dd51f02350d5ea8f8356880b547c2024465aa3e255a229d51f0f8110f6a8f893687d7547c45b43cbaa3e312a1cdd51f17dd0cbea8f8bb48583547c4ef42bfaa3e2df215ad51f16d90acea8f8afa855b547c5ce424faa3e2fd20eed51f185d076ea8f8b92838b547c5fe41bbaa3e2fe20dbd51f16ad06bea8f8b508307547c5954175aa3e2dd20b3d51f16990466a8f8b78818b547c61040bbaa3e2f1204fd51f1675011e5c3896317150056a8f80150c02183c3d74015808e005404f83cb32f1027e9c38047aa3e027400a87730eb2011c1d883af018a02ec31498bf2cfa0d74322873b0232094c12799790352176c4a8809f06b618fc3d740bb8ee605d40628759002a06dc195809d02ce06d40d780ba82cf1dcc0ba80c5008e1d6400a81b7065602740b3838306ba175c0dd863312ba076a0b3c047018a1dcc0ba839b0e72059a062c0470ee61d6400a81b706560e1c06281830f3a27ac20c4183808e0e1c1d7801511ae0e043b9849b0a7e02742a0881132f210ec0d485db042a15443cd81c500b103163b9849b07020e1c1d880c50352653410140c58a7e15044088773014a085416082bf0376176c2a8879b0a921062023c7730eb200540db832b03ba0ab439c85411022011c0af80a4808f547c0ee8015055a150440887730a721cec39c9b8715ba1d640db832b013a060c062843b0bb6175c1598951295e5efc2aa87af281a53e431f84e7008d0ace20b879b0826154410a82f500b103160c18773055a14e439d81dd002a6e1c3ac81b7065602743ab80bb082e104c3d5879d0b06077c3ec82f530720ad205dc7730176031427981bb2f120aca156c4b302ce17720dbc53311ce06b40db817f0976178c19894a312b109de1978628844348348fe85471eb1084630a85230c35057e64497fb0429029629f8541102210ec0af8629006602cc0dd80a50c6625720b0c3a104fa0ccc23d40f7866a00ca00ac161002a1eac07b8183276259ac16340f7aa3e0844c5f877301ee0cac00a87ab02c2137c00e87590eae20245de99350b4e1234ba787590e7615ac5e542118c1e00520eec7730a7e09da07bc907002b547c00a92a90f5d0056a8f87af329a547c3d7816109be00743ac8015370e03dc3009af681ef18cc31498c508320b848ec401582c200540d380b1058d005628581c32a3e1ebc0b084df003a1dcc3ac8757035607741ae86450a7e175c39d85a70c7e64d407b80dd281a105c8eb91dd1e9a476c7f7848b00290776a8f87af0e724a020b0d51f09be1dcc3ab828108ca133c11087af033a058410897dd161a5fac3d686290de20ec4221843d0c66270ccc7806a82c3547c23282210f5e18543b984cf0502137c00e87590eae0d741d086450bb6175cb2a873b15ca05841f583b126221064b2985ff097a11dc229848f2faa18fcc9a81dd034e3064c888ba7055a3fdc3c48a1104e6012c8f793cd002a3e3a229d51f0eb20a0411087af08ca1dcc1ae85d7099e0e84b2a84df003a0fac1d884bd00fe176c229863b1341114ea8f8759050208843d784650ee60d742eb84cf074259543ab84df003a191457283eb076212f498884192ca618fc29084952e2a114a25ec06b00c2619c31f43eba81a105c8ec42218ee611942678759033a08843fd965529ca0e841f584432fb9088630784650f561dcc3ab862915ca0844c92835d0c8a176c11081c30e1a1b52110d0052586257403f822088cb65e425d84650c0606f40c1895489771dcc3fd811106625952232d51f0f5e18cc0de4453aa3e0a0426f801d0ee61d64229993508ca1ceca8f856b07362f5460d8b37172e36245bb4465aa3e0fd446b856b17aa306c60a9365182d059ea8f860f25021eba0b0c1671fea05847a7416782ce2b5a055c465015512e6be885b110c110be192959b2fa264bc983415f885e15040af44b1aa3e2fa2257d51f17bd092e197995681af0cbc12540a98f565eea045c08b01ae1f44054421db52e52e40854133843a4d842398605026512862fe87d8893b547c5e944938336529a1c8c39102ad01562cb85e900a911b6345871c809f013c025857888cf09fcb1d44558e1a02fa228c46d1021111e4818905114a1ef4d11861f0d1666020f4d2490f3a481a0c0c1e90301)) (q (ReplayFast.packedGroup 6 0x1c141de420183ae2fec0fa81b517ce06ec9418bdd16b217e41ef85b52b1e65c410b868b33765234d22874911fe568412c41f583ae06d40dd8b6b25062f74d4c8bfa83d725045f341d781522f9a0dac54500ad063e1f69521017a26ba0c2c69f0cde637c3608682829f0e3c209411d8c22095a081c4e10de61494d5140fb87d20eca079cb6713f22daa06cc1f112c90326a009745175102ae1a6854309c1022e60c84eb07c50216176978a810326244de818d013901ce9b98a090bbd010e0088be080730fa40dc40358a521d2c2cb89528037462404083431d6a456416c9180801b0034100801b0116003431c807323ee00d4021862d0c6e0614042875b0192119400e847b05c2486401c85f9095e20e45cf408581160034100803500e6010c31686390c6e061406c82e1243202140308a1b051262dc01c80ab0c520ada042d219010a16cc24f820d00720ada06cc00d030a022c03980c98b8a0a6410080611436041458340ab8b6a0032045c0ab0eb6022a055c073001a00d4021863923ee18b423d801d08ca16d44749258811701cc00680350086022c31c8637082e080431681850752032410685b316920adc92c408b801a080431682852ee221a201ac073001a18b401a800680e70fa400686390c6e171405885bd0b6a010c316820100c206d40d480dd281a105c14083cf12b207ac2f0928d262a144490c40439282003201ac0f900370a1406d400dad5e006c00680730eb206149d8804336d65ffc53c8035076e017404582c515f1022e1db96b304260fb49654035801a1d64bff811d030a29e401a875b2762010c04587090d0a0e0c06c8253074214dc29a8613102202aa045d7ff030a29e49d8808b00e625a2045c08b09f613f42598924811713ec492820f066100d63ac804333c1006e3ac804303ea00343ac81852762010c00d97ff0352075c0bd87c50139006e3ac82d3030a4ec48d2800d0eb6010c00d9309075a59acbff8a79281a389c762805d061a486a00dc1852762010cb358102801b06149d880432cd65ffc00d971b001a563200dc18527621d64079966b0eb6010c00d814f001a06149d897ff2cd6022c01a80fb03020272045d1a52436389c76282730115053e11a87a28037006c01c83ad06ca053ca0640f3affe0614101966b0eb24ec40218add001a03ec079814f90021e8a07dc7472da103ce8fb847b08a611940818801102a17cc12492190b0213f2076cbb3065e25dc5db407f817612748d684b0808701fc079895d030a1d643ad846b2fa647dcad680b10b920e1c50d81b515ba22d407d80ed03520f9c08e87f300861e2c1bc825081db1c244ac84fe80ff03cc4ae875923ee00340da80ed029e01fc43480850db625a4b1c97f907e501fe03f80fb2fce13ec9a39460829f1d6407991f7001a03b426581b512ba061496181a92d5a29e408e87f32fce12641cf83f1262a169455440f38eb24b0c07980f901f601fc168895d075a1d6c17e814f031e2d240dd418f8f4a1dc45a4809d0bce0f7c2ca8b6b172255741638bed06a6191c39e85250af653445e8414f8586138426c814f031d0bf607c83df12ba105c20d877509c2544c19382a3034a133c0cd92c90e220bf46a4842d27590b463ac82d1333e03e48d242d1860a1d6c1ef895d333e01fc07d80f315ba0e041c383710eea0e9c18f95b314f20e8418b861305a10dc61ef8801102a683c34284190ee21e841ce8eee869300541b8433f85020d22119c233016702e4059833e859b1da43a594b334f5095e30a827908e64d8403482570a7a16441c884a92a5a274a01dc6050b5e69b42989acf08d20f6401d82cd075e01821ecc51d01ba0b321ebc40b16d50ef63ca9a7326762e9a052c63b01490ed63049afc85631bc41f282db0cda116c158844300c200cc0cd991c85d31bc414e83332e1a08b466982e934a5092e21580c28197032c3ba83ad2b7a563cac98d57349e12e424f824b0b921bcc0cd87f681eb0c9ca8580f534a5019e9bf805900ce0db21d9daa5000d07a60f4924c86e7051cd36436bb57610cc4bd40718a7a01c402641e1801e2c8204cc0591d7e02648228e9303c2442a04cc09908b90d7e323843486a347dc7f7879d1ff10ca62b181491ac50c4662a947685df08f447f83e12c024eac93a4243853a1bc41e79331316108be4b7928a84431294d8e41d5a3e64374bc581d4841f069c0d4880083cf0d4440041b387d2542c583816c83630cb420695ba8027079c009417d8be25be20b2c77b28621d0458c41378d1a1efc9a28c68826704cc09b41118ec600543ae401f8276007a07ac5ad05de4df203bdae931ea0f641eb86d105520cd41968cae80e701dc0768639108e03cc07d80f500e61e24dab800917ce2f442f8809c80e75f4403b80f301da18e442380fb01ea03e450880d536ae1d641de80090f3a0444039816506e60c4207ac0ed0c72211c03b80f301f6136c0d89b5681db01dc07d80ed01ea16f40d280f30aae136c2a9807f262a05f43f981b180122eca0bec5df0586292208ed341268d044680f8a0f201d03d603b8201254d01de0d8999f01b617142de863902fa06cc03b87310e72262c40c811d0ebd01deccf81b30b7a171431c817d01ea1ccc03b8a07131503d6ccf86391b420d72056c4df0039012e90391fd2002463c8d89133242603a402581650e2a) (q (ReplayFast.packedGroup 6 0xfd49b981eb1646060c5858b21163e2c6cba3814906f669420f5c6ff03c207ac01f84b1022e0cbc25797471ce6331c372889f05aa24220f5c8f311da20c49bc929905c62d8c739831b05b24e6a0f0cbc9093a0324991803e839f6784206801f295e184456e81ce83b3678420687e9003e18440e7c0090ec101d60c6807481970f9c06540f581ea04320e3c40106e906ee2fb845882db542c0b641b588020a9a0b0c7ab17a9056e00e81e0828b1eac1da40a58c6e029209dc6e5061104a6264823e824f100c0ec411d80fa08a2076c7ab0389039e3b8845480ef1eac3034075a5660f0c35892b680af17a4073401f80ae2f0c0768b91023a04ec03b807503761dd419383e7349e695c8fb95bd0eb2085c5b584e1115e1d5c210827d0a6a0c5c1a5819b2afa00cc00f812702b6541462688f5086622e4672412787ea01dc8fb809d0252015c4a0879d024e17b42fb8c2c824f0d447a991f123f205240a284cc823b03b45c883e903762ca43a080ed17220474476937900ee47dc03a8bfb04fa06ec094894117ce02740d88b6b02c247cc3ce970d23b2100c57c98f5293e062c0cd87392e8e29440198bd136062eca08ec0770efa06ea076c0ed023a04a404e818d00ee01d40dd8bfb02c22ca4c8c80a90e820c741fa8bd129ae1abc4ad411d81da01dc03a8bfb0f560fb48fb40ed81da047459440ed80ee0274094831d024e1ac4357848901d9049e0dd8129013a01dcb4e88ed26f24a840f98be6823b047409d83ed2b790476094809d077201dc0dd8b6b08720c846508be680ef0274094805703760f7c03b83b9031a0f845e1800f02c2215409d8bed2a6a2ecc37b80bd13d2070c0f698ad17ce073c45586210c4616542829a09127101de0b081b51722015c5e1894103622f9c5b581c715f201dc0e788bf024e2f4408e861117e6121c4894127839e22fc443882f013a2dac57c8403025214ac3a98149132215e42ca8457024e2fcc11c93a332de0df2093cb6b0376015c5e183df0e0e53a4344812717da5acc4a29a5706362ca20e7c057178604a40dd87bb3626073a03bc09d03622dac57c840307be5c340f58bf300ee2f44aa79396838f06ec1ef8129335a103cc7a8b2903161d040868bb328ee4c8ca004077ae1a628c03b8471038d07ae04e8b6b080619d4120825f22c506d603a8bfa82c3027409485f70bda01d45fd8be701522f4203ac0571786027409485f9037606d4ad8807526761e4c392816080eb02740da812900ea226c5c84075813a06d4ad88075025217e42e581bb07be2e445d986ab05de2f9c0f080bd05d60c9409d9579038614dc006855a836b027409485f9037606d447f933b0f76073e5d9844b0a2906d603a809d025217e4ad093a103690586adc88a128c501d60b08074838f065c16b416196d6027409485f903760584463844b11fe1eec28a4161813a04a42fc81bb118e4cec5d9415b837650c4ae28057184a303c2258c4c825301d45ee8161025105060cf87f08253015c5e1857317ba04a40e78bd102820dbc20b815b05762f740e78149038e4dcc02b92a90c0222f461241c782b665345ee415b82820dbc15d8bdd039e015c20b9b570252056c6168bbd0292401c9b987f082b76d5c0e7814117a20dbc0a485f10652401c90c90e926e6071c83c414180ae05045ee8b6b1786056c306990b036218343b9814f829e5efa0adc09d0ca206ec3268b2917f62e4437692a917cd05065ee8bd100ea2dac0a0815a83c70cb4ceb415b82522fec2fd85330ee6056c19683a0836b2fcc2058af882b706ec5c895b105de1cbc59441418a6606ec1fb814116520e841968b9102b62ecc37599d9336a2be20adc1bb26a2112c0c58bed0dce056c0fd40ed83761b9c0f1844b188901d65e180578a8a015c0dd8075172206d40768bdd2a4606340fa81eb176503b6076928317a107ee2c18af8836b03b45e881b50bda073e9418bdc80eb073c57c80ed17a206d40dd873f2f7a2fecce58bdd0a5201d432f8bf30e9a0f5a0e7c1b5039e2f742f681bb291a23fcad08bfb2a461e145d941cfb60a03b607681b50b2e17c40dd8bfb039e2f74a91948d1766221c4c88b6b03622e440c681f503d7677c59486e70ae22fb20e7c0ed037606d45fd85f10e7e073c3be88f310fe222434d810b08662dac0d88b91317a06d42cb81bb0e7e1df447b87bd0c3e1414479888917661bac30784b32f7e6a24c8583f508ae2be4952872733e9073e0da80ed03762fec2cb873f039e2ecca3b951911e62fb443f88890d36042c2198b6b036254a400e41cf87be06ec0da873f09be00742b898bd06d62fb2076c1b50b2e17c429381bb0e7e1e344bf874b2dde53c4187929517ba22242828577039e55b4375952101d9075e20082ee836b07ac5fd81d70e9606d40fd81bb33762f720fdc72d172207ac5fd81d70e9606d42fd81fa84031dcc1f684270e5e08044d285d10b7107ee0fd8af9036a07ac5fd840117ce06ec1778793165223fc3dd94bf04062eca0fdcbe7315a07ac5fd81d7036a10243b788ff0f7607ec0dd41d783ae2f42101c62f0b0d08061d6842e83eb063440983e1063a1ac435783c5109263320ebc1d7036a2f9c0dd8bfb04022ca40fa8bdd32a620849358b912b6235cc5d941f584022ca40eb8bfb03ea0dbc0da854503762d642fc83df07c22e443f1810d0412) (ReplayFast.packedGroup 6 0x199404e4017802e1dd43b88417007b0ec41d788f936ad005e3ac80150eae00f404b805b070e0ec41d7997111f2005cdab8305000a1c340568095013e03c409497d50a05027edab8005013a401424d836d0eb2005426785bf035a2b4a04ac70d2ca20b1c11280bd2e623f2202dc097003e02540029b570a2e03241e8835d1216133c01e83f5013a106c292800536ae145c055851b0eb200543ab850501720314ae786fd11d25384d54805b013d025601e801f01aa0274802836d36ae104c802870d002a133c1a485bf0346028c05080952546123c23a814b01ba01742a1821f092e070a06edb570eb200543ab81df0a1e53144938ad281ab1eac20b40c98c760db404e40b9a50e15642b0834b02fe057c249806e815b401404e972f0536039c014839903be1f64208938c812f1d643ab80ad01721f2c28d851d01ba0324140833f103e158420b847f309618ec3e5834b096e027420d87d9012e04ba064c7572ce102e63ab80ad28ea00f400f9b571a3e1c3405c866f0ce21b1c2f29925070e0174bfd40b9b6ae40143ab8005002a0322056c03d002a1d5c0569b57000a1c3480280b901935c5404e870d01e219ac25040b98cde061433896350d8e1792056c7570c76146c28e80ab0a2e03741959715089a09146d283d1079206f201ec7590eae69b42c884e709ca00f405689232e2902b600a9b57000a027480280ff0fb100f63ac859109ca137423484e70b1a149400f9a6d0eae56b400a83f52e2602b404f80ed36ae00f4002836f0191027e3ac87570a0a1da43c69b570a3a02ac28b80dd0656027a056c7590b2211a400f9a6d0eae56b400a850507ea02e401e851d0156145c06280dd0dfa016c9b18b6880b71b8c48180ad11fd00f63ac859134da5c4c23484e70b1a14f43ab95ad0ac60274802825b040e0a84245803d01e60e1c1d8997101ba016c09e801701aa05a412682730a8e572a05cc7590b22139426e846909ce007cd3687572b5a00541fa836f01720314dab80050193027480284130fb232441cc970f04321ddc12e40c58f5602ac02140b98dc614143c686fd2dea6d5c48188ff0156145c056c8a50f7602b438b409f87960324062809f01722c22064cb67057e05d41ea8118818b5bd43a6831b120223fcd3b8ab9018902e60d7868d02cd02b641e94770921005edab9005013a00143b897bf015a0a1c1a48016815b1dc407e965d082215540ef40ab8a36147440c40998bda118c568409197162e144bb8b86804314a42cf850d0041022e37b80bd05ba509a044c73f352e537c2a640858e1e04b2041c29d2a2e16dc1ed407b927201bc09a893f0ab1019e5f08b891b122d8a01cc2b501761274b0281da8067007c004814480371bac3bd400787be02b2002c941000e00e400d878515da027457982b30066103400282932ba6007cd52966515ea17b42849b1334660b6c455859502ae188c0e6879d0116110202cc33301ed00e63079960800b1cb40028007881e00ca002c09d07d200144a0800723ee1e7403d80fb03a9001e1f48005003625040d88039000e179c07d8067129e3afcaaf883721a63c641a18ad8800f0fa400283f505b6006c4a081b10f0a007cd688007143254b43ce81e92062259c0a48b008073006c4a0878507d200141fa81b1003e07b44a78af305662bd4576818b0bda1424d4a9535346607a45778af70b2a5b6cb9d881c80670fa4002c70d3602545c19a986d053a57ac04e970d3232007c01c803300b26dac0d38a1902da6a94b078ebb06061d8cbb28004806700e43d39517066a5c3404393352a2e1ce4a8587a909ea5c3419a8033010e10c4219861100120c64c36818b3232020c042987c8107545c39c87a909ea5c3419a8033010e10c4c36829d01065e2c0d581050ab60984b629998810b0c142f38089010a107c04888ed26f203246788bd6810b02140488b2103062c7c0668b1a8123078401f84b1095e0ad4197839b079630aa042c8f511da22949bc809101921bec5ed4083aa2e1ce416381b30a961d8a02cc09d039e254201cd70d2a2e0cd4365401b810a5efc1698039010a006c1f481b1010601643cc950b0fd25c3416d8293003e18440438009266a1872042c2d3003600e43ce87ab354a574c0d882db02ae0fa4033809c8107006c16995d303620b6c0ab80390f566a941f48293003e1dd495c9271048e1e740838085147206e43b18003131501660cb970d03360d34019401b803600e43d582d336d603ec1f4879d02da069c938401b87d200e4055879b0b5a0a740ec809d081a1e743d582d30eea01ec1ed978b05b606ac05c805901322774c7581570106347c108843716465acc00d41d981560f441e4809d081a0b4c4a740ab81560fa40e7c1b1300e553a055c09d12a249c4169978b295e01f41f4816c807325049d997bb33c21e7c2d6801f00120274055840d05a6073c182876125726784206801f15ba6e1c4e281df2586250c25a978b118200e20e7c2d3234a091c3b040ab839e007c27089710eba1a2c2eb99e1081a14943ba84cf0316179c04e97bb00ba0b4c05581d903d6173c2578bc916c608745dd41eb913e228446188f703f64e8c0f58bce83f70ad4d4b8b5e83d72274444889f11864e8c0858bc083b32d945e58bd717ca682cba241cfb3c2179c20682d3003e02740ec91a5033e073c08697bb0316)))) (q (q (ReplayFast.packedGroup 6 0x8b405940c9819e6aa448188a50192031c5d3832f001e16f404a83cf157a1a2c030997702f103260648ba9065e033cd5488ff0f764d4c0638ba700ba00fc3f08b308193031c5d3800f01921e34dab80d08193032400740cf818e2e9c00785f30bf213b460180c98b5e0dca063c32f0dfa003c06485e7013a031c2fd8ba91756067c13a862a81930cbc39f800f0fca164c1ef84df1755031e2fc9a72801f003c063800d013a17e45d540c797060cbc04e80c9031a075cad19585174e031c58d40c9819e003e5c1800f0163100404e400f8192003c0588325075a525a058c32f170602c4069400f8162003c5d480c9065e03543288bad175e0af45d540d5865e2e0c069c2ef163502c65d685f30139003e00785fb0139003e19780c9001e2e9ccdf874b0f2623fc3dd890311722e0c17780b1165e0074acc40b1974e0cbc19283ad003e0fb4a4b89773336563c603821731861a2c20e80b132e1003e063832f17060bbc3a5879311fe1eec93d80d30e4609b406a8b2f001e25ca06ac0c917061dcc259833111d6062c4a48ada81a70cbc5c182ef0e962eb4b778b2f07420c6400e989481932d745c1832f0192362458d40c981922d72067c00d175503265c183fb065e031c5d3873f33f2007a063c05d003d02c623595ad0b9102ae0cd82a90a0d02963b8870f08bd026e36c829f0536266203ec419074e106a024c5050092183cb2d84ad3512510c2c1978b32210126d1d801f0a0a183c483807d00ca0124cbc40459716011457a40498c1e12cca7b8015068e183c2599a89003e1edc004870d02221a04237843b0a821ce43b980490aa2204410a4049803e001430794f70e1a5c4448387b7003a00242599a89301e11bc00a809b0c360444340966718321ce41fa809d326a5f440d58aab109a0d8416980a500923f7c0e88338814b268c1798b70813706740d481a50fb60074c9a407db4761414307801f09666a2429c853f001260540884065977a14245d3405f8ea61d9c293810b110e1eecab088dc80976d5c8fb402d972a2bf4c548b2c804709ac4dd400d91c64a0439c80230a3614740258111001a23e479682830cb10036d2a86010046007c006804b0c82017c00e928102221a2c00a92a90a2e272c2828739329a062c04e88e309664f1c4a0877300ca5f440d684ef09ce0d6c535856b02c65c940b086df0cce688cc62940d005901964a0818926e60a6c1a097250e12579412980b109ce0bc41c9405f8c0200340258641002a12cc1a3404b8046145c28e851b25021ce4471994d2f86171c2b682270096047440c81ad06d1012e11387390536035c10a815f1e5a1d7a011d2810e726954300994d05fe02740ce84b3001a4f1c4a092a90ee61854321863f002a007c0bd87550b8e171447e802300fa582c06780ef01d60e5404d867301c209bc0558347013a0294c9180650fbe04c40258ae5018e017c24083ef21c205bc8c640a59ffe074487140239342036c1c280d2801b2504259860134aa653494093c703520694da587390046029420b940d001a0d9c00e91d8804725043009a5511c609dc052800d072e0e52006c015001a18f200bc017004502de05b860f32161dc429c842333ce193a05bd9b3002a00243b1402f94ba02f42259333016e1ff41318811088a00bc49c40c58df619240c686e50a12088444f886f114a2424cae9a250e2e0a4414b86932da502e61f0815a81631b7439a81c2815b179c0c840ab85f2381a051c32f175e1244d2240a181b24fc204fc98d0139025e295992902d502561f49673056101ae37e86f107d20a742fc8407256223fc9a985d5031659ec158868b0cf60c1416482332db5016e4be839a805b234c468927b0f76499499c871f0e4e1d2cd7683c1055900a63ce9b568003000400cc4330719000600083df0ef2006434584d30305006600c802d06260c5417280290eba00c6c569b56805b006405e86f72ba600c401680030ebe0d643f494f509b6682434c84ab13e100c600c80bd0dee2474b22402d821a0064ae982930052000415580bd0dee1d8c3ae82850fd202c4dab85210c7e596434c85d9034100a600080190556039a00cc05b00020f7c3bc86e1089602f437b80190532040438582cb046e58ec10b874f006200a40168a6b0d0a082c345838d08662434330885d11aa01ac3b8869912c206da035c8af08f1006602d800107be1de4035838d042e10cc00c406b817a1ff4500826302a202dc21f86d9102201bc09a80e3099e0d742ad8a2d0006608c00682130d460a2a02dc00107be043422580bd00b61ff45008263016e10fc36c8299102201bc09a847d099e0d74061855b03ee28b441d800900061ee420a800d057211da02dc05b0719000e00185bd36ad016e2198001042e0f7c3bc8019921a060a000c10d0116025422580bd00021b3400c81d32cb209fc233844501fa13dc035805b03fe070a000c6f7012e14cc948965b1256000204bc2fb021a2c5c0458b2d021a056c44d809c80b76d5c02d4095817a2d0c1e9829b053e59b409a893936ca070a045c44b017a126404a808b058e04241408762812b025424c8a5d0ee2043405e86f701f2079c04b81c111ce17f204bc0bd01f21dc422586f7027204d40d28811059e09fc233806b09ee136c28f89ae812b126452e8771017a26dc40880e680b7056c8fb4017802e) (q (ReplayFast.packedGroup 6 0x71430a8039005e02ec00c89031afe01541ab840b0235006602e818300be16c401381c511722294b5c800f12be0e6c21e8745003100be01381c5036a076c1f4808330a20c9c08d802e8073009c0e285f90566102401c80bb13aa00bc0da818b0de6076a01cc027038a0accace8903114a1854dab85310b62017ca24807d2d7248646b6800f0cf2257c01bcee5040900be01381c50bf2201c0da800f005304340ed40278f1a1dc400281db006e00a4257802f0176009c00489d1096202740c685ed009a56140c188a3063a4cacaca85550565009e04e804f004e060c01780bb005212bc3c68005006e1dc405e86f707da15c41cd874300721cbccb882313336332c0b999aa809f02740138183009b00bc01480a9095e02ec25885ed000a076c0c6958511464cac3c680370ee202f437b83ed13d20134387999d127a01c41a996a8809b076c257818d05660fac04d80e6804f1e3400280370ee2013c38698070c22155425480e70826013401384510b15013e4a0800503b60c7401780bb005212bc3c680370ee2013c2aa809d05660634cd79594805f01743c68005006e022c4a0802e805300343c68005006e12b43b899b3278200a43cd83fd0c51028e2fa80a1801a12ba02fc68b00be6c7cdab803b09190266302938280bf1a2c02e8771000a017ca3a839b0d1a093c06185b1115e1c1c34281350ec60e0cb8c40198032197204bc61536ae4962025c09707be012a04bc05d000200fc47692650896016404c80970bd60e8cd54409980ba022a025c04b15a223b4932805d00b2185404e85ed01262b9cd5f8081001e112c04b802f86ee039c15782ab005d020637f809d0bda23dc3de88ed26f223d4452886f0dc6172c2848ce92802657c09d9a253466188c38b80812f060c1c9ad404b80ba016430a804b0ee2022c04e800f0bda024c6848b870c22053a02cc615000a6d5c2e580a10132001420d809d0bda1854dab80f507d2694c00780ab04260164562818122ca0d34ba540a1813a00144bc818b04ca033c5e340998c9a2a8a04bcb9508f62fc4a1888ed26f24a840f9809c81270634231828e80ab12c412796b7095d00de0e28941096200dc02a80930dfe4f0420882b28127250402a803700be027424e85f10092003c3728907010a22b434580b680ab00dc04e894100be003c37284b100aa104415984af010e076c37f837e80ab003c02f8941006e12c425797bf013a127404381db00aa227c45180c501762294995824f00ba060c18e959505666b7cb29830508d9021e24e9483095d00de4a084b103b600dc483809d128200dc02f8009010e347c0ae860f093a045c0429026810f02744a080370092017c043841325c666cc3079711056a005403982f513ca17c424e4087813a021c00480852409021e1fc82b4810b12742cb80ba806f12bc4a0805f006e013e02785f70139013e0ee85ed013900de02f849d056a003c042811f0a5612944a086e50ea612c42849483159e227c44e9379264e21bc4188889115200dc06f84bf009e187c241859d013a0c843a983f9064606ec49a8d6504ce0d140504085801e250415a875309621bfc29584a50dca1424a418acf113e22744519379264e21bc4528889265622a401b84bf0e2e1c6c02783eb0c3e121418381db031a1674d10405f92824a0cc03809d001e5eec30881db00be014c25884af018a093a02fc4af001e0acc04e83f50dca0a4437f84b12ae608bc394889e801f0cbc04e800f176e25040438b8300be2eac0c680850172007c04c8bac80bf021402f800f120e2eda02fcb1b003e003c5db808717062e9c0fa8bab001a2eb4024984d0b0a23dc57687bd00be2d74cea990b1752179c94a405f810e2e0c58d801f001e2edc5d381f5175600345d6831d0e8202e437183f900be536c5d4818b0125021600f805d010e021404b873901462d745d383ed001e2edc5c195bd2b1e048411580c9175606340678bad067a2744ac940cf8dc6625a064cba7001e2edc34e8899175202245d640a3974e007c0078bb706de03245d5869d175208740068bac812f2ebc00f800f176e021c5c183f716ba025c387870715da2ec42488126812f007c02e8ba7001e2edc1fb80c917562d7404b80a3176103265ae873f003e1b8c0078bb7010e2e0c0c69605175202a4c4b8bac8147007c0078bb72d8e2eb410e87b71751025e00f800f176e021c5c1875110862eacb638049352e4d140124085801e2edc3b88b832aba025434583f716ba07e45d88127010a2bb204ac8550b71021e0078005176d003e00f809d012a028c006832f010e025c3718bad0be6003c5ae80073155003e0f1800e8147003ccad8094812f1cfc091826c812b0274043832f0dfa003c3c68769175e2eac39e85f901922d7404a8aed101a56841de85931206240402e83df11722c6c05582db12f219340c58ba90e96025c19d80a312ea630a064c32f010e2ebc39e80c78dea027204ac32f010e2ebc39e86e30dfa003cc28840b07be6b8c5d84087865e003c04383f5013a101c40695d916362d743a098512ba2102c1ef819f17622eac3a485f918bd021e04e800f0e5a1e3406480950c26031c5d3800f04fa1dd44578333010e6cb40ac878d36ae6c7c475868b02ed025619780c90bce6aa448188a5018e2e9c371800f07d21bc404a83cf0d161e1c18298b12db6) (ReplayFast.packedGroup 6 0x2cb43a08abd079e1bc461d868b0d3e2fdc37d80290166018442b8a23038500a600986e306222faa00cc013001e1b8c41a88ed26f20064a9198f1031600a404e85f9334a62945ca4029801e004c371883511ea21bc0148019094a53ec476937931e2062c294952311e61cfc00a8767013a072c2fc99a517e22dbc5ca81592a262fdcaee8b2c8033004c371883511da499400a8be10072004c371883511ea2294014801517c2688c345803500321cfc01d8bdb26ce50542468041013a00f4017404197c26b1404e403b914a004c371801517c26644d11403580261b8c007883511da499447a88a5002a179ca918be10dfa6aa4d3c88cd27420fd45e4874d17b62d8c04e8155106500a600986e3106a23b49328019002a00a45f080350bce18141734035802a00a45f0850500261b8c41a88ed24ca006401a813300732f24d43809c806b00540148be10a0a004c371883511da499400c873f17b64d9c9d0838b013a00be2008833358a2e24c28808f2ba100a6007850500261b8c41a88ed26f223cc39f87672a4663c42528529031600a40178bf7006a0274cd28b950de62cb4aee8b6f008225e201ac015071500be00c801502660e2a014c00f0026548c010c5f901390066009800f002a00645eb8beb0602548a00cc013002a00641ee809c80336d5c00789f30a121b8c41a88f70f7a23b4932952324b2188c5f084eb35526a2c04e4015802600640068021002a00140cf8beb178e49fc0f18bd516de087404e401580420064006800f00260054dab8beb13c6279c5e39a97096623d447988a510fe00a45fb87bf0d261a4401784d117a900bed4b88f70f7a23d4452886f0a12044c04485970c4e27bc42d4029978e2fac3db846b17aa522c01d8bf0802b0064006802909661c345de8773001e004c00a87b724fe2f040cc8137177e23ac69784231021005600c800d00521c3430787a707ea02745c289a9135a2ef4024800f00261b8c5dc85f1002a299458e801d13ae62a411e86f91a8e1adc469859d0b3607c418881e53449005600c800d00522ef404e8bb90012183c9d980150ec61a2c0178b5f00e605f2017c0190e1a183c3d3800d177a1dcc00780130dc610443978aef0dfe0c4439e8095177d00a6014801d001a006400780130dc620d447b87bd11ea229443788b911e60124386860f013a267c9d98015005e0d8c1dd402f80261cfc37180090ec61a2c9e187170d661bec37f811f005e149c214811316ca2bd45f1985917c900be5e696c1179d00a600780130f0623dc3de88f5114a21bc006804900321b8c0148b8b023e1bfc386860f0e2e02744cf868b2e2a044c46d87b7170d00a601483f5278100a6006800f00261e0c47692a111ea22944378049013a00a40c599ea80531b8c1e194050d6e1af414b9a2f0fe9009e1398cd08043004c37e8019001a003c3718021177a26b44d4806525062ee44ca8cf70e9617bc565890312021c8c3a08a6500a203040b880e5114a20c4223859b2d722d7c13988793432101c6b24021a506003c3c6800d0042049404e4021802652fc47b87bd11da499447a88a510de1bf4d3c878f27422f2c4d889b50e9a2f3c28496b9344a187c3118b610d1609cc2d0859f13de594c41f9390803300349418019179600844839b568043003c4f984b31a3e60049d795c32d5a13ac04f401980ba001c299800f00261b8c00c89070f926c2cdab8beb015a27cc28486f909c6347c2ca95c311f500663a587c9033e004c37e878d00ba001c29986e30f92062c04e80ad2dda1c8c3a080af162d004e01381c50032127401c84b134f623fc9a9927b0026003c03f808700ba14ccd15809d0282062c1ab802e8027006424e8027038a00e42589a7b12021d2c00984af0a56008402e844b03060e6c3fc8028804312bc00c849d004e071401c84b134f623fc9a989011112240c40d89050bde1d2c37e8ceb058202ec230805711b24dbc01a92210042115c1b7810b02861af4251850521ee1014aa582b3060e08ec16f40138032127401381c5007212c4d3d89011112240c45285ef36ae1d2c3b9811501760214027936f049e04fc04e95210aaa1414312802503da0e6c00984e90255013e00c8039004e6d5c027839b0c8e1dcc24e81c5096202ec2938743059a0c641ae8027003200e4dab804f00aa332cc5e40558a7e6d5c3ae98e53179013e2248ac100771a7c26281870eb900e6050803900ba02ec04e8019093a009c0e286fd0076076c1ab814d038e2a9c251800f056a0fb4ccd823100f100ee95c950b03160fd44704039813a006424e852b004e0714051874b0dfa1da40c183a503b613c400784a500720cb415a811b25622a9c48080bb00b613c400784a50dca01aa01cd4a72b76062c1fa83552df9006604e8019250612ba017c1db03060074a4d4019803212c4c56802f003212c401381c50bf21bf400792691142241495882b502a6093c21286631232076a017c0bb00ba060c0138019096201340ed831d031a071401c85b5299a10cc02f85f90ac61bf467582c1005e240c47f88b9114a4d4c93d8337094e51fcad486b1052e0a5439087250a5e19ec38b87b30f6a197407488051046224c1cd830b0b460f3c55e806304e2018401d81fd21a101362da8147013100e61ab864d023500be01381c50dfa4ac4d5482b50c9a0d5a00cc5cb004e))) (q (ReplayFast.packedGroup 6 0x4c3b880030dc66764590800b002a002438680bf300e026c209400b8016000a00ac00f000615c45ec86470dee02f457986ff00262eec39f86e30ece2f5cd4b88f511e61afc43f84a3002a141426a84332e261a6c1e386ac802b004cd4b88f70f7a23d44528003017a1bdc1f689e9001e15c45ec8af30dfe1b8c38b802502261a2c5ed8bc932e2671a008c003001a241c00880152a4262f40c7857106b65c4c3cb40158b06000a008c011120e004c001809d000e1b8c58e99d90b062bba008c01511ea00444528003336e00340048049002e160c578401780261b8c37f87170d16044200ada970025004629380130e7e1514001809d001a0124003876711ea23cc47b88a50f7a044c0088b6506420d7cc938be317ca160cd1e4011813a00340098011164666d40224011800666dc004800d0092004c37199710d161c5c37d86ff17ca095457a4007801e004c5c48007170a00445c38015001a01245c5809d352e23bc0894015800e00440078b8900262e5400680908023003c17b4007801e2e241e680130dc6003c5c4800308920174003816511da499404e9a87120e2e52007c011002a005c0078b8a802f005c0868002802f004c00b80190de6062c132809c8033000c0868013002e004402e800f179666fc5de4017800600140468011813a00542f680110d6a1bf437d801700322e545c788ed26f2173446c8525170e184413c401780221bec37e86b50bda004c30a85cb00061dd4002805936ae025c5fb80a70c26102c5f8950f298223b40219379020500460098017002217b40018019095223dc3de86230a0a53d2008c00300221414b04401780061dd42aa8058802307c40f785ed002618542e580030dc6005c002805936ae025c05386130ac6004400d88f511ee22943de87170e36187c345848b04e656b4d8f80b5135a572a008c01300b20a8c0028003014e17b42a280cf291a062c0e488ff294a2534008401783e207bc0f685ed0026185400a80030dc6006447a88ed11ee22949bc92650f7a1c5c38d861f0d16122c139859500421514ac2804703160724ad6894d11b62e543778771300e18443b197a70712005a010c015131226140098003170a012c16997388033005400980190005006e009950f33fe2efc02e827a8033543cd4b8b8d08962e12000c0010005005600184a9002602740c6801500ba099400c80cf07fe2f1c0528aee8033003c009809d031a005402e826517d61c343b88bbd000612a422f80e715ea00644769a9680330a3404e818d254249bc087802101362d9200ac003315a027400983b90172005400c80030952004c04e80150772000c44d8045014a2faa00cc00f164500562f68092801f62b4001400b8e1a01dc01940038026003c00180050016017400a8019004602e404e801b1646646405483f5163e17dc03a401b813a06343a08a510036179c47693792542276c1fa97be804700640018005005500660078013002a002c02e8003000a006408f8b17010200fa00cc013001e0054005805d0006001405c8ad111da4de4ab9809c802b000c00a801912822f5a00cc003013a004c00a800b05f61d0402e8005171220e44dc89bd001e1424a3b858511ea23cc47b8af3114a20ac3de801916c61044c8598070bce2f2430f86230b3616740f88023344a1c7437d868b0755008eb9c943f00450066a3b88ed254223d4452886f0a121b8c1fc83bf2a7e1adc35e9a250622009c261400b800600143b88015001e004c005801917762f5c5c48509352e23dc3de809d02262f24c0386110052104c57989330b0a2f6c590813731022f62014c0030e1a005400c8bbb0026002c5eb9a9711ea21bc00786e30a1223dc3de809d02262f24308899f2f76601c452805317b604dc3df8a6d17b100660058003000a003c009809d0032601cbdd861107ea00a42f68bbd353e2e2a014c00f2a462e140c680752a6a02e41528bbe803302740058019004317dc2f68bca8033002c0018005001e004ca918b8517722ef4032818d1a120334a9a80b9086654a45df400b9282000e00c801500261b8c001802117c22f1c5ca805d01722cb43a0877b11ea23cc47688c310564de49508b95063a003c252809d032607cc0c692672b0e2f545f585d313b61adc14b85310c0a16bcd0987250a5a14bc1fc953717ee04842c5834f08ae002c33f40218006006400a80130dc600a40108bbb16422e24b4e88ed24ca02744d381d708022f5c474936334262f6a010c0130042003a014c01300320054007805d00422eea001c019002a003c009800300ba2eec0108bc680071dd400c8015001e004c001827b00522f845e3802f065a22bc04e9a5117a900be001802917e2191c00c8bc7001e00545f08013165a09ec3ba8b6f063602740178bd5009a16c4dab944901a219e401b402f8ece14ac3a994b128cd00a600c809d00260fa43ba8015001e1b8c1348bbb16421d04014832d30a222bc4198bc911d21d2cab64029802600540078269125a2d8a001c013002a00640018029001e00bc3a08021164100be0098015001e031c5b1802180422b12014c6fd07d20cb41d39851315e124c12183f5045a1f1c0ca8bbb155e0ef2001c3e90032003c5e38003065a0e9cc288493048608b40374003957a0f3c37883e905d200a4dab80030166018403d819b037d00a61f482e90026) (q (ReplayFast.packedGroup 4 0x62c00e8840802b002c001800f000e004c39f809d002a1004d8b86510bce00742c9401580261cfc2a2800b0022003c0048007013a100400681250b26080400e400b801600540048011082a1ee490a4015802a002e0078773001500560048011001e001c00986e313f61064213802c801b00340074011801e00240069b56801f002400180310012003c00380130022005400b88ff0f7608f417d9a971775005e0078be135524ce49b185e70e962f6c0348bc8802b00240078be10162001a008c009001e2f8400380b1002e003c0048be1000e004c6b6801117761cfc00a8013001e001c0048be1002e35b40088bbb0e7e1bf4371959301722c8449d94e30f2208f45798749051a234c9d48bda8023003c0088bc900260bec3b088af04960bbc2f38222802f003c0048be1000e004c1fa80111792005c5dd805d05f61d842989b1f05de019c14488d70936179c10d4017801e001c0048be107ea1bf400180130dc61cfc00b9593017224ec2c994e315e6179c3a48bdb13ee0404036401780261cfc1fa8009001e2f8400ad9f916c50046007801300061d2c99c890111fe08f459082fb0ae2564c5dd8bd906be2d8a004c00f0022001c00180130dc6002417d84a9013a67640528af2801300243b8800b8aaa000a004c09d000e003c0088af30522) (ReplayFast.packedGroup 2 0x1f0002001400184f101ea0434dab80ca800300240008417000e002c04e840100224852000c0130006001c007800b002e00540088009013a0034000805d040100360098003000e003c00580170012075c00681248003000458e4017b62e5a54328809d0bce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38268 : (runProg 6 (evenMask 217) (s38268,get4 s38268 0) p38268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h96 h103 h110 h120 h122 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38268 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,(R (R Z7261 u46 46) u110 110),(R u1 Z4 1)⟩,⟨(R u78 Z799 78),Z4554,Z7776,(R u78 Z799 78)⟩,⟨Z1569,Z5675,Z1569,Z1569⟩,⟨(R u103 Z2429 103),Z6804,(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨(R u68 Z171 68),Z3712,(R (R Z7379 u46 46) u110 110),(R u68 Z171 68)⟩,⟨(R u68 Z1010 68),(R Z4967 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z6050,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,Z6932,Z2649,Z2649⟩⟩,⟨⟨Z387,Z3883,Z7477,Z387⟩,⟨Z1180,(R Z5273 u120 120),Z1180,Z1180⟩,⟨(R u103 Z2028 103),Z6354,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2817 53),Z7062,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4354 u120 120),(R (R Z7639 u46 46) u110 110),(R u68 Z587 68)⟩,⟨Z1368,Z5508,Z1368,Z1368⟩,⟨Z2220,Z6646,Z2220,Z2220⟩,⟨(R Z3183 u46 46),(R (R Z7168 u46 46) u110 110),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3546,Z7280,(R u65 Z25 65)⟩,⟨Z888,Z4596,Z7801,Z888⟩,⟨(R u1 Z1668 1),Z5777,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6850,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z3739,Z7403,(R u65 Z218 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1865,Z6134,Z1865,Z1865⟩,⟨(R u124 Z2700 124),(R (R Z6967 u46 46) u110 110),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z440,(R Z4094 u79 79),(R (R Z7508 u46 46) u110 110),Z440⟩,⟨(R u57 Z1248 57),(R (R Z5344 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2071,Z6426,Z2071,Z2071⟩,⟨(R u57 Z2917 57),Z7083,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z645,(R (R Z4421 u32 32) u96 96),(R (R Z7682 u46 46) u110 110),Z645⟩,⟨(R Z1415 u32 32),Z5564,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2255,(R (R (R Z6700 u46 46) u64 64) u110 110),Z2255,Z2255⟩,⟨(R Z3258 u123 123),Z7191,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,Z7298,(R u68 (R u65 Z63 65) 68)⟩,⟨Z935,Z4652,Z7830,Z935⟩,⟨Z1744,Z5837,Z1744,Z1744⟩,⟨(R Z2503 u110 110),(R (R (R Z6880 u46 46) u64 64) u110 110),(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨Z289,Z3787,Z7428,Z289⟩,⟨(R u86 Z1120 86),(R Z5030 u79 79),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z1946 u46 46),(R (R Z6218 u46 46) u110 110),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2737 117),Z7001,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z500,Z4218,(R (R Z7553 u46 46) u110 110),Z500⟩,⟨Z1299,Z5389,Z1299,Z1299⟩,⟨(R u121 Z2128 121),Z6498,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2953 57),(R Z7117 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4441 u32 32) u96 96),(R (R Z7719 u46 46) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1470,(R (R Z5612 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u124 Z2282 124),Z6742,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3341,Z7213,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3644,(R (R Z7339 u46 46) u110 110),(R u4 Z154 4)⟩,⟨Z970,(R Z4716 u120 120),Z970,Z970⟩,⟨Z1789,Z5978,Z1789,Z1789⟩,⟨Z2583,Z6907,Z2583,Z2583⟩⟩,⟨⟨(R u4 Z346 4),Z3839,Z7453,(R u4 Z346 4)⟩,⟨Z1154,Z5210,Z1154,Z1154⟩,⟨(R u103 Z2007 103),Z6294,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2754 53),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4274,Z7599,(R u4 Z548 4)⟩,⟨Z1328,(R (R Z5434 u32 32) u96 96),Z1328,Z1328⟩,⟨(R (R Z2188 u110 110) u122 122),Z6570,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z7148 u46 46) u110 110),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨Z720,(R (R Z4464 u32 32) u96 96),(R (R Z7744 u46 46) u110 110),Z720⟩,⟨Z1507,(R (R Z5631 u32 32) u96 96),Z1507,Z1507⟩,⟨(R Z2345 u110 110),Z6777,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3386,Z7239,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,Z7265,(R u1 Z11 1)⟩,⟨(R u1 Z817 1),Z4566,Z7784,(R u1 Z817 1)⟩,⟨Z1573,Z5688,Z1573,Z1573⟩,⟨(R u103 Z2435 103),Z6821,(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨Z175,Z3719,(R Z7387 u64 64),Z175⟩,⟨(R u68 Z1016 68),(R Z4973 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),Z6078,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2665 u123 123),Z6936,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z3922 u32 32) u96 96),Z7481,(R u1 Z396 1)⟩,⟨Z1192,(R Z5309 u120 120),Z1192,Z1192⟩,⟨Z2044,Z6374,Z2044,Z2044⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7069,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z595,(R (R Z4371 u32 32) u96 96),(R (R Z7648 u46 46) u110 110),Z595⟩,⟨Z1373,(R (R Z5513 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2230,Z6662,Z2230,Z2230⟩,⟨(R (R Z3207 u110 110) u122 122),Z7173,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3555,Z7285,(R u65 Z29 65)⟩,⟨Z892,(R Z4608 u120 120),Z7809,Z892⟩,⟨(R u65 Z1694 65),(R Z5792 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,Z6857,Z2485,Z2485⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3758,Z7409,(R (R Z249 u14 14) u22 22)⟩,⟨(R u117 Z1069 117),(R (R Z4998 u79 79) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z6154 u46 46) u110 110),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R Z2715 u120 120),Z6976,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4108 u79 79) u120 120),Z7516,(R Z462 u14 14)⟩,⟨(R u121 Z1270 121),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z6442,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2927 57),(R (R Z7091 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4429 u32 32) u96 96),Z7691,(R u78 Z681 78)⟩,⟨Z1422,(R (R Z5589 u32 32) u96 96),Z1422,Z1422⟩,⟨(R Z2266 u60 60),Z6716,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3291 124),Z7195,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,Z7305,(R u4 (R u1 Z89 1) 4)⟩,⟨Z942,(R Z4659 u120 120),(R (R Z7837 u46 46) u110 110),Z942⟩,⟨Z1752,Z5845,Z1752,Z1752⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6889,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z304 u39 39),Z3799,(R Z7433 u64 64),(R Z304 u39 39)⟩,⟨(R u86 Z1124 86),(R Z5037 u79 79),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1951,(R Z6232 u64 64),Z1951,Z1951⟩,⟨(R u117 Z2741 117),(R (R Z7012 u46 46) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z512,Z4236,(R (R Z7562 u46 46) u110 110),Z512⟩,⟨Z1305,Z5403,Z1305,Z1305⟩,⟨Z2156,Z6512,Z2156,Z2156⟩,⟨(R u57 Z3010 57),Z7126,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z708,(R (R Z4445 u32 32) u96 96),Z7724,Z708⟩,⟨Z1474,(R (R Z5617 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2290,Z6749,Z2290,Z2290⟩,⟨Z3355,Z7225,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3651,Z7347,(R u4 Z158 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1796 103),Z5994,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2602,Z6911,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z353 4),Z3866,(R Z7460 u64 64),(R u4 Z353 4)⟩,⟨Z1160,(R Z5231 u120 120),Z1160,Z1160⟩,⟨(R u103 Z2011 103),Z6310,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2759 53),Z7037,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4300 u120 120),(R (R Z7608 u46 46) u110 110),(R u4 Z557 4)⟩,⟨(R Z1338 u122 122),(R (R Z5438 u32 32) u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2195,Z6594,Z2195,Z2195⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7154 u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z724,(R (R Z4468 u32 32) u96 96),(R (R Z7755 u46 46) u110 110),Z724⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z5636 u32 32) u96 96),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2402,Z6782,Z2402,Z2402⟩,⟨Z3415,Z7245,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,Z7269,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z4574 u120 120),(R (R Z7791 u46 46) u110 110),(R u65 Z845 65)⟩,⟨Z1597,Z5707,Z1597,Z1597⟩,⟨(R u103 Z2444 103),(R Z6828 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u1 Z186 1),Z3727,(R (R (R Z7394 u46 46) u64 64) u110 110),(R u1 Z186 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z4981 u32 32) u79 79) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),Z6094,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2672,Z6941,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4069 u32 32) u79 79) u96 96),Z7486,(R u65 Z421 65)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5322,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2052 u39 39),Z6390,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7074,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z619,Z4382,Z7657,Z619⟩,⟨Z1384,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1384,Z1384⟩,⟨(R Z2240 u123 123),(R (R Z6674 u46 46) u110 110),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3233 u64 64),Z7182,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3575,(R (R (R Z7289 u46 46) u64 64) u110 110),(R u65 Z33 65)⟩,⟨(R u86 Z901 86),Z4624,Z7818,(R u86 Z901 86)⟩,⟨Z1706,Z5802,Z1706,Z1706⟩,⟨Z2489,(R Z6868 u64 64),Z2489,Z2489⟩⟩,⟨⟨(R u78 Z256 78),Z3763,Z7416,(R u78 Z256 78)⟩,⟨(R u86 Z1108 86),(R Z5013 u79 79),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6174,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2725 53),(R Z6981 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z467 78),Z4192,Z7529,(R u78 Z467 78)⟩,⟨(R u121 Z1277 121),Z5356,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z6462,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2940 121),Z7098,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4433 u32 32) u96 96),(R (R Z7701 u46 46) u110 110),(R u78 Z689 78)⟩,⟨(R u124 Z1430 124),(R (R Z5593 u32 32) u96 96),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u124 Z2271 124),Z6725,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3317,Z7199,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3621,Z7314,(R u68 (R u65 Z115 65) 68)⟩,⟨Z956,Z4672,(R (R Z7843 u46 46) u110 110),Z956⟩,⟨Z1762,Z5868,Z1762,Z1762⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6898,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u103 Z323 103),Z3826,Z7439,(R u103 Z323 103)⟩,⟨(R u86 Z1128 86),(R Z5042 u79 79),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z1971 u110 110),Z6254,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2745 117),(R (R Z7023 u46 46) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z523,Z4248,(R (R Z7574 u46 46) u110 110),Z523⟩,⟨Z1315,Z5410,Z1315,Z1315⟩,⟨Z2164,(R Z6532 u64 64),Z2164,Z2164⟩,⟨(R u57 Z3014 57),(R (R Z7133 u46 46) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z712,(R (R Z4450 u32 32) u96 96),(R (R (R Z7729 u46 46) u64 64) u110 110),Z712⟩,⟨Z1485,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1485,Z1485⟩,⟨(R Z2319 u46 46),Z6756,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3373,Z7229,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3677,(R (R Z7358 u46 46) u110 110),(R u68 Z163 68)⟩,⟨(R u4 Z987 4),(R Z4938 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,Z6018,Z1805,Z1805⟩,⟨(R Z2610 u122 122),Z6915,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u68 Z367 68),Z3875,Z7465,(R u68 Z367 68)⟩,⟨Z1165,(R (R Z5238 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u103 Z2016 103),Z6326,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7043,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4314,(R Z7622 u64 64),(R u4 Z564 4)⟩,⟨Z1346,Z5447,Z1346,Z1346⟩,⟨Z2207,Z6606,Z2207,Z2207⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7160,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z767,Z4480,Z7760,Z767⟩,⟨(R u78 Z1545 78),(R (R Z5642 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2408,Z6787,Z2408,Z2408⟩,⟨Z3422,Z7250,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R (R Z7274 u46 46) u110 110),(R u65 Z21 65)⟩,⟨Z873,Z4586,(R Z7795 u64 64),Z873⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5757 u120 120),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2461,Z6837,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z208 65),Z3733,Z7398,(R u65 Z208 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1860 68),Z6110,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2690 u60 60),(R Z6945 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4082 u79 79),Z7495,(R u65 Z428 65)⟩,⟨Z1235,Z5334,Z1235,Z1235⟩,⟨(R u103 Z2060 103),Z6410,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2881 u64 64),(R (R Z7078 u46 46) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4414,Z7665,(R u78 Z632 78)⟩,⟨(R Z1392 u123 123),(R Z5547 u120 120),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2246,(R (R Z6690 u46 46) u110 110),Z2246,Z2246⟩,⟨Z3245,(R Z7187 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3583,Z7293,(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,Z4642,(R Z7822 u64 64),Z917⟩,⟨Z1736,Z5818,Z1736,Z1736⟩,⟨Z2499,(R Z6873 u64 64),Z2499,Z2499⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3780,(R Z7422 u64 64),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1116 86),(R Z5023 u79 79),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u117 Z1917 117),Z6206,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2731 53),Z6990,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4204 u32 32) u96 96),Z7544,(R u78 Z479 78)⟩,⟨Z1288,Z5376,Z1288,Z1288⟩,⟨(R u121 Z2121 121),(R (R Z6478 u46 46) u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2944 121),Z7107,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4437 u32 32) u96 96),(R (R Z7708 u46 46) u110 110),(R u78 Z699 78)⟩,⟨Z1447,(R (R Z5608 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u124 Z2278 124),Z6733,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3327,Z7204,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3635,Z7326,(R u4 Z144 4)⟩,⟨Z966,(R Z4680 u120 120),(R (R (R Z7850 u46 46) u64 64) u110 110),Z966⟩,⟨Z1773,Z5962,Z1773,Z1773⟩,⟨Z2575,Z6902,Z2575,Z2575⟩⟩,⟨⟨(R u4 Z339 4),Z3830,(R Z7443 u64 64),(R u4 Z339 4)⟩,⟨Z1135,(R (R Z5195 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z1975 u110 110),Z6274,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2750 117),Z7028,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4263 u32 32) u96 96),(R (R Z7584 u46 46) u110 110),(R Z541 u79 79)⟩,⟨Z1320,(R (R Z5418 u32 32) u96 96),Z1320,Z1320⟩,⟨(R (R Z2183 u110 110) u122 122),Z6550,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u124 Z3097 124),(R (R Z7141 u46 46) u110 110),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z716,(R (R (R Z4456 u32 32) u96 96) u120 120),(R (R Z7737 u46 46) u110 110),Z716⟩,⟨Z1497,(R (R Z5626 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2336,Z6762,Z2336,Z2336⟩,⟨Z3380,Z7235,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3692,(R Z7369 u64 64),(R u68 Z167 68)⟩,⟨(R u68 Z1002 68),(R Z4946 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),Z6034,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2623,Z6923,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z377 68),Z3879,Z7472,(R u68 Z377 68)⟩,⟨Z1176,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1176,Z1176⟩,⟨(R u103 Z2024 103),Z6342,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2806,Z7050,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z580 68),Z4334,(R (R (R Z7629 u46 46) u64 64) u110 110),(R u68 Z580 68)⟩,⟨Z1363,Z5471,Z1363,Z1363⟩,⟨Z2215,Z6630,Z2215,Z2215⟩,⟨(R (R Z3179 u46 46) u64 64),Z7164,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4496,Z7766,(R (R Z782 u14 14) u32 32)⟩,⟨Z1565,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1565,Z1565⟩,⟨Z2417,(R Z6792 u64 64),Z2417,Z2417⟩,⟨Z3428,Z7254,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,Z7262,(R u1 Z6 1)⟩,⟨(R (R Z809 u79 79) u96 96),Z4556,(R (R Z7778 u46 46) u110 110),(R (R Z809 u79 79) u96 96)⟩,⟨Z1570,Z5680,Z1570,Z1570⟩,⟨Z2430,Z6810,Z2430,Z2430⟩⟩,⟨⟨(R u68 Z172 68),Z3713,(R (R Z7384 u46 46) u110 110),(R u68 Z172 68)⟩,⟨(R u68 Z1012 68),(R Z4970 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z6054,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2660 u123 123),Z6933,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,(R Z7478 u64 64),(R u1 Z389 1)⟩,⟨Z1181,(R Z5281 u120 120),Z1181,Z1181⟩,⟨(R u103 Z2029 103),Z6358,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2819 53),Z7065,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4362,Z7640,(R u68 Z589 68)⟩,⟨Z1369,(R (R Z5509 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2222,(R Z6650 u64 64),Z2222,Z2222⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R (R Z7169 u46 46) u64 64) u110 110),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3547,Z7281,(R u65 Z26 65)⟩,⟨(R Z889 u22 22),Z4598,(R (R Z7804 u46 46) u110 110),(R Z889 u22 22)⟩,⟨Z1680,Z5778,Z1680,Z1680⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6852 u46 46) u110 110),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3741,Z7404,(R u65 Z219 65)⟩,⟨(R u117 Z1064 117),(R Z4993 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,Z6142,Z1871,Z1871⟩,⟨(R u124 Z2701 124),(R Z6970 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z450,(R Z4096 u79 79),Z7510,Z450⟩,⟨Z1256,(R (R Z5345 u32 32) u96 96),Z1256,Z1256⟩,⟨(R Z2082 u120 120),Z6430,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2918 57),Z7084,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4422 u32 32) u96 96),(R (R Z7683 u46 46) u110 110),(R Z651 u79 79)⟩,⟨(R Z1418 u60 60),Z5566,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2263 u60 60),Z6702,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3259 u123 123),Z7192,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,Z7301,(R u68 (R u65 Z64 65) 68)⟩,⟨Z938,Z4654,(R (R Z7833 u46 46) u110 110),Z938⟩,⟨Z1746,Z5838,Z1746,Z1746⟩,⟨(R Z2504 u110 110),(R Z6883 u64 64),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z295,Z3789,(R (R Z7430 u46 46) u110 110),Z295⟩,⟨(R u86 Z1121 86),(R (R Z5032 u79 79) u120 120),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z1948 u46 46),Z6222,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2738 117),(R (R Z7005 u46 46) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z503,Z4222,Z7555,Z503⟩,⟨Z1300,Z5398,Z1300,Z1300⟩,⟨Z2131,Z6502,Z2131,Z2131⟩,⟨(R u57 Z2954 57),Z7118,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4442 u32 32) u96 96),Z7720,(R (R u78 Z704 78) u110 110)⟩,⟨Z1471,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1471,Z1471⟩,⟨(R u124 Z2284 124),(R (R Z6744 u46 46) u110 110),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3351,Z7220,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3645,Z7340,(R u4 Z155 4)⟩,⟨(R u4 Z973 4),Z4731,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1790 u39 39),Z5982,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2585,Z6908,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z347 4),Z3840,Z7455,(R u4 Z347 4)⟩,⟨Z1155,Z5215,Z1155,Z1155⟩,⟨(R u103 Z2008 103),Z6298,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2755 53),Z7034,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4287,(R (R Z7601 u46 46) u110 110),(R u4 Z551 4)⟩,⟨Z1331,(R (R Z5435 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2189,Z6578,Z2189,Z2189⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7150,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨Z721,(R (R Z4465 u32 32) u96 96),Z7746,Z721⟩,⟨(R (R (R Z1521 u14 14) u22 22) u32 32),(R (R Z5632 u32 32) u96 96),(R (R (R Z1521 u14 14) u22 22) u32 32),(R (R (R Z1521 u14 14) u22 22) u32 32)⟩,⟨(R Z2346 u110 110),Z6779,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3390,Z7240,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,Z7266,(R u1 Z12 1)⟩,⟨(R u1 Z819 1),Z4567,(R Z7786 u64 64),(R u1 Z819 1)⟩,⟨Z1590,(R Z5689 u120 120),Z1590,Z1590⟩,⟨(R u103 Z2438 103),Z6823,(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u1 Z176 1),Z3722,Z7390,(R u1 Z176 1)⟩,⟨Z1018,(R (R Z4975 u79 79) u120 120),Z1018,Z1018⟩,⟨(R u4 Z1838 4),Z6082,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,Z6937,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3923 u32 32) u96 96),(R (R Z7483 u46 46) u110 110),(R u1 Z398 1)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5314 u32 32) u96 96),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2046,Z6378,Z2046,Z2046⟩,⟨(R u117 Z2845 117),Z7070,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z599,(R (R Z4372 u32 32) u96 96),Z7649,Z599⟩,⟨Z1375,(R (R Z5514 u32 32) u96 96),Z1375,Z1375⟩,⟨(R Z2236 u123 123),Z6666,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R Z3209 u110 110) u122 122),Z7176,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7286 u64 64),(R u65 Z30 65)⟩,⟨(R u86 Z895 86),Z4614,(R (R Z7812 u46 46) u110 110),(R u86 Z895 86)⟩,⟨(R u65 Z1698 65),Z5795,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2486,(R (R Z6859 u46 46) u110 110),Z2486,Z2486⟩⟩,⟨⟨(R Z250 u14 14),Z3759,Z7412,(R Z250 u14 14)⟩,⟨(R u86 Z1104 86),(R Z5000 u79 79),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 Z1903 117),Z6162,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),(R (R Z6978 u46 46) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z464,(R Z4114 u79 79),(R (R Z7518 u46 46) u110 110),Z464⟩,⟨(R u121 Z1271 121),(R (R Z5350 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z6446 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),Z7093,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4430 u32 32) u96 96),Z7694,(R u78 Z683 78)⟩,⟨Z1423,(R (R Z5590 u32 32) u96 96),Z1423,Z1423⟩,⟨(R Z2267 u60 60),Z6719,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3296 124),Z7196,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3603,(R Z7306 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z945,(R Z4660 u120 120),(R (R Z7838 u46 46) u110 110),Z945⟩,⟨Z1755,Z5855,Z1755,Z1755⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6892,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z306 u39 39),Z3801,Z7434,(R Z306 u39 39)⟩,⟨(R u86 Z1125 86),(R (R Z5038 u79 79) u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1954,Z6234,Z1954,Z1954⟩,⟨(R u117 Z2742 117),Z7013,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z514,(R Z4237 u120 120),Z7567,Z514⟩,⟨Z1310,(R Z5404 u120 120),Z1310,Z1310⟩,⟨(R Z2157 u46 46),Z6514,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3011 57),(R Z7127 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z709,(R (R Z4446 u32 32) u96 96),(R Z7726 u64 64),Z709⟩,⟨Z1476,(R (R Z5618 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2295,Z6752,Z2295,Z2295⟩,⟨Z3357,(R Z7226 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3671,(R (R Z7349 u46 46) u110 110),(R u68 Z160 68)⟩,⟨(R u4 Z982 4),(R Z4925 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1797 103),Z6002,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2605,Z6912,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z361 68),Z3868,Z7461,(R u68 Z361 68)⟩,⟨Z1161,Z5234,Z1161,Z1161⟩,⟨(R u103 Z2012 103),Z6314,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2761 53),Z7038,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4309,(R (R Z7619 u46 46) u110 110),(R u4 Z560 4)⟩,⟨(R Z1339 u122 122),(R (R (R Z5439 u32 32) u96 96) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2196,(R Z6597 u64 64),Z2196,Z2196⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7156,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z725,Z4474,Z7757,Z725⟩,⟨(R u78 Z1536 78),(R (R Z5637 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2404,Z6783,Z2404,Z2404⟩,⟨Z3417,Z7246,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,Z7270,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z4576 u120 120),(R (R Z7792 u46 46) u110 110),(R u65 Z851 65)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5753,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2450 u79 79),Z6831,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u65 Z202 65),Z3729,Z7395,(R u65 Z202 65)⟩,⟨(R u53 Z1039 53),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1854 68),(R Z6098 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2673,(R (R Z6942 u46 46) u110 110),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4070 u32 32) u79 79) u96 96),(R Z7487 u64 64),(R u65 Z422 65)⟩,⟨(R u86 Z1209 86),Z5325,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2055 u39 39),Z6394,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2865,Z7075,Z2865,Z2865⟩⟩,⟨⟨(R Z620 u14 14),Z4384,(R Z7659 u64 64),(R Z620 u14 14)⟩,⟨(R Z1389 u123 123),(R (R Z5519 u32 32) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2241 u123 123),Z6678,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3234 u64 64),(R (R Z7184 u46 46) u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,Z7290,(R u65 Z34 65)⟩,⟨(R u86 Z903 86),Z4626,(R (R Z7819 u46 46) u110 110),(R u86 Z903 86)⟩,⟨Z1712,(R Z5813 u120 120),Z1712,Z1712⟩,⟨Z2490,Z6869,Z2490,Z2490⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3775,Z7417,(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1110 86),(R Z5014 u79 79),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6182,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2726 53),Z6984,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4194,(R (R Z7535 u46 46) u110 110),(R u78 Z472 78)⟩,⟨(R u121 Z1279 121),Z5357,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),Z6466,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2941 121),Z7101,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4434 u32 32) u96 96),Z7703,(R u78 Z690 78)⟩,⟨(R u124 Z1435 124),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2273,(R (R Z6727 u46 46) u110 110),Z2273,Z2273⟩,⟨Z3321,Z7200,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3627,(R (R Z7316 u46 46) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨Z958,Z4674,(R (R Z7844 u46 46) u110 110),Z958⟩,⟨Z1763,(R Z5871 u120 120),Z1763,Z1763⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6899,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z328 u79 79),Z3827,(R (R Z7440 u46 46) u110 110),(R Z328 u79 79)⟩,⟨Z1129,(R Z5050 u79 79),Z1129,Z1129⟩,⟨(R Z1972 u110 110),Z6258,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2747 117),Z7024,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z529,Z4258,Z7576,Z529⟩,⟨Z1316,Z5411,Z1316,Z1316⟩,⟨Z2166,Z6534,Z2166,Z2166⟩,⟨(R u57 Z3015 57),Z7134,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z713,(R (R Z4452 u32 32) u96 96),Z7730,Z713⟩,⟨Z1487,(R (R Z5623 u32 32) u96 96),Z1487,Z1487⟩,⟨(R Z2320 u46 46),Z6758,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3375,Z7230,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3689,Z7360,(R u68 Z164 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1808 103),Z6022,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2611 u122 122),(R Z6916 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u68 Z371 68),Z3876,Z7466,(R u68 Z371 68)⟩,⟨Z1169,(R (R Z5239 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u103 Z2018 103),Z6330,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2787 117),Z7047,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4317 u32 32) u96 96),Z7625,(R u4 Z566 4)⟩,⟨Z1347,Z5448,Z1347,Z1347⟩,⟨Z2208,(R (R Z6614 u46 46) u110 110),Z2208,Z2208⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7161,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4482,(R (R Z7763 u46 46) u110 110),(R (R Z779 u14 14) u32 32)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2411,(R (R Z6789 u46 46) u110 110),Z2411,Z2411⟩,⟨Z3424,Z7251,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,Z7276,(R u65 Z22 65)⟩,⟨Z879,Z4590,(R Z7796 u64 64),Z879⟩,⟨(R (R Z1604 u79 79) u96 96),Z5759,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2463,(R Z6838 u64 64),Z2463,Z2463⟩⟩,⟨⟨(R u65 Z212 65),Z3735,Z7399,(R u65 Z212 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1862 68),Z6114,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2691 u60 60),Z6948,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4086 u79 79),Z7501,(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z5340 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2061 103),Z6414,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2883 u64 64),Z7079,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4416,Z7667,(R u78 Z633 78)⟩,⟨(R Z1393 u123 123),(R Z5555 u120 120),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2247,(R (R Z6692 u46 46) u110 110),Z2247,Z2247⟩,⟨Z3246,Z7188,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3585,Z7294,(R u4 (R u1 Z38 1) 4)⟩,⟨Z922,Z4648,Z7825,Z922⟩,⟨Z1738,Z5821,Z1738,Z1738⟩,⟨Z2500,Z6876,Z2500,Z2500⟩⟩,⟨⟨(R u78 Z269 78),Z3782,Z7423,(R u78 Z269 78)⟩,⟨(R u86 Z1117 86),(R (R Z5025 u79 79) u120 120),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1924,Z6210,Z1924,Z1924⟩,⟨(R u53 Z2732 53),(R Z6991 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z485 78),Z4206,Z7546,(R u78 Z485 78)⟩,⟨Z1293,Z5380,Z1293,Z1293⟩,⟨(R u121 Z2123 121),Z6486,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7112,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4438 u32 32) u96 96),Z7710,(R (R u78 Z700 78) u110 110)⟩,⟨Z1450,(R (R Z5609 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2279,Z6734,Z2279,Z2279⟩,⟨Z3331,Z7205,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3637,Z7330,(R u4 Z146 4)⟩,⟨Z967,Z4688,(R (R (R Z7851 u46 46) u64 64) u110 110),Z967⟩,⟨Z1779,Z5966,Z1779,Z1779⟩,⟨Z2576,Z6904,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z340 4),Z3833,Z7447,(R u4 Z340 4)⟩,⟨Z1137,Z5196,Z1137,Z1137⟩,⟨(R Z1976 u110 110),(R (R Z6278 u46 46) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2751 117),(R Z7030 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z543,(R (R Z4264 u32 32) u96 96),Z7586,Z543⟩,⟨Z1322,(R Z5427 u120 120),Z1322,Z1322⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z6554 u46 46) u110 110),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u124 Z3098 124),Z7142,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z717,(R (R Z4461 u32 32) u96 96),Z7738,Z717⟩,⟨Z1498,(R (R Z5627 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2339,(R Z6763 u64 64),Z2339,Z2339⟩,⟨Z3382,Z7236,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3696,Z7371,(R u68 Z168 68)⟩,⟨(R u68 Z1004 68),(R Z4952 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),Z6038,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2634,(R (R Z6928 u46 46) u110 110),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z378 68),Z3880,Z7474,(R u68 Z378 68)⟩,⟨Z1177,(R (R Z5245 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u103 Z2025 103),(R Z6346 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2807 53),Z7051,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4338,(R Z7632 u64 64),(R u68 Z581 68)⟩,⟨Z1364,Z5494,Z1364,Z1364⟩,⟨Z2216,Z6634,Z2216,Z2216⟩,⟨(R Z3180 u64 64),Z7165,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z783 u32 32),(R Z4500 u120 120),Z7770,(R Z783 u32 32)⟩,⟨Z1566,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1566,Z1566⟩,⟨Z2420,Z6798,Z2420,Z2420⟩,⟨Z3430,Z7255,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3471,Z7263,(R u1 Z8 1)⟩,⟨Z811,Z4558,Z7782,Z811⟩,⟨Z1571,Z5686,Z1571,Z1571⟩,⟨(R u103 Z2432 103),Z6818,(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨(R u68 Z173 68),Z3715,Z7385,(R u68 Z173 68)⟩,⟨(R u68 Z1013 68),(R Z4971 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z6062,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2661 u123 123),Z6934,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R (R Z7479 u46 46) u110 110),(R u1 Z392 1)⟩,⟨Z1182,(R Z5299 u120 120),Z1182,Z1182⟩,⟨Z2030,Z6362,Z2030,Z2030⟩,⟨(R u53 Z2821 53),(R Z7067 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4369 u32 32) u96 96),Z7641,(R u68 Z590 68)⟩,⟨Z1370,(R (R Z5511 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2224,Z6654,Z2224,Z2224⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7171 u64 64),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3548,(R Z7282 u64 64),(R u65 Z27 65)⟩,⟨(R Z890 u22 22),Z4600,Z7805,(R Z890 u22 22)⟩,⟨(R u65 Z1689 65),(R Z5785 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2479 u64 64),Z6854,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z225,Z3750,Z7405,Z225⟩,⟨(R u117 Z1065 117),(R Z4994 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),Z6146,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2706 124),Z6973,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z456,(R Z4098 u79 79),(R Z7511 u64 64),Z456⟩,⟨(R u121 Z1265 121),(R (R Z5346 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,(R (R Z6434 u46 46) u110 110),Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z7087,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4423 u32 32) u96 96),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u78 Z679 78)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5583 u120 120),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2264,(R Z6710 u64 64),Z2264,Z2264⟩,⟨(R Z3260 u123 123),Z7193,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,(R (R Z7303 u46 46) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z940,Z4655,Z7834,Z940⟩,⟨Z1749,(R Z5839 u120 120),Z1749,Z1749⟩,⟨(R Z2506 u110 110),Z6884,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨Z302,Z3792,Z7431,Z302⟩,⟨(R u86 Z1122 86),(R Z5034 u79 79),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z1949 u46 46),Z6226,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2739 117),(R Z7008 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z505,Z4228,(R Z7556 u64 64),Z505⟩,⟨Z1301,Z5401,Z1301,Z1301⟩,⟨Z2136,Z6506,Z2136,Z2136⟩,⟨(R u57 Z2955 57),Z7122,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z706,(R (R Z4443 u32 32) u96 96),Z7721,Z706⟩,⟨Z1472,(R (R Z5615 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u124 Z2285 124),Z6746,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3352,Z7221,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3647,(R Z7342 u64 64),(R u4 Z156 4)⟩,⟨(R u4 Z976 4),Z4732,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1793,Z5986,Z1793,Z1793⟩,⟨Z2598,Z6909,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z351 4),Z3854,(R (R Z7457 u46 46) u110 110),(R u4 Z351 4)⟩,⟨Z1157,(R Z5218 u120 120),Z1157,Z1157⟩,⟨(R u103 Z2009 103),Z6302,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2756 53),(R Z7035 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4288,(R Z7604 u64 64),(R u4 Z554 4)⟩,⟨(R Z1336 u122 122),(R (R Z5436 u32 32) u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2190,Z6582,Z2190,Z2190⟩,⟨(R u124 (R Z3103 u123 123) 124),Z7152,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨Z722,(R (R Z4466 u32 32) u96 96),Z7749,Z722⟩,⟨(R u86 Z1531 86),(R (R Z5633 u32 32) u96 96),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2347,Z6780,Z2347,Z2347⟩,⟨Z3412,Z7242,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,Z7267,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4570,(R (R Z7787 u46 46) u110 110),(R u65 Z840 65)⟩,⟨Z1592,Z5696,Z1592,Z1592⟩,⟨Z2439,(R (R Z6825 u46 46) u110 110),Z2439,Z2439⟩⟩,⟨⟨(R u1 Z180 1),Z3725,(R (R Z7392 u46 46) u110 110),(R u1 Z180 1)⟩,⟨Z1023,(R Z4977 u79 79),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R (R Z6086 u46 46) u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,Z6938,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z415 65),Z3966,(R (R Z7484 u46 46) u110 110),(R u65 Z415 65)⟩,⟨(R Z1205 u22 22),Z5317,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2047,Z6382,Z2047,Z2047⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7071,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z615,Z4374,Z7652,Z615⟩,⟨Z1378,(R (R Z5515 u32 32) u96 96),Z1378,Z1378⟩,⟨(R Z2238 u123 123),(R Z6670 u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3211,Z7179,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3570,(R (R Z7287 u46 46) u110 110),(R u65 Z31 65)⟩,⟨(R u86 Z897 86),Z4620,(R (R Z7813 u46 46) u110 110),(R u86 Z897 86)⟩,⟨(R u65 Z1700 65),(R Z5798 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,Z6861,Z2487,Z2487⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3761,Z7413,(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1105 86),(R Z5001 u79 79),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 Z1905 117),(R Z6166 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2722 53),Z6979,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4118 u79 79),Z7520,(R Z465 u14 14)⟩,⟨(R u121 Z1274 121),(R (R Z5351 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z6450,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2929 57),Z7095,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4431 u32 32) u96 96),Z7695,(R u78 Z684 78)⟩,⟨(R u124 Z1424 124),(R (R Z5591 u32 32) u96 96),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2268 u60 60),Z6722,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3302 124),Z7197,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3613,Z7308,(R u4 (R u1 Z91 1) 4)⟩,⟨Z950,Z4668,(R (R (R Z7839 u46 46) u64 64) u110 110),Z950⟩,⟨Z1760,(R Z5859 u120 120),Z1760,Z1760⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6895,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z310,Z3806,Z7436,Z310⟩,⟨(R u86 Z1126 86),(R Z5040 u79 79),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1962,Z6238,Z1962,Z1962⟩,⟨(R u117 Z2743 117),(R Z7015 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z515,(R Z4239 u120 120),Z7570,Z515⟩,⟨Z1311,Z5406,Z1311,Z1311⟩,⟨(R Z2159 u46 46),(R (R Z6518 u46 46) u110 110),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3012 57),Z7128,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z710,(R (R Z4447 u32 32) u96 96),(R (R Z7727 u46 46) u110 110),Z710⟩,⟨Z1479,(R (R Z5619 u32 32) u96 96),Z1479,Z1479⟩,⟨(R Z2316 u46 46),Z6753,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3359,Z7227,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3674,Z7350,(R u68 Z161 68)⟩,⟨(R u4 Z984 4),(R Z4930 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z1802 103),Z6006,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2607 u122 122),(R (R Z6913 u46 46) u110 110),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u68 Z365 68),Z3873,Z7462,(R u68 Z365 68)⟩,⟨Z1163,(R (R Z5235 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u103 Z2013 103),Z6318,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2784 117),Z7041,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4311,Z7620,(R u4 Z561 4)⟩,⟨(R Z1340 u122 122),(R (R Z5441 u32 32) u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2198,(R Z6600 u64 64),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7158,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z758,Z4476,(R Z7758 u64 64),Z758⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2405,Z6785,Z2405,Z2405⟩,⟨Z3418,(R Z7247 u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z7271 u64 64),(R u1 Z18 1)⟩,⟨Z859,Z4582,(R (R (R Z7793 u46 46) u64 64) u110 110),Z859⟩,⟨(R Z1601 u96 96),Z5755,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2454,Z6833,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z206 65),Z3730,(R Z7396 u64 64),(R u65 Z206 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1857 68),(R Z6100 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2678,Z6943,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4071 u32 32) u79 79) u96 96),(R Z7488 u64 64),(R u65 Z424 65)⟩,⟨(R u86 Z1211 86),Z5326,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u103 Z2057 103),Z6402,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2878,Z7076,Z2878,Z2878⟩⟩,⟨⟨(R Z621 u14 14),Z4386,Z7661,(R Z621 u14 14)⟩,⟨(R Z1390 u123 123),(R (R Z5520 u32 32) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2242,Z6682,Z2242,Z2242⟩,⟨(R Z3235 u64 64),Z7185,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3579,(R Z7291 u64 64),Z35⟩,⟨(R u86 Z908 86),Z4630,Z7820,(R u86 Z908 86)⟩,⟨Z1729,Z5816,Z1729,Z1729⟩,⟨Z2497,(R (R Z6870 u46 46) u110 110),Z2497,Z2497⟩⟩,⟨⟨(R u78 Z263 78),Z3776,(R (R Z7419 u46 46) u110 110),(R u78 Z263 78)⟩,⟨(R u86 Z1113 86),(R (R Z5017 u79 79) u120 120),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6190,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2728 53),(R (R Z6988 u46 46) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z473 78),Z4198,Z7537,(R u78 Z473 78)⟩,⟨(R u121 Z1280 121),Z5362,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z6470,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2942 121),(R (R Z7103 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4435 u32 32) u96 96),(R Z7704 u64 64),(R u78 Z692 78)⟩,⟨(R u124 Z1436 124),(R (R Z5596 u32 32) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2274 124),Z6728,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3323,(R Z7201 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3629,Z7317,(R u68 (R u65 Z117 65) 68)⟩,⟨Z961,Z4676,(R (R (R Z7845 u46 46) u64 64) u110 110),Z961⟩,⟨Z1764,Z5954,Z1764,Z1764⟩,⟨Z2560,(R Z6900 u64 64),Z2560,Z2560⟩⟩,⟨⟨Z334,Z3828,Z7441,Z334⟩,⟨Z1132,(R (R Z5053 u79 79) u120 120),Z1132,Z1132⟩,⟨Z1973,Z6266,Z1973,Z1973⟩,⟨(R u117 Z2748 117),Z7025,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z535,(R (R Z4261 u32 32) u96 96),(R Z7577 u64 64),Z535⟩,⟨Z1317,(R Z5414 u120 120),Z1317,Z1317⟩,⟨Z2171,Z6542,Z2171,Z2171⟩,⟨(R u124 Z3095 124),Z7135,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z714,(R (R (R Z4453 u32 32) u96 96) u120 120),(R Z7731 u64 64),Z714⟩,⟨Z1495,(R (R Z5624 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2321,(R (R Z6760 u46 46) u110 110),Z2321,Z2321⟩,⟨Z3376,Z7232,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3690,(R (R Z7366 u46 46) u110 110),(R u68 Z165 68)⟩,⟨(R u4 Z990 4),(R Z4940 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,(R Z6028 u64 64),Z1815,Z1815⟩,⟨Z2613,Z6917,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z372 68),Z3877,Z7468,(R u68 Z372 68)⟩,⟨Z1172,(R (R Z5240 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u103 Z2021 103),(R (R Z6334 u46 46) u110 110),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7048,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4318 u32 32) u96 96),(R (R Z7627 u46 46) u110 110),(R u68 Z574 68)⟩,⟨Z1349,Z5452,Z1349,Z1349⟩,⟨Z2210,Z6622,Z2210,Z2210⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7162 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z780 u14 14),Z4486,(R (R Z7764 u46 46) u110 110),(R Z780 u14 14)⟩,⟨Z1553,(R (R Z5645 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2413,Z6790,Z2413,Z2413⟩,⟨Z3425,Z7252,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,Z7278,(R u65 Z23 65)⟩,⟨(R Z885 u22 22),Z4592,Z7797,(R Z885 u22 22)⟩,⟨Z1659,(R Z5764 u120 120),Z1659,Z1659⟩,⟨Z2472,Z6842,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z213 65),Z3737,Z7400,(R u65 Z213 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R (R Z4987 u32 32) u79 79) u96 96) u120 120),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1863 68),Z6126,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2692 u60 60),(R (R Z6955 u46 46) u110 110),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4088 u79 79),Z7504,(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5342 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2065 103),Z6418,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2885 u64 64),Z7080,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4419,(R (R Z7674 u46 46) u110 110),(R u78 Z634 78)⟩,⟨Z1394,Z5557,Z1394,Z1394⟩,⟨Z2249,(R (R Z6694 u46 46) u110 110),Z2249,Z2249⟩,⟨Z3247,Z7189,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3586,Z7295,(R u4 (R u1 Z39 1) 4)⟩,⟨Z924,Z4650,(R (R Z7827 u46 46) u110 110),Z924⟩,⟨Z1741,Z5823,Z1741,Z1741⟩,⟨(R Z2501 u110 110),(R (R Z6878 u46 46) u110 110),(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3784,Z7424,(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1118 86),(R Z5028 u79 79),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1937,Z6213,Z1937,Z1937⟩,⟨(R u53 Z2735 53),(R (R Z6997 u46 46) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z490,Z4208,Z7550,Z490⟩,⟨Z1294,Z5381,Z1294,Z1294⟩,⟨(R u121 Z2125 121),(R Z6490 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R (R Z7114 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4439 u32 32) u96 96),Z7712,(R (R u78 Z701 78) u110 110)⟩,⟨Z1464,(R (R Z5610 u32 32) u96 96),Z1464,Z1464⟩,⟨(R u124 Z2280 124),Z6736,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3337,Z7209,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3641,Z7335,(R u4 Z152 4)⟩,⟨Z968,(R Z4694 u120 120),Z968,Z968⟩,⟨(R Z1787 u39 39),Z5970,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2581,Z6905,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z341 4),Z3835,(R (R Z7449 u46 46) u110 110),(R u4 Z341 4)⟩,⟨Z1146,Z5208,Z1146,Z1146⟩,⟨(R u103 Z2004 103),Z6282,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2752 117),(R (R Z7031 u46 46) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z544 u79 79),Z4266,(R Z7587 u64 64),(R Z544 u79 79)⟩,⟨Z1325,(R (R Z5431 u32 32) u96 96),Z1325,Z1325⟩,⟨(R Z2186 u122 122),Z6562,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),Z7143,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨Z718,(R (R Z4462 u32 32) u96 96),Z7739,Z718⟩,⟨Z1499,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1499,Z1499⟩,⟨(R Z2342 u110 110),Z6764,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3384,(R Z7237 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3707,(R (R Z7373 u46 46) u110 110),(R u68 Z169 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z4953 u32 32) u79 79) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z6042,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,Z6930,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z379 68),Z3881,(R (R Z7475 u46 46) u110 110),(R u68 Z379 68)⟩,⟨Z1178,(R (R Z5246 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u103 Z2026 103),(R Z6348 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2808 53),(R Z7052 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4342,Z7634,(R u68 Z583 68)⟩,⟨Z1366,Z5501,Z1366,Z1366⟩,⟨Z2217,(R (R Z6638 u46 46) u110 110),Z2217,Z2217⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7166 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4508,(R (R Z7772 u46 46) u110 110),(R (R Z784 u14 14) u32 32)⟩,⟨Z1567,(R (R Z5652 u32 32) u96 96),Z1567,Z1567⟩,⟨(R Z2426 u39 39),Z6800,(R Z2426 u39 39),(R Z2426 u39 39)⟩,⟨Z3445,Z7257,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3472,(R Z7264 u64 64),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),Z4564,(R (R Z7783 u46 46) u110 110),(R u1 Z814 1)⟩,⟨Z1572,Z5687,Z1572,Z1572⟩,⟨Z2433,Z6820,Z2433,Z2433⟩⟩,⟨⟨(R u68 Z174 68),Z3718,Z7386,(R u68 Z174 68)⟩,⟨(R u68 Z1015 68),(R Z4972 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),Z6074,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2663 u123 123),Z6935,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u1 Z395 1),Z3886,Z7480,(R u1 Z395 1)⟩,⟨Z1189,(R Z5308 u120 120),Z1189,Z1189⟩,⟨Z2042,Z6366,Z2042,Z2042⟩,⟨(R u117 Z2843 117),Z7068,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4370 u32 32) u96 96),Z7646,(R u68 Z592 68)⟩,⟨Z1372,(R (R Z5512 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2228,(R (R Z6658 u46 46) u110 110),Z2228,Z2228⟩,⟨(R Z3206 u122 122),(R Z7172 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,Z7284,(R u65 Z28 65)⟩,⟨(R u86 Z891 86),Z4602,Z7806,(R u86 Z891 86)⟩,⟨(R u65 Z1692 65),Z5788,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6855 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z228,Z3756,(R (R Z7407 u46 46) u110 110),Z228⟩,⟨(R u117 Z1067 117),(R Z4995 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1888 53),Z6150,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u124 Z2707 124),Z6974,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4102 u79 79),Z7514,(R Z461 u14 14)⟩,⟨(R u121 Z1268 121),(R (R Z5347 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z6438,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2922 57),Z7089,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4424 u32 32) u96 96),Z7688,(R u78 Z680 78)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5588 u32 32) u96 96),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2265 u60 60),Z6714,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z3263 u123 123),Z7194,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z7304,Z88⟩,⟨Z941,Z4656,Z7835,Z941⟩,⟨Z1750,(R Z5843 u120 120),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6886,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z303 u39 39),Z3797,Z7432,(R Z303 u39 39)⟩,⟨(R u86 Z1123 86),(R Z5035 u79 79),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z1950 u46 46),(R Z6229 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2740 117),Z7010,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z506,Z4234,(R (R Z7561 u46 46) u110 110),Z506⟩,⟨Z1302,Z5402,Z1302,Z1302⟩,⟨Z2151,Z6510,Z2151,Z2151⟩,⟨(R u57 Z2956 57),(R (R Z7124 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z707,(R (R Z4444 u32 32) u96 96),(R Z7722 u64 64),Z707⟩,⟨Z1473,(R (R Z5616 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u124 Z2287 124),(R Z6747 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3353,(R (R Z7223 u46 46) u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3649,Z7345,(R u4 Z157 4)⟩,⟨(R u4 Z978 4),(R Z4923 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1794,Z5990,Z1794,Z1794⟩,⟨Z2599,Z6910,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z352 4),Z3861,Z7458,(R u4 Z352 4)⟩,⟨Z1158,(R (R Z5222 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u103 Z2010 103),Z6306,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2758 53),(R Z7036 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4291,Z7606,(R u4 Z555 4)⟩,⟨(R Z1337 u122 122),(R (R Z5437 u32 32) u96 96),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2194,Z6590,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7153,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z723,(R (R Z4467 u32 32) u96 96),Z7751,Z723⟩,⟨(R u78 Z1532 78),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2401,Z6781,Z2401,Z2401⟩,⟨Z3413,(R (R Z7244 u46 46) u110 110),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3493,(R (R Z7268 u46 46) u110 110),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z4572,(R Z7790 u64 64),(R u65 Z843 65)⟩,⟨Z1594,(R Z5704 u120 120),Z1594,Z1594⟩,⟨(R u103 Z2441 103),Z6827,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u1 Z181 1),Z3726,(R (R Z7393 u46 46) u110 110),(R u1 Z181 1)⟩,⟨(R u53 Z1036 53),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1851 68),Z6090,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2669,Z6940,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z418 65),(R Z4054 u79 79),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u65 Z418 65)⟩,⟨(R Z1207 u32 32),Z5321,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2050,(R (R Z6386 u46 46) u110 110),Z2050,Z2050⟩,⟨(R u117 Z2847 117),Z7072,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z618,Z4376,(R (R Z7656 u46 46) u110 110),Z618⟩,⟨Z1379,(R (R Z5516 u32 32) u96 96),Z1379,Z1379⟩,⟨(R Z2239 u123 123),(R Z6672 u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3232 u64 64),Z7180,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R (R Z7288 u46 46) u110 110),(R u65 Z32 65)⟩,⟨Z899,Z4622,(R (R (R Z7814 u46 46) u64 64) u110 110),Z899⟩,⟨(R u65 Z1703 65),Z5800,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2488,Z6867,Z2488,Z2488⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3762,Z7415,(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1107 86),(R Z5012 u79 79),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u117 Z1907 117),Z6170,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z6980,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4120 u79 79),(R (R Z7527 u46 46) u110 110),(R Z466 u14 14)⟩,⟨(R u121 Z1276 121),Z5355,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),Z6454,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2939 121),Z7097,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4432 u32 32) u96 96),Z7699,(R u78 Z686 78)⟩,⟨(R u124 Z1429 124),(R (R Z5592 u32 32) u96 96),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2269,Z6723,Z2269,Z2269⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7198 u46 46) u110 110),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3620,Z7312,(R u4 (R u1 Z92 1) 4)⟩,⟨Z954,Z4671,Z7840,Z954⟩,⟨Z1761,Z5862,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6897 u46 46) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u103 Z317 103),Z3823,Z7438,(R u103 Z317 103)⟩,⟨(R u86 Z1127 86),(R Z5041 u79 79),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1963,Z6242,Z1963,Z1963⟩,⟨(R u117 Z2744 117),Z7022,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z517,(R Z4240 u120 120),Z7572,Z517⟩,⟨Z1313,Z5407,Z1313,Z1313⟩,⟨(R Z2161 u46 46),Z6526,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3013 57),Z7132,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z711,(R (R Z4449 u32 32) u96 96),(R (R Z7728 u46 46) u110 110),Z711⟩,⟨Z1481,(R (R Z5620 u32 32) u96 96),Z1481,Z1481⟩,⟨(R Z2318 u46 46),Z6755,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3372,Z7228,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3675,Z7356,(R u68 Z162 68)⟩,⟨(R u4 Z986 4),(R (R Z4933 u79 79) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1803 103),(R (R Z6014 u46 46) u110 110),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2608 u122 122),Z6914,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u68 Z366 68),Z3874,(R (R Z7464 u46 46) u110 110),(R u68 Z366 68)⟩,⟨Z1164,(R (R Z5237 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u103 Z2014 103),Z6322,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2785 117),Z7042,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4312,Z7621,(R u4 Z563 4)⟩,⟨Z1341,(R (R Z5442 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2206,Z6602,Z2206,Z2206⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7159 u46 46) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z765,Z4478,(R (R Z7759 u46 46) u110 110),Z765⟩,⟨(R u86 Z1544 86),(R (R Z5641 u32 32) u96 96),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2407,Z6786,Z2407,Z2407⟩,⟨Z3420,Z7248,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,Z7272,(R u65 Z20 65)⟩,⟨Z864,Z4584,Z7794,Z864⟩,⟨(R (R Z1602 u79 79) u96 96),Z5756,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2459,(R (R Z6835 u46 46) u110 110),Z2459,Z2459⟩⟩,⟨⟨(R u65 Z207 65),Z3732,(R Z7397 u64 64),(R u65 Z207 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z4984 u32 32) u79 79) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),Z6102,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2679,Z6944,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4072 u32 32) u79 79) u96 96),Z7493,(R u65 Z427 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5327 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u103 Z2058 103),Z6406,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2880 u64 64),Z7077,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4396,(R (R Z7663 u46 46) u110 110),(R u78 Z631 78)⟩,⟨(R Z1391 u123 123),Z5542,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2243,(R Z6686 u64 64),Z2243,Z2243⟩,⟨Z3237,Z7186,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3582,(R Z7292 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z914,(R Z4636 u120 120),Z7821,Z914⟩,⟨Z1734,Z5817,Z1734,Z1734⟩,⟨Z2498,Z6872,Z2498,Z2498⟩⟩,⟨⟨(R u86 Z264 86),Z3778,Z7421,(R u86 Z264 86)⟩,⟨(R u86 Z1114 86),(R Z5021 u79 79),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u117 Z1914 117),Z6194,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2729 53),Z6989,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4202 u32 32) u96 96),Z7540,(R u78 Z478 78)⟩,⟨Z1282,Z5373,Z1282,Z1282⟩,⟨(R u121 Z2119 121),Z6474,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2943 121),Z7105,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4436 u32 32) u96 96),Z7706,(R u78 Z695 78)⟩,⟨(R Z1441 u96 96),(R (R Z5597 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u124 Z2276 124),Z6729,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3325,Z7203,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3633,Z7318,(R u68 (R u65 Z118 65) 68)⟩,⟨Z964,(R Z4678 u120 120),(R (R Z7849 u46 46) u110 110),Z964⟩,⟨Z1765,Z5958,Z1765,Z1765⟩,⟨Z2573,Z6901,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z335 4),Z3829,Z7442,(R u4 Z335 4)⟩,⟨Z1134,(R Z5056 u79 79),Z1134,Z1134⟩,⟨(R Z1974 u110 110),Z6270,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2749 117),(R Z7026 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4262 u32 32) u96 96),Z7582,(R Z540 u79 79)⟩,⟨Z1319,Z5417,Z1319,Z1319⟩,⟨Z2177,Z6546,Z2177,Z2177⟩,⟨(R u124 Z3096 124),Z7139,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z715,(R (R (R Z4454 u32 32) u96 96) u120 120),Z7736,Z715⟩,⟨Z1496,(R (R Z5625 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2334,Z6761,Z2334,Z2334⟩,⟨Z3378,(R (R Z7234 u46 46) u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3691,Z7367,(R u68 Z166 68)⟩,⟨(R u68 Z999 68),(R Z4945 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,Z6030,Z1818,Z1818⟩,⟨Z2621,Z6920,Z2621,Z2621⟩⟩,⟨⟨(R u68 Z373 68),Z3878,(R (R Z7470 u46 46) u110 110),(R u68 Z373 68)⟩,⟨Z1175,(R (R Z5241 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u103 Z2023 103),Z6338,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7049 u46 46) u110 110),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4322,(R (R Z7628 u46 46) u110 110),(R u68 Z577 68)⟩,⟨Z1358,Z5464,Z1358,Z1358⟩,⟨Z2212,(R Z6626 u64 64),Z2212,Z2212⟩,⟨Z3158,(R (R Z7163 u46 46) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z4488,(R (R (R Z7765 u46 46) u64 64) u110 110),(R (R Z781 u14 14) u32 32)⟩,⟨Z1564,(R (R Z5646 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2414,Z6791,Z2414,Z2414⟩,⟨Z3427,(R (R Z7253 u46 46) u110 110),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R (R Z7279 u46 46) u110 110),(R u65 Z24 65)⟩,⟨(R Z887 u22 22),Z4594,(R (R Z7799 u46 46) u110 110),(R Z887 u22 22)⟩,⟨(R u1 Z1663 1),(R Z5770 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6846,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3738,Z7401,(R u65 Z214 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1864 68),Z6130,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2694 124),Z6957,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z436,(R Z4092 u79 79),Z7506,Z436⟩,⟨(R u57 Z1244 57),(R (R Z5343 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2067,Z6422,Z2067,Z2067⟩,⟨(R u57 Z2914 57),(R Z7081 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4420,Z7676,(R u78 Z635 78)⟩,⟨Z1396,(R Z5562 u120 120),Z1396,Z1396⟩,⟨Z2253,(R (R (R Z6698 u46 46) u64 64) u110 110),Z2253,Z2253⟩,⟨Z3257,Z7190,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,Z7296,(R u68 (R u65 Z62 65) 68)⟩,⟨Z930,Z4651,(R (R (R Z7829 u46 46) u64 64) u110 110),Z930⟩,⟨Z1743,(R Z5834 u120 120),Z1743,Z1743⟩,⟨(R Z2502 u110 110),(R (R Z6879 u46 46) u110 110),(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z281,Z3786,Z7426,Z281⟩,⟨(R u86 Z1119 86),(R Z5029 u79 79),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z1945 u46 46),Z6214,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2736 53),Z6998,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z493,Z4214,Z7552,Z493⟩,⟨Z1296,Z5383,Z1296,Z1296⟩,⟨(R u121 Z2126 121),Z6494,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2952 57),Z7116,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4440 u32 32) u96 96),Z7718,(R (R u78 Z702 78) u110 110)⟩,⟨Z1469,(R (R Z5611 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2281,Z6740,Z2281,Z2281⟩,⟨Z3339,(R (R Z7211 u46 46) u110 110),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3642,Z7337,(R u4 Z153 4)⟩,⟨Z969,Z4704,Z969,Z969⟩,⟨(R Z1788 u39 39),Z5974,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2582,Z6906,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z345 4),Z3837,Z7450,(R u4 Z345 4)⟩,⟨Z1151,(R (R Z5209 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u103 Z2005 103),Z6286,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2753,(R (R Z7032 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R Z545 u79 79),Z4268,(R (R Z7593 u46 46) u110 110),(R Z545 u79 79)⟩,⟨Z1326,(R (R Z5433 u32 32) u96 96),Z1326,Z1326⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6566 u64 64),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),Z7146,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨Z719,(R (R Z4463 u32 32) u96 96),Z7742,Z719⟩,⟨Z1500,(R (R Z5630 u32 32) u96 96),Z1500,Z1500⟩,⟨(R Z2344 u110 110),(R (R Z6775 u46 46) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3385,Z7238,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3710,Z7375,(R u68 Z170 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),Z6046,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2639,(R Z6931 u64 64),Z2639,Z2639⟩⟩,⟨⟨Z384,Z3882,Z7476,Z384⟩,⟨Z1179,(R Z5254 u120 120),Z1179,Z1179⟩,⟨(R u103 Z2027 103),Z6350,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2810 53),Z7059,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4344,Z7637,(R u68 Z586 68)⟩,⟨Z1367,(R Z5505 u120 120),Z1367,Z1367⟩,⟨Z2219,Z6642,Z2219,Z2219⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7167 u46 46) u110 110),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z797 78),Z4510,Z7773,(R u78 Z797 78)⟩,⟨Z1568,Z5666,Z1568,Z1568⟩,⟨Z2428,(R (R Z6802 u46 46) u110 110),Z2428,Z2428⟩,⟨Z3446,Z7259,Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38268 ok38268)
