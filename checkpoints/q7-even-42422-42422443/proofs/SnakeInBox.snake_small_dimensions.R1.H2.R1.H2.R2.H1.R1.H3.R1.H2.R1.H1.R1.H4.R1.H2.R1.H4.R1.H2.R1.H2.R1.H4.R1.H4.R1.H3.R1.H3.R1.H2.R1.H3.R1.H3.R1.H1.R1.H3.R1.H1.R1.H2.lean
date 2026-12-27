import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s33759 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 7231817313704694988822) (lf 90117)) (node (lf 88859811120685952419553286) (lf 8855401020266358947884) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973352521) (lf 983118) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 1022439172210409508) (lf 2056431) (lf 2056431))) (node (node (lf 1646737) (lf 12080685108) (lf 7010483408616565243930) (lf 1646737)) (node (lf 1433647) (lf 95665565319214) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 138546787385422) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023603) (lf 1130525566220091472) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 983047) (lf 8117540257918819696672) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 139650057355316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 977398781112287384) (lf 126450683117664) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17114783935) (lf 5682272792713718054926) (lf 17114783935) (lf 17114783935))) (node (node (lf 14832377997) (lf 139647037456484) (lf 7969930289725995352120) (lf 14832377997)) (node (lf 69823216705591) (lf 119854821228598) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690051105) (lf 1022418280415428628) (lf 53332690051105) (lf 53332690051105)) (node (lf 3506487) (lf 7969885230639977381902) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1138823) (lf 3539325) (lf 8191075027137100775446) (lf 1138823)) (node (lf 3825606697) (lf 1135001672419835948) (lf 3825606697) (lf 3825606697)) (node (lf 119860392116362) (lf 131955757547606) (lf 119860392116362) (lf 119860392116362)) (node (lf 16175177901) (lf 1022425978875985968) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476885643) (lf 102258474139653) (lf 999883785980313626) (lf 11476885643)) (node (lf 105015105904783) (lf 8855419035764380090414) (lf 105015105904783) (lf 105015105904783)) (node (lf 121510330671253) (lf 9371909876321398472788) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564565) (lf 7674485122781442850828) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822230218758660702340) (lf 138546787237895) (lf 936838887815741476) (lf 7822230218758660702340)) (node (lf 34638441930791) (lf 1035926877187604532) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350171) (lf 138546787582052) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 6493947546356924235790) (lf 3383707) (lf 3383707))) (node (node (lf 6375612431) (lf 810742494550982700) (lf 7674728344649111994430) (lf 6375612431)) (node (lf 12819243169) (lf 116560715481146) (lf 12819243169) (lf 12819243169)) (node (lf 1859779) (lf 1022418280549646358) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 6051252713483388846100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 981879285692973100) (lf 7010555464011580047382) (lf 1220741)) (node (lf 3959775267) (lf 95663954509870) (lf 3959775267) (lf 3959775267)) (node (lf 12396716473473078722576) (lf 17046683744) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718439) (lf 124807320944700) (lf 17114718439) (lf 17114718439))) (node (node (lf 95667109314694) (lf 12483338298) (lf 7010510433512864399392) (lf 95667109314694)) (node (lf 11216124826914795094032) (lf 9372026949020989390894) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110882003) (lf 9298239993616737894484) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798647) (lf 6789122472035066576908) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825475609) (lf 117656804851798) (lf 8191237165519779430438) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 12482723894) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16980353243) (lf 1022413881831981068) (lf 16980353243) (lf 16980353243)) (node (lf 3293461) (lf 7674566188674247294990) (lf 3293461) (lf 3293461))) (node (node (lf 6509830169) (lf 94564711317548) (lf 8117504250012521594950) (lf 6509830169)) (node (lf 1613893) (lf 102262635085882) (lf 1613893) (lf 1613893)) (node (lf 8121098343) (lf 1022421579353014298) (lf 8121098343) (lf 8121098343)) (node (lf 3408215) (lf 7010510426915794632724) (lf 3408215) (lf 3408215)))) (node (node (node (lf 335889) (lf 11678048302) (lf 7969849206241004863510) (lf 335889)) (node (lf 33538124849165) (lf 116559910174766) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698586323) (lf 981901273039798350) (lf 14698586323) (lf 14698586323)) (node (lf 958515) (lf 1022425980218163268) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 14362402902) (lf 972865486348320800) (lf 10805715085)) (node (lf 3557187603) (lf 7822257255745224917044) (lf 3557187603) (lf 3557187603)) (node (lf 9076798001593970114710) (lf 9298239994716249522262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 7231952416195958210572) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 6711672839) (lf 8117423173124600873008) (lf 12550627475)) (node (lf 1126004372998078634) (lf 17046683702) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6376087639) (lf 1022408384407977998) (lf 6376087639) (lf 6376087639)) (node (lf 3309863) (lf 7010591488410552565774) (lf 3309863) (lf 3309863))) (node (node (lf 88253503491431971867082756) (lf 131952938975276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768226848774) (lf 1144016568389992506) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893003) (lf 1022425977802244128) (lf 893003) (lf 893003)) (node (lf 3490145) (lf 990873288056471572) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286727) (lf 3375481) (lf 8117261029244364079126) (lf 286727)) (node (lf 8486285992611741450374) (lf 9298140892434703007788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 119860995244116) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 1022421580158320678) (lf 1859755) (lf 1859755))) (node (node (lf 7379454317793767374980) (lf 981883683739484212) (lf 8191075029336124031002) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 8043735274921919152174) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974726248130400518164) (lf 138546787418190) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1859795) (lf 999917871176597592) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 16912449543) (lf 7010510435711887654948) (lf 1220629)) (node (lf 101716973740181) (lf 954862083492184116) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311240331416) (lf 1080990361923141728) (lf 119311240331416) (lf 119311240331416)) (node (lf 9408965512754617893054) (lf 6493929531958414721038) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 120957017735316) (lf 1144040758115811430) (lf 8191345261806441168952) (lf 120957017735316)) (node (lf 4228309039) (lf 138546787385398) (lf 4228309039) (lf 4228309039)) (node (lf 53332555800657) (lf 1022425976996937748) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309881) (lf 8117504219226196017166) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204363) (lf 3441023) (lf 8191093041535610290198) (lf 1204363)) (node (lf 11879653543) (lf 98967723868206) (lf 11879653543) (lf 11879653543)) (node (lf 52232104501263) (lf 14630518874) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211047) (lf 1022439173015715888) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887652990688889487364) (lf 116557158711350) (lf 7674737332057157451802) (lf 9887652990688889487364)) (node (lf 8781505959783715651750) (lf 1035923578652721198) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9002984002601856041108) (lf 116554944217172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549813) (lf 7231790286609372577804) (lf 16980549813) (lf 16980549813))) (node (node (lf 83573018345606) (lf 116557158842452) (lf 7674701308757696561188) (lf 83573018345606)) (node (lf 93696104730989123407855654) (lf 1035926877187637300) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 1135033558257041510) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 7231817309306648477710) (lf 3260681) (lf 3260681))) (node (node (lf 6375563287) (lf 7822230229749414133804) (lf 8117504245614475083838) (lf 6375563287)) (node (lf 1515697) (lf 12483067962) (lf 1515697) (lf 1515697)) (node (lf 1892455) (lf 1022431474689376278) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 720657308266528788) (lf 3293509) (lf 3293509)))) (node (node (node (lf 122887) (lf 94566926286892) (lf 8191147084731138834454) (lf 122887)) (node (lf 12550774955) (lf 1135002771930923054) (lf 12550774955) (lf 12550774955)) (node (lf 16107839632) (lf 16912449636) (lf 16107839632) (lf 16107839632)) (node (lf 62129722499121) (lf 124809065988156) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3288473615) (lf 102263507648570) (lf 6789194540624220913696) (lf 3288473615)) (node (lf 11879702697) (lf 837768490630168628) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415303) (lf 981902372954128470) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 6789140486433576091660) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780631) (lf 119853479051269) (lf 8191345251910836518950) (lf 10805780631)) (node (lf 1531963) (lf 1135009369000722486) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 1022424876948422668) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408159) (lf 7305658328797149446158) (lf 3408159) (lf 3408159))) (node (node (lf 1319057) (lf 102266124582956) (lf 8191327260602071187536) (lf 1319057)) (node (lf 97926681115941660810297348) (lf 8855392020763685584954) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121016361) (lf 1130517866014703642) (lf 8121016361) (lf 8121016361)) (node (lf 3277145) (lf 7231916391796985692180) (lf 3277145) (lf 3277145)))) (node (node (node (lf 598057) (lf 95666572099630) (lf 8191237156723686408214) (lf 598057)) (node (lf 97318390292621) (lf 11677761582) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 981902372551442510) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 1022439174357893188) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 1106016) (lf 7969849211738563002400) (lf 14027202705)) (node (lf 12550840499) (lf 8855274923874838855732) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 1080983764853325914) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020088513050675216444) (lf 999876089398919180) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698373275) (lf 126452897726560) (lf 8191327243009885143088) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 126450682937398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 1022421578547707918) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457327) (lf 936826793187835918) (lf 3457327) (lf 3457327))) (node (node (lf 99517413499043) (lf 981879282807193644) (lf 99517413499043) (lf 99517413499043)) (node (lf 963880284776317062) (lf 9298239979323086733370) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909387) (lf 1130524463487221792) (lf 909387) (lf 909387)) (node (lf 3309929) (lf 7674728321559367811092) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548875) (lf 3187075) (lf 6493974572352735019030) (lf 548875)) (node (lf 1384489) (lf 1135001672419639340) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 131955623329876) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 972868785621631014) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812062219) (lf 98965107015732) (lf 7010555466210603302938) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 954858786567913518) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510330785989) (lf 138546787582030) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 1130525567025397852) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 119855827861582) (lf 8191147092427720228900) (lf 10182981059645083369476)) (node (lf 828761849185206420) (lf 9298113875234985246772) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 51133398278171) (lf 1144046255204073568) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072817) (lf 7231799294908138962958) (lf 2072817) (lf 2072817))) (node (node (lf 2214813719) (lf 1144046255808168048) (lf 936856480001851452) (lf 2214813719)) (node (lf 12819325103) (lf 8053882934) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738600517712) (lf 1022438071625023508) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473723) (lf 5903633724897170210836) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 810742494416699399) (lf 7231871356900223533078) (lf 1597587)) (node (lf 12416589993) (lf 8855247898978539700270) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 14630715482) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 882806688678707256) (lf 8523735143) (lf 8523735143))) (node (node (lf 11611021453) (lf 8926298166) (lf 6125057710773940551712) (lf 11611021453)) (node (lf 8781505959233624260750) (lf 1080959575597547566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232775721031) (lf 1144030862041153620) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 6493929530858903093260) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 1135023663390621780) (lf 8117360117232259432486) (lf 1253401)) (node (lf 31339772813353) (lf 8855473082258443518004) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956382669815962) (lf 124805308178464) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 8117261024846317568014) (lf 3244301) (lf 3244301))) (node (node (lf 4228046863) (lf 810742497637990444) (lf 8191345265104976052286) (lf 4228046863)) (node (lf 1597507) (lf 138550948364346) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846534) (lf 1022438071759241238) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342663) (lf 7969714097152671875092) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1171591) (lf 94566926450732) (lf 7969822184643240591382) (lf 1171591)) (node (lf 11745452171) (lf 8043618181331607306286) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 138553901154406) (lf 5839167571) (lf 5839167571)) (node (lf 16175194289) (lf 1022424880303865918) (lf 16175194289) (lf 16175194289))) (node (node (lf 5435957261) (lf 1080966174076698682) (lf 8191147090228696973344) (lf 5435957261)) (node (lf 16174686381) (lf 98962489393204) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068487) (lf 117654455844950) (lf 135804653068487) (lf 135804653068487)) (node (lf 1024123) (lf 8191093036038052151308) (lf 1024123) (lf 1024123))) (node (node (lf 12416393365) (lf 1080983766396960858) (lf 7674674293757002055728) (lf 12416393365)) (node (lf 94905178124558541550665754) (lf 14362001462) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001999) (lf 1022438071088152588) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277089) (lf 8191102044336818536462) (lf 3277089) (lf 3277089))) (node (node (lf 11476967587) (lf 837764096744439852) (lf 11476967587) (lf 11476967587)) (node (lf 954873085387358340) (lf 981886979791339578) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121000009) (lf 1130525562596212762) (lf 8121000009) (lf 8121000009)) (node (lf 3440987) (lf 8191147083631627206676) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384583) (lf 1135002771930857479) (lf 7969930271034297679894) (lf 1384583)) (node (lf 130304007577741) (lf 138550143057966) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1144031961552699470) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 1022438074980466758) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 1106020) (lf 7674728328156437577760) (lf 1812111379)) (node (lf 12550824083) (lf 116560312827956) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 1035947767908565082) (lf 66526426865737) (lf 66526426865737)) (node (lf 2089087) (lf 8191345237617185357836) (lf 2089087) (lf 2089087))) (node (node (lf 10805797013) (lf 8926462048) (lf 990893079265771576) (lf 10805797013)) (node (lf 68723570810925) (lf 116554675683382) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612375) (lf 1022435872199081998) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244337) (lf 7674701296663068655630) (lf 3244337) (lf 3244337))) (node (node (lf 810740302977712260) (lf 1135001672419491884) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1646665) (lf 9372080998813587701818) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 1022413883442593828) (lf 614443) (lf 614443)) (node (lf 3457387) (lf 8191291198819703324692) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 7231844335302459260950) (lf 1138821)) (node (lf 335911) (lf 8855473077860397006892) (lf 335911) (lf 335911)) (node (lf 6107521091) (lf 119861129461846) (lf 6107521091) (lf 6107521091)) (node (lf 7584194605) (lf 1022418282294476848) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624254603) (lf 1144013269854748677) (lf 7674674281662374150170) (lf 13624254603)) (node (lf 97318524477583) (lf 9298122879135705120814) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704738771141) (lf 963886875201421396) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131061) (lf 6124958620587021942796) (lf 8121131061) (lf 8121131061))) (node (node (lf 117110136283283) (lf 126452897726542) (lf 7674674287159932289060) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 981883681256456244) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584816600607743361050) (lf 1135033558256894052) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326211) (lf 8117243010447808053262) (lf 3326211) (lf 3326211))) (node (node (lf 2214780943) (lf 1144052852743716988) (lf 999913472794427452) (lf 2214780943)) (node (lf 139650796044462) (lf 1135039055815114806) (lf 139650796044462) (lf 139650796044462)) (node (lf 827491) (lf 1022405086409916438) (lf 827491) (lf 827491)) (node (lf 3244349) (lf 7674521155976508391444) (lf 3244349) (lf 3244349)))) (node (node (node (lf 172037) (lf 11543814188) (lf 8117315072439892623382) (lf 172037)) (node (lf 3959791659) (lf 837765192095285294) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192777) (lf 15435874400) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449731119) (lf 1130517868027969592) (lf 7449731119) (lf 7449731119))) (node (node (lf 96216999387275) (lf 8053506055) (lf 7231862355198526914592) (lf 96216999387275)) (node (lf 62125695688721) (lf 8855473078959908634670) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038939215151174) (lf 1135023662652227668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 6493947545257412608012) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 117656804687958) (lf 7674701309857208188966) (lf 5972893719)) (node (lf 66524279119913) (lf 1080962874669400116) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605909) (lf 1022401787203895308) (lf 68725718605909) (lf 68725718605909)) (node (lf 3178773) (lf 6789122473134578204686) (lf 3178773) (lf 3178773))) (node (node (lf 10551960982613844508694) (lf 9371756731943835041836) (lf 8191291225207982391364) (lf 10551960982613844508694)) (node (lf 13624729795) (lf 981886979388588090) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 1022407285701640218) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260753) (lf 7674584206371291693076) (lf 3260753) (lf 3260753)))) (node (node (node (lf 139271) (lf 95666437537838) (lf 936831191234347030) (lf 139271)) (node (lf 1417261) (lf 837765196256067630) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 139654083887216) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919390896) (lf 1022435875420307518) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9731956877) (lf 14227767301) (lf 7969822190140798730272) (lf 9731956877)) (node (lf 1466419) (lf 1135006070465806388) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 1035945568885309526) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 6789194529629104635916) (lf 2072827) (lf 2072827))) (node (node (lf 14564139161) (lf 1135026961925505114) (lf 936845484885508144) (lf 14564139161)) (node (lf 105015911276715) (lf 15435874358) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338127) (lf 1022399588314824718) (lf 6510338127) (lf 6510338127)) (node (lf 3260709) (lf 7969786151448175050766) (lf 3260709) (lf 3260709))) (node (node (lf 12013887651) (lf 117659287601196) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 9298140900131284402234) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160192310947151912) (lf 1022418281220735008) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3318163) (lf 7969822183543728963604) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384581) (lf 98965106638900) (lf 8191345243114743496726) (lf 1384581)) (node (lf 8707655931444491223180) (lf 95663954706478) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51133264076869) (lf 119854821228622) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007219) (lf 1130522267685158992) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 16107044871) (lf 8191246169420499304480) (lf 10403094675)) (node (lf 33538930286629) (lf 12080414772) (lf 33538930286629) (lf 33538930286629)) (node (lf 103972048137830297449857048) (lf 9298239996915272777818) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14093884496544365527102) (lf 666610814203101198) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14832328853) (lf 131950321729636) (lf 8191210153817619808312) (lf 14832328853)) (node (lf 1423205656064065580) (lf 117655797940278) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 17047478490) (lf 1022405086275698708) (lf 17047478490) (lf 17047478490)) (node (lf 3359031) (lf 7305793436785970806798) (lf 3359031) (lf 3359031))) (node (node (lf 56628540203047) (lf 8855392013067104190508) (lf 56628540203047) (lf 56628540203047)) (node (lf 598087) (lf 786510) (lf 598087) (lf 598087)) (node (lf 2056429) (lf 1022425978070679588) (lf 2056429) (lf 2056429)) (node (lf 3441009) (lf 6493947550754970746902) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 7305604289999667413014) (lf 155653)) (node (lf 127005338443943) (lf 963864886311043116) (lf 127005338443943) (lf 127005338443943)) (node (lf 663625) (lf 16912449614) (lf 663625) (lf 663625)) (node (lf 1958091) (lf 1022413883576811558) (lf 1958091) (lf 1958091))) (node (node (lf 1384601) (lf 12080701492) (lf 7231844337501482516506) (lf 1384601)) (node (lf 34637904994343) (lf 1135002771931119662) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762089264516544363790356) (lf 139646433230926) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056419) (lf 990910671921840216) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 1106040) (lf 8191327234213792120864) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 963869282075787316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311374647448) (lf 131948912345184) (lf 119311374647448) (lf 119311374647448)) (node (lf 17114718431) (lf 5903633721598635327502) (lf 17114718431) (lf 17114718431))) (node (node (lf 14832279693) (lf 1080990363466727526) (lf 8191291218610912624696) (lf 14832279693)) (node (lf 4228341807) (lf 6711672886) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018385) (lf 124804502355988) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211577) (lf 8117459183229922230286) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204359) (lf 3359103) (lf 6789140491931134230550) (lf 1204359)) (node (lf 401449) (lf 9372080991117006307372) (lf 401449) (lf 401449)) (node (lf 52232238784583) (lf 14362280022) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484269) (lf 1022431476434206768) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624369291) (lf 1089590) (lf 7674701303260138422298) (lf 13624369291)) (node (lf 105015105872015) (lf 981880384332185646) (lf 105015105872015) (lf 105015105872015)) (node (lf 9003002018649834406084) (lf 981901273442500692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852564533) (lf 5903624713299868942348) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 138547525812302) (lf 972867685371576356) (lf 1237015)) (node (lf 34638441930775) (lf 1080962874132398132) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733373595) (lf 139646433427556) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 6789095451536813932558) (lf 3178761) (lf 3178761))) (node (node (lf 6375858209) (lf 6862999537914772619308) (lf 7674737351848366751806) (lf 6375858209)) (node (lf 1564849) (lf 117660227125306) (lf 1564849) (lf 1564849)) (node (lf 1859747) (lf 124804636573718) (lf 1859747) (lf 1859747)) (node (lf 3195205) (lf 6125039689778361270292) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1351813) (lf 94566926254124) (lf 7674638250666331865110) (lf 1351813)) (node (lf 3959775243) (lf 95664222945326) (lf 3959775243) (lf 3959775243)) (node (lf 16107839688) (lf 15435874404) (lf 16107839688) (lf 16107839688)) (node (lf 16040911023) (lf 124807723647036) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 12483354682) (lf 7305658338692754096160) (lf 1187857)) (node (lf 11216124826914660876304) (lf 1135002771931463726) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110881991) (lf 9372026969911710318676) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 7231844329804901122060) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972959257) (lf 1144031962157006934) (lf 8191291208715307974694) (lf 5972959257)) (node (lf 12416622761) (lf 102259816349750) (lf 12416622761) (lf 12416622761)) (node (lf 16980353237) (lf 1022418279878557708) (lf 16980353237) (lf 16980353237)) (node (lf 3326229) (lf 8117288046444081840142) (lf 3326229) (lf 3326229))) (node (node (lf 6509830161) (lf 1035922479140749356) (lf 8191327255104513048646) (lf 6509830161)) (node (lf 55531042054213) (lf 1135009369000886330) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584145481) (lf 1022424877887946778) (lf 7584145481) (lf 7584145481)) (node (lf 3424599) (lf 7674593213570546450452) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598033) (lf 954858787440328750) (lf 8117423158830949711894) (lf 598033)) (node (lf 90673421238059478307651620) (lf 117659421818926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295916739) (lf 1035944469373550670) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 1022431477776384068) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 14630821978) (lf 990879885126238240) (lf 11879456909)) (node (lf 3959873587) (lf 7896044232040197341236) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 1144031961552978006) (lf 1777753) (lf 1777753)) (node (lf 68726792364093) (lf 7674674273965792755724) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 9060515936) (lf 7969930285327948841008) (lf 14698111123)) (node (lf 1126004372998078618) (lf 116553870327862) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451407) (lf 1022413881966198798) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326247) (lf 7674674275065304383502) (lf 3326247) (lf 3326247))) (node (node (lf 88255274414891845003001860) (lf 11543707692) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118210990497987) (lf 1080966172667314234) (lf 118210990497987) (lf 118210990497987)) (node (lf 892971) (lf 1022431475360464928) (lf 892971) (lf 892971)) (node (lf 3514795) (lf 999880487445430292) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548871) (lf 3408249) (lf 8191048005539336503318) (lf 548871)) (node (lf 1035920284480454790) (lf 94564711661612) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270279) (lf 14227865684) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 1022424878693253158) (lf 2056395) (lf 2056395))) (node (node (lf 1138699) (lf 98964972765236) (lf 6494001596149522546714) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 954858784957300782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510599237843) (lf 1080990361923141710) (lf 121510599237843) (lf 121510599237843)) (node (lf 1859763) (lf 1022439175700070488) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 16912539772) (lf 6789194542823244169252) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 954862083760619572) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 1135033558256894048) (lf 1794139) (lf 1794139)) (node (lf 17114833137) (lf 6789077437138304417806) (lf 17114833137) (lf 17114833137))) (node (node (lf 120957017735308) (lf 1144040758250029158) (lf 936853181466918972) (lf 120957017735308)) (node (lf 69823216672815) (lf 139646433230902) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332555800609) (lf 1022431474555158548) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359035) (lf 8191291195521168441358) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3473791) (lf 6494001593950499291158) (lf 1335435)) (node (lf 12416524455) (lf 7822230230848925761582) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465358) (lf 14630551642) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523751535) (lf 1130525564072607792) (lf 8523751535) (lf 8523751535))) (node (node (lf 1206973497100812292) (lf 8926265398) (lf 7969930273233320935450) (lf 1206973497100812292)) (node (lf 8781442908838841073806) (lf 1135002771931267118) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9003002017000365523092) (lf 1035944469373648980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443416757) (lf 7674512144379207122956) (lf 16443416757) (lf 16443416757))) (node (node (lf 963853893275631750) (lf 1080980467727859796) (lf 7674728330355460833316) (lf 963853893275631750)) (node (lf 93696104730989123407855638) (lf 1080962874132430900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 1144040757646000230) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 7305604285601620901902) (lf 3293449) (lf 3293449))) (node (node (lf 4228079631) (lf 7896017206044386557996) (lf 8191291221909447508030) (lf 4228079631)) (node (lf 1515681) (lf 126456320278586) (lf 1515681) (lf 1515681)) (node (lf 6912794663) (lf 1130517865746268182) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 7010483405318030360596) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 1035922479140667399) (lf 828744798835245078) (lf 188423)) (node (lf 11611234443) (lf 1144009971319881774) (lf 11611234443) (lf 11611234443)) (node (lf 131955422724240) (lf 17046683748) (lf 131955422724240) (lf 131955422724240)) (node (lf 7583965233) (lf 124809334456380) (lf 7583965233) (lf 7583965233))) (node (node (lf 5435957263) (lf 102261292744709) (lf 7010555469509138186272) (lf 5435957263)) (node (lf 16174686383) (lf 12080037940) (lf 16174686383) (lf 16174686383)) (node (lf 119311441649815) (lf 8855419057754612645974) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131065) (lf 7010501415318493364236) (lf 8121131065) (lf 8121131065))) (node (node (lf 12416393367) (lf 119853479051271) (lf 828759092486406192) (lf 12416393367)) (node (lf 34638710399003) (lf 1144016568389681206) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690034767) (lf 1022425976460066828) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490079) (lf 7674593210272011567118) (lf 3490079) (lf 3490079))) (node (node (lf 1335331) (lf 837764093925867564) (lf 8191345275000580702288) (lf 1335331)) (node (lf 11953940565910847266820) (lf 954865383637680186) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 8121098341) (lf 1022435873004388378) (lf 8121098341) (lf 8121098341)) (node (lf 3342681) (lf 7674638249566820237332) (lf 3342681) (lf 3342681)))) (node (node (node (lf 79791760605869320014184452) (lf 95666437914670) (lf 7674737329858134196246) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 126455514972206) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 117654187327566) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 1130525565414785092) (lf 811059) (lf 811059))) (node (node (lf 7674638256168252850316) (lf 819205) (lf 8117423164328507850784) (lf 7674638256168252850316)) (node (lf 12148170915) (lf 9297996781644673400884) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332425) (lf 119854821277786) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050138345532) (lf 7674728317161321299980) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 120409073868947) (lf 131950321729632) (lf 8191345257408394657840) (lf 120409073868947)) (node (lf 33539064504365) (lf 131948912164918) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376054863) (lf 1022424877082640398) (lf 6376054863) (lf 6376054863)) (node (lf 3506479) (lf 990869989521588238) (lf 3506479) (lf 3506479))) (node (node (lf 99517413531813) (lf 94564443078700) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035937878814244998) (lf 9372026955618059157562) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909355) (lf 1022439171941974048) (lf 909355) (lf 909355)) (node (lf 3342697) (lf 7674737328758622568468) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 6789122477532624715798) (lf 286739)) (node (lf 2751782949) (lf 1144008871808598060) (lf 2751782949) (lf 2751782949)) (node (lf 972891882211819716) (lf 14228062292) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941613) (lf 1022435873809694758) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 1080962875541815348) (lf 7674638252865355120666) (lf 9597722763)) (node (lf 97318524510375) (lf 9298113871936450363438) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510599237829) (lf 139646433427534) (lf 121510599237829) (lf 121510599237829)) (node (lf 8389599349) (lf 5460875833932270125068) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182981059645284720644) (lf 9060483150) (lf 828752495416639524) (lf 10182981059645284720644)) (node (lf 1098979476296319140) (lf 9371900851529957670964) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 104576584825608357357961290) (lf 139646433427552) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17047716080) (lf 7305586271203111387150) (lf 17047716080) (lf 17047716080))) (node (node (lf 2214813711) (lf 138547391594616) (lf 936857579513495612) (lf 2214813711)) (node (lf 17114325179) (lf 139646433263670) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600517664) (lf 1022439171136667668) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506491) (lf 6493929535256949604372) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 94566925910060) (lf 7305658333195195957270) (lf 1597603)) (node (lf 828759099802173604) (lf 810743598491795502) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 53331750412361) (lf 138553095848026) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927727) (lf 1022424879901212728) (lf 7449927727) (lf 7449927727))) (node (node (lf 774698310208405636) (lf 6711328775) (lf 6493992592248802672672) (lf 774698310208405636)) (node (lf 1450033) (lf 95665565499438) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 1035944469373681748) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 7010438364923710062604) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 1144030862511161428) (lf 7674674288259443916838) (lf 1677910037)) (node (lf 66524279136309) (lf 1035926878395613236) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 1022395190134030348) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 8191048001141289992206) (lf 3260685) (lf 3260685))) (node (node (lf 6375530511) (lf 8486313016404165951532) (lf 7674737355146901635140) (lf 6375530511)) (node (lf 4765294659) (lf 139650460008506) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 1022439171270885398) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457359) (lf 8191075026037589147668) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1237127) (lf 94566053412871) (lf 8117396137233185439766) (lf 1237127)) (node (lf 12550758563) (lf 837765194645454894) (lf 12550758563) (lf 12550758563)) (node (lf 6107603027) (lf 139653412798566) (lf 6107603027) (lf 6107603027)) (node (lf 16175177937) (lf 1022431477373730878) (lf 16175177937) (lf 16175177937))) (node (node (lf 3288604689) (lf 102263507845178) (lf 828750296393383968) (lf 3288604689)) (node (lf 16174686377) (lf 98962757828660) (lf 16174686377) (lf 16174686377)) (node (lf 122609976533143) (lf 1080981565830070358) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040507) (lf 6494001588452941152268) (lf 1040507) (lf 1040507))) (node (node (lf 14563877013) (lf 119854821228549) (lf 7969822198936891752496) (lf 14563877013)) (node (lf 94905178124558541550600218) (lf 14630469686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701911) (lf 1022439170599796748) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178789) (lf 7010555459613533536270) (lf 3178789) (lf 3178789))) (node (node (lf 12013838499) (lf 9371783753541599313964) (lf 12013838499) (lf 12013838499)) (node (lf 116561454579844) (lf 981886980059775034) (lf 116561454579844) (lf 116561454579844)) (node (lf 8120999977) (lf 1022407286104293408) (lf 8120999977) (lf 8120999977)) (node (lf 3473755) (lf 7010591491709087449108) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646727) (lf 1144009971790233646) (lf 8191291199919214952470) (lf 1646727)) (node (lf 130303739076749) (lf 139649654702126) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369477) (lf 119853210615886) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056437) (lf 1022439174492110918) (lf 2056437) (lf 2056437))) (node (node (lf 3422724115) (lf 15435874309) (lf 7674737335355692335136) (lf 3422724115)) (node (lf 837768498751226002) (lf 117659824472116) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769417) (lf 1080983764853358682) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529118) (lf 5534689832924518449166) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805797005) (lf 138546787385349) (lf 999900278654730296) (lf 10805797005)) (node (lf 1423171021246464044) (lf 1080980466318344246) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 139652943790294) (lf 1022438071222370318) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260721) (lf 7969849201842958352398) (lf 3260721) (lf 3260721))) (node (node (lf 810742502000967812) (lf 7896161321232462676012) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4899528773) (lf 14227767374) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 1022418281489170468) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539307) (lf 8191327227616722354196) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 7674566193072293806102) (lf 1204357)) (node (lf 3288670245) (lf 1035922480349102124) (lf 3288670245) (lf 3288670245)) (node (lf 6107521035) (lf 14362083414) (lf 6107521035) (lf 6107521035)) (node (lf 8389501029) (lf 124806381404208) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403045515) (lf 1144013270325116980) (lf 8191183115727181119514) (lf 10403045515)) (node (lf 105015240155279) (lf 981880382721572910) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311307415701) (lf 8486466160781729382484) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566565) (lf 6493893502061884063756) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147957909) (lf 131950455947342) (lf 7969822192339821985828) (lf 12147957909)) (node (lf 1098979476296204436) (lf 981883681524891700) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 104576584825607806998102042) (lf 1144040757645852772) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3416479) (lf 8191029986742780477454) (lf 3416479) (lf 3416479))) (node (node (lf 4228128791) (lf 783720896786710572) (lf 990910671452045372) (lf 4228128791)) (node (lf 12819308721) (lf 138546787582006) (lf 12819308721) (lf 12819308721)) (node (lf 843875) (lf 1022407285433204758) (lf 843875) (lf 843875)) (node (lf 3277117) (lf 8191029990041315360788) (lf 3277117) (lf 3277117)))) (node (node (node (lf 303109) (lf 11543830572) (lf 8191102048734865047574) (lf 303109)) (node (lf 3154468899) (lf 11677384750) (lf 3154468899) (lf 3154468899)) (node (lf 62128917192721) (lf 16107044960) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 1022435875017654328) (lf 16175194343) (lf 16175194343))) (node (node (lf 783705509597364358) (lf 138546787041285) (lf 7674584212968361459744) (lf 783705509597364358)) (node (lf 62125695672337) (lf 9298194936729743179822) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151126) (lf 1035944470581657684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 6051252709085342334988) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797333) (lf 1035945571099918422) (lf 8117423167627042734118) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 1135006070466347060) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725987057749) (lf 1022405085738827788) (lf 68725987057749) (lf 68725987057749)) (node (lf 3195157) (lf 720654009731645454) (lf 3195157) (lf 3195157))) (node (node (lf 10551960982613844508686) (lf 837764092583657516) (lf 8191327254005001420868) (lf 10551960982613844508686)) (node (lf 14161600707) (lf 102261024473146) (lf 14161600707) (lf 14161600707)) (node (lf 7584145509) (lf 1022408385213284378) (lf 7584145509) (lf 7584145509)) (node (lf 3342673) (lf 7969732111551181389844) (lf 3342673) (lf 3342673)))) (node (node (node (lf 204807) (lf 95666571755566) (lf 999881586957058070) (lf 204807)) (node (lf 33538393350181) (lf 9297996778346138517550) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107586627) (lf 16912449656) (lf 6107586627) (lf 6107586627)) (node (lf 974965) (lf 990896378270679102) (lf 974965) (lf 974965))) (node (node (lf 10805715087) (lf 14228168788) (lf 8191183119025716002848) (lf 10805715087)) (node (lf 3691421747) (lf 1144013269854765108) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 1135024762163855446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089211) (lf 7010555458514021908492) (lf 2089211) (lf 2089211))) (node (node (lf 7969822190145161576596) (lf 1144034161046044762) (lf 990888681219260464) (lf 7969822190145161576596)) (node (lf 105015911276699) (lf 16107044918) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523620447) (lf 1022401787338113038) (lf 8523620447) (lf 8523620447)) (node (lf 3309861) (lf 8117360104038119899150) (lf 3309861) (lf 3309861))) (node (node (lf 8338730055520019054755) (lf 119858310889516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 102261293056058) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196226605524254760) (lf 124805307662368) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3375457) (lf 8117396136133673811988) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1646725) (lf 837768490630152197) (lf 6493974574551758274586) (lf 1646725)) (node (lf 1062946280693907596) (lf 95664223141934) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51133264076821) (lf 1135026961187029070) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056439) (lf 1022438075651555408) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 16107233392) (lf 7969930276531855818784) (lf 14161191059)) (node (lf 33538930286613) (lf 131953475846196) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441764553) (lf 1135026961187274842) (lf 119311441764553) (lf 119311441764553)) (node (lf 115457101795695841518534718) (lf 7010429358823966933006) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14832328845) (lf 131950455947364) (lf 7969876246530466807864) (lf 14832328845)) (node (lf 1564735) (lf 119853210615862) (lf 1564735) (lf 1564735)) (node (lf 17047478486) (lf 1022407285298987028) (lf 17047478486) (lf 17047478486)) (node (lf 3408183) (lf 7674728318260832927758) (lf 3408183) (lf 3408183))) (node (node (lf 88858040197222780681601030) (lf 954857687056285740) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416069) (lf 819278) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 1022431475628900388) (lf 1941707) (lf 1941707)) (node (lf 3457393) (lf 6789095455934860443670) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90119) (lf 3506547) (lf 7674539171474529533974) (lf 90119)) (node (lf 127005338427555) (lf 981879283209945132) (lf 127005338427555) (lf 127005338427555)) (node (lf 729161) (lf 17046683726) (lf 729161) (lf 729161)) (node (lf 1958059) (lf 1022418281623388198) (lf 1958059) (lf 1958059))) (node (node (lf 1646745) (lf 98964972617780) (lf 7674566195271317061658) (lf 1646745)) (node (lf 26941189316623) (lf 1144009971320078382) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632852) (lf 126450683117646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056403) (lf 1022438076188426328) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 16912449541) (lf 8191345248612301635616) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 981883680853704756) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 977398781112287384) (lf 138546787418208) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17114718399) (lf 6051207674188580175886) (lf 17114718399) (lf 17114718399))) (node (node (lf 87971266199692) (lf 126452763656294) (lf 8117540271112959230008) (lf 87971266199692)) (node (lf 69823216705583) (lf 126450683084854) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018337) (lf 1022421578950361108) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227961) (lf 8191246159524894654478) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335431) (lf 3383707) (lf 738672806287671318) (lf 1335431)) (node (lf 466985) (lf 810743594062610478) (lf 466985) (lf 466985)) (node (lf 44535523106831) (lf 138552827412566) (lf 44535523106831) (lf 44535523106831)) (node (lf 138554573168812) (lf 1022435874480783408) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 7453250302387237781643) (lf 1105974) (lf 7969849208440028119066) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 9298140893534214635566) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117540287063797563540) (lf 981901275053113428) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852433461) (lf 6051198665889813790732) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838921751) (lf 963886877550231636) (lf 990882084149493796) (lf 5838921751)) (node (lf 31339772698647) (lf 1135006070466150452) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245066907) (lf 9298240003512342544486) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 693632411967373326) (lf 3211529) (lf 3211529))) (node (node (lf 1812127759) (lf 98967589650476) (lf 8191246185913173721150) (lf 1812127759)) (node (lf 1564833) (lf 119859250413626) (lf 1564833) (lf 1564833)) (node (lf 6778560549) (lf 1022424877619511318) (lf 6778560549) (lf 6778560549)) (node (lf 3227973) (lf 6493974571253223391252) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 94567060471852) (lf 7969786155846221561878) (lf 1613957)) (node (lf 11745468587) (lf 1035923578652377134) (lf 11745468587) (lf 11745468587)) (node (lf 14027391120) (lf 16107044964) (lf 14027391120) (lf 14027391120)) (node (lf 17114718383) (lf 124807857881148) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140973581) (lf 954865384510095418) (lf 7674593220167616217120) (lf 1140973581)) (node (lf 11879702701) (lf 1144009971320422446) (lf 11879702701) (lf 11879702701)) (node (lf 135804653084887) (lf 1144030862041350228) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783975) (lf 7674566187574735667212) (lf 17114783975) (lf 17114783975))) (node (node (lf 5973155865) (lf 119855693693018) (lf 8117540261217354580006) (lf 5973155865)) (node (lf 12416622745) (lf 102261024309302) (lf 12416622745) (lf 12416622745)) (node (lf 138553297944788) (lf 124803965485068) (lf 138553297944788) (lf 138553297944788)) (node (lf 3162391) (lf 8191075022739054264334) (lf 3162391) (lf 3162391))) (node (node (lf 1297089471455625232) (lf 94566053494828) (lf 8191345269503022563398) (lf 1297089471455625232)) (node (lf 11953868501719538221060) (lf 1144016568389845050) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7584145449) (lf 1022425977399590938) (lf 7584145449) (lf 7584145449)) (node (lf 3490135) (lf 6789194534027151147028) (lf 3490135) (lf 3490135)))) (node (node (node (lf 335897) (lf 981880382318559239) (lf 8191210135125922136086) (lf 335897)) (node (lf 90673421238057828838834188) (lf 119858445107246) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916691) (lf 116556286296142) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 1022435875822960708) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 14630838362) (lf 999887084515196960) (lf 14026940557)) (node (lf 3691405347) (lf 837768493180338228) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348821) (lf 119853479100506) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347548) (lf 855760899175579660) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627467) (lf 126450683084805) (lf 8117504237917893689392) (lf 12550627467)) (node (lf 1126004372998013082) (lf 6443089974) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376087631) (lf 1022418280012775438) (lf 6376087631) (lf 6376087631)) (node (lf 3457325) (lf 8191183109130111352846) (lf 3457325) (lf 3457325))) (node (node (lf 88255274414894044227608580) (lf 138550008840236) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023060679) (lf 102262635266106) (lf 127008023060679) (lf 127008023060679)) (node (lf 909411) (lf 1022435873407041568) (lf 909411) (lf 909411)) (node (lf 3457381) (lf 7674701299961603538964) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 6051252714582900473878) (lf 155659)) (node (lf 1035923583082487942) (lf 1035922479141093420) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399365) (lf 14227898452) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 1022425978204897318) (lf 2056363) (lf 2056363))) (node (node (lf 1006739467) (lf 98962757812229) (lf 7010510430214329516058) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 954858785225736238) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307530437) (lf 1135033558256894030) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 1130525566756962392) (lf 1728691) (lf 1728691))) (node (node (lf 10182981044251920580612) (lf 17046741118) (lf 792723698397610020) (lf 10182981044251920580612)) (node (lf 134702591025317) (lf 8855392017465150701620) (lf 134702591025317) (lf 134702591025317)) (node (lf 52233044189211) (lf 131949449314400) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089213) (lf 675618013457858574) (lf 2089213) (lf 2089213))) (node (node (lf 120956615032972) (lf 1144046255673950320) (lf 990896377800671292) (lf 120956615032972)) (node (lf 8523341879) (lf 126450683117622) (lf 8523341879) (lf 8523341879)) (node (lf 53332555735073) (lf 1130517865612050452) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391803) (lf 8191327224318187470862) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3506559) (lf 747680005542428694) (lf 1597579)) (node (lf 11879653541) (lf 8043591159733843034158) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929432590) (lf 126458467762266) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 124806918275128) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206988890464952324) (lf 9060483126) (lf 8191291202118238208026) (lf 1206988890464952324)) (node (lf 8781505959783715651726) (lf 1144009971320225838) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9003002018649834291348) (lf 1080980466318442580) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 138554908508340) (lf 5903633720499123699724) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 117657945956486) (lf 116557159006292) (lf 8191327236412815376420) (lf 117657945956486)) (node (lf 93696104730988573316399126) (lf 98964100382772) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029609626) (lf 9372081023002843512934) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326217) (lf 7674539167076483022862) (lf 3326217) (lf 3326217))) (node (node (lf 6375563279) (lf 8043591158634331406380) (lf 8117540274411494113342) (lf 6375563279)) (node (lf 1450145) (lf 131953878499386) (lf 1450145) (lf 1450145)) (node (lf 108203214782563297027211302) (lf 972859989528608790) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162439) (lf 7231844334202947633172) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 1080958477495304236) (lf 7010591492808599076886) (lf 319495)) (node (lf 11745452195) (lf 102266258800686) (lf 11745452195) (lf 11745452195)) (node (lf 131955422724240) (lf 131956831289446) (lf 131955422724240) (lf 131955422724240)) (node (lf 13577312605488510795824) (lf 124809468690492) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731789) (lf 102263507681338) (lf 7231916398394055458848) (lf 2214731789)) (node (lf 11879686313) (lf 98961281433652) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415255) (lf 981902374564741206) (lf 135804250415255) (lf 135804250415255)) (node (lf 8120901689) (lf 7231862344203410636812) (lf 8120901689) (lf 8120901689))) (node (node (lf 14563877015) (lf 1035947770123173978) (lf 7010591507102250238000) (lf 14563877015)) (node (lf 32439015923739) (lf 639030) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 1022431474018287628) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 7969741115451901263886) (lf 3211553) (lf 3211553))) (node (node (lf 2617548835) (lf 837764095133827116) (lf 8191345279398627213400) (lf 2617548835)) (node (lf 117111478853827) (lf 963872581281824826) (lf 117111478853827) (lf 117111478853827)) (node (lf 7584129097) (lf 1022438072027676698) (lf 7584129097) (lf 7584129097)) (node (lf 3359067) (lf 7969786154746709934100) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187975) (lf 1035923580733145134) (lf 8117459187627968741398) (lf 1187975)) (node (lf 97318390243469) (lf 131953073193006) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 117654455763022) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 1022431477910601798) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 1089636) (lf 8191210140623480274976) (lf 1204243)) (node (lf 12148170899) (lf 9371783757939645825076) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 1135026961187078234) (lf 66526963769429) (lf 66526963769429)) (node (lf 114852565098911132447113276) (lf 7969930265536739541004) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 120409073868939) (lf 131948912312327) (lf 855785088431390776) (lf 120409073868939)) (node (lf 68723570860085) (lf 138546787237942) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523604055) (lf 1022425976594284558) (lf 8523604055) (lf 8523604055)) (node (lf 3522863) (lf 999877188910546958) (lf 3522863) (lf 3522863))) (node (node (lf 6641602578041397330052) (lf 94564711514156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 1135009369001230394) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 1130525562998865952) (lf 811083) (lf 811083)) (node (lf 3359083) (lf 8191246162823429537812) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3375485) (lf 720658407778156566) (lf 548883)) (node (lf 3288670247) (lf 1080958476085919788) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 138552693194836) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 1022438072832983078) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403029131) (lf 1080962874132037639) (lf 7969786158045244817434) (lf 10403029131)) (node (lf 97318524510351) (lf 8855401021365870575662) (lf 97318524510351) (lf 97318524510351)) (node (lf 134705007239381) (lf 8043744303011894837332) (lf 134705007239381) (lf 134705007239381)) (node (lf 8121131109) (lf 5534662810227242549260) (lf 8121131109) (lf 8121131109))) (node (node (lf 12147925139) (lf 6711525383) (lf 7010591500505180471332) (lf 12147925139)) (node (lf 1098979476296319124) (lf 8043744285419708792884) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608357357961242) (lf 1144052852273938528) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 7674521152677973508110) (lf 3227907) (lf 3227907))) (node (node (lf 4228128795) (lf 139646903238776) (lf 972891874627551292) (lf 4228128795)) (node (lf 17114325167) (lf 126451891093558) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600452128) (lf 1130525562193559572) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522875) (lf 6789077440436839301140) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 94567060127788) (lf 7674593214670058078230) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9297969756748374245422) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 139652607492186) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 1022425979412856888) (lf 8523735119) (lf 8523735119))) (node (node (lf 1171471) (lf 131950321729590) (lf 6789140497428692369440) (lf 1171471)) (node (lf 62125695688749) (lf 1135002771931299886) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 1080980466318475348) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 7674521151578461880332) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797335) (lf 981902375437156438) (lf 8117396146029278461990) (lf 2214797335)) (node (lf 66524279136297) (lf 9298194940028278063156) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555817045) (lf 1022398488668962828) (lf 53332555817045) (lf 53332555817045)) (node (lf 3293453) (lf 6125039686479826386958) (lf 3293453) (lf 3293453))) (node (node (lf 6375858199) (lf 8855247897879028072492) (lf 8191246189211708604484) (lf 6375858199)) (node (lf 13356277955) (lf 954865381221711930) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 1130525562327777302) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490127) (lf 6493992585651732906004) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1368199) (lf 1144008872278605868) (lf 8191183113528157863958) (lf 1368199)) (node (lf 12550758539) (lf 837765194913890350) (lf 12550758539) (lf 12550758539)) (node (lf 5704933443) (lf 16107110512) (lf 5704933443) (lf 5704933443)) (node (lf 16175177905) (lf 1130517868430622782) (lf 16175177905) (lf 16175177905))) (node (node (lf 5436088337) (lf 1144016568860000314) (lf 7010591498306157215776) (lf 5436088337)) (node (lf 16174686353) (lf 1080962874132054068) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068439) (lf 1135024762163822678) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007707) (lf 7010510422517748121612) (lf 1007707) (lf 1007707))) (node (node (lf 12416458905) (lf 119855693889626) (lf 8191183127821809025072) (lf 12416458905)) (node (lf 94905178115550791936065562) (lf 786486) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510338135) (lf 1130525561656688652) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 7231916388498450808846) (lf 3195173) (lf 3195173))) (node (node (lf 11476983971) (lf 11543363628) (lf 11476983971) (lf 11476983971)) (node (lf 116561655931012) (lf 8855419042361449857082) (lf 116561655931012) (lf 116561655931012)) (node (lf 8121098313) (lf 1022408385615937568) (lf 8121098313) (lf 8121098313)) (node (lf 3490139) (lf 7231952420594004721684) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1187973) (lf 1144009971924451374) (lf 8117540252421261557782) (lf 1187973)) (node (lf 792728653582860428) (lf 954858784151945262) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972369429) (lf 119853479051342) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007267) (lf 1130525565549002822) (lf 2007267) (lf 2007267))) (node (node (lf 5570207763) (lf 15436144742) (lf 7969885240535582031904) (lf 5570207763)) (node (lf 1482805) (lf 119858847760436) (lf 1482805) (lf 1482805)) (node (lf 103971162662587912732344344) (lf 119854821310554) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544902529086) (lf 5903624714399380570126) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14832378011) (lf 138547525812320) (lf 7674701319752812838968) (lf 14832378011)) (node (lf 1423205656064114740) (lf 1035945568885194806) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 14967062742) (lf 1130525561790906382) (lf 14967062742) (lf 14967062742)) (node (lf 3309873) (lf 8117423154432903200782) (lf 3309873) (lf 3309873))) (node (node (lf 810742502202318980) (lf 8043735273822407524396) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436416071) (lf 14362001486) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 124805576097828) (lf 1958125) (lf 1958125)) (node (lf 3285391) (lf 8191345242015231868948) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 7969714098252183502870) (lf 1335429)) (node (lf 3825541157) (lf 9298194935630231552044) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 14362116182) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 1022421580829409328) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 1144013269854748679) (lf 855768595756974106) (lf 11476787339)) (node (lf 131403519221903) (lf 981880382990008366) (lf 131403519221903) (lf 131403519221903)) (node (lf 134704738771093) (lf 8855401042256591503444) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566549) (lf 6789041407241773760524) (lf 8389566549) (lf 8389566549))) (node (node (lf 14295441557) (lf 8926462030) (lf 8117396144929766834212) (lf 14295441557)) (node (lf 34638441930803) (lf 8486484157588052852788) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610379350227) (lf 1135039055815114852) (lf 122610379350227) (lf 122610379350227)) (node (lf 3514795) (lf 5903651735997144842254) (lf 3514795) (lf 3514795))) (node (node (lf 6375612439) (lf 95669054717996) (lf 999917870841004092) (lf 6375612439)) (node (lf 12819308705) (lf 139646433427510) (lf 12819308705) (lf 12819308705)) (node (lf 811075) (lf 1022408384944848918) (lf 811075) (lf 811075)) (node (lf 3309885) (lf 6493947549655459119124) (lf 3309885) (lf 3309885)))) (node (node (node (lf 565253) (lf 94566926106668) (lf 6789194535126662774806) (lf 565253)) (node (lf 3959808043) (lf 95662746550318) (lf 3959808043) (lf 3959808043)) (node (lf 12396644407632502259728) (lf 983136) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114734831) (lf 1022438074040942648) (lf 17114734831) (lf 17114734831))) (node (node (lf 79174434898054) (lf 139646903238710) (lf 6494001599448057430048) (lf 79174434898054)) (node (lf 11215841098488869093392) (lf 9371981913024715604014) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511405016791359471638) (lf 9298194957620464107604) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800631) (lf 6125039685380314759180) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410069) (lf 1080981567373705302) (lf 8191210143922015158310) (lf 3825410069)) (node (lf 94300641405253634983526424) (lf 1144013269855305780) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 139103053766869) (lf 1022407284762116108) (lf 139103053766869) (lf 139103053766869)) (node (lf 3227925) (lf 7010483402019495477262) (lf 3227925) (lf 3227925))) (node (node (lf 10551960982613441822734) (lf 11543167020) (lf 8191345268403510935620) (lf 10551960982613441822734)) (node (lf 14161633475) (lf 102261292908602) (lf 14161633475) (lf 14161633475)) (node (lf 8121016421) (lf 1022418280818081818) (lf 8121016421) (lf 8121016421)) (node (lf 3375445) (lf 8117306064141126238228) (lf 3375445) (lf 3375445)))) (node (node (node (lf 335879) (lf 837765197128482862) (lf 7231979443291280621590) (lf 335879)) (node (lf 26941055082509) (lf 9371783754641110941742) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 17046683768) (lf 6107586579) (lf 6107586579)) (node (lf 958563) (lf 1022439173955239998) (lf 958563) (lf 958563))) (node (node (lf 11879456911) (lf 14227767303) (lf 855771894291857440) (lf 11879456911)) (node (lf 3959857203) (lf 102266661453876) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 8855473100950141190230) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056411) (lf 7674638245168773726220) (lf 2056411) (lf 2056411))) (node (node (lf 1269787) (lf 6711672837) (lf 999895880608219184) (lf 1269787)) (node (lf 105015911211163) (lf 983094) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938767) (lf 1022405085873045518) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162407) (lf 8191147080333092323342) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 11543511084) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1080966172667281466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 1022421579755667488) (lf 909421) (lf 909421)) (node (lf 3408225) (lf 855765297222090772) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1253521) (lf 837768495663366196) (lf 6789122479731647971354) (lf 1253521)) (node (lf 1062944631225090188) (lf 1035923578652573742) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 1144034160575987790) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 1130524466708447312) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 983045) (lf 8117504229121800667168) (lf 10403111059)) (node (lf 31339638464533) (lf 12080578612) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441764505) (lf 1144034160576233562) (lf 119311441764505) (lf 119311441764505)) (node (lf 17114783983) (lf 7674512145478718750734) (lf 17114783983) (lf 17114783983))) (node (node (lf 10805747853) (lf 8926462052) (lf 8117450199120411656248) (lf 10805747853)) (node (lf 34638576148527) (lf 119853479051318) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690051161) (lf 1022408384810631188) (lf 53332690051161) (lf 53332690051161)) (node (lf 3424567) (lf 8191237152325639897102) (lf 3424567) (lf 3424567))) (node (node (lf 88859811084653856798556166) (lf 9298113870836938735660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 15435874382) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 1022435873675477028) (lf 1941675) (lf 1941675)) (node (lf 3482023) (lf 693636810013884438) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 7969687076654419230742) (lf 155655)) (node (lf 783718705347707014) (lf 981879284820557868) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13490512069) (lf 117661971955796) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 124805710315558) (lf 1859787) (lf 1859787))) (node (node (lf 1646761) (lf 954862085975212084) (lf 8117288053041151606810) (lf 1646761)) (node (lf 34637904994319) (lf 7896161322331974303790) (lf 34637904994319) (lf 34637904994319)) (node (lf 102762974726246480931749908) (lf 8053882958) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056371) (lf 1130524467245318232) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 16912523388) (lf 747687702123823140) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 1135006070466002996) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311374549144) (lf 139646433263712) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114587327) (lf 6124994650483552600078) (lf 17114587327) (lf 17114587327))) (node (node (lf 990879889287708812) (lf 1135033558995271782) (lf 8191327247407931654200) (lf 990879889287708812)) (node (lf 8523341883) (lf 131948912312374) (lf 8523341883) (lf 8523341883)) (node (lf 53332689952801) (lf 1022424877485293588) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277113) (lf 7969930266636251168782) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597575) (lf 3408255) (lf 7674584207470803320854) (lf 1597575)) (node (lf 11342766245) (lf 6862999539014284247086) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784527) (lf 139652339056726) (lf 52232238784527) (lf 52232238784527)) (node (lf 1957999) (lf 1022438073504071728) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 8926117942) (lf 8191210137324945391642) (lf 1155085)) (node (lf 7010555477762724118670) (lf 9371927869829187059758) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9003002018649834406036) (lf 9371927890719907987540) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980549845) (lf 6493920523659648335884) (lf 16980549845) (lf 16980549845))) (node (node (lf 84023517546404981246148614) (lf 116557158809684) (lf 999889283538452516) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 1144013269855109172) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 9372026979807314968678) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 7010456380421731205134) (lf 3227913) (lf 3227913))) (node (node (lf 4228079639) (lf 810742496161595436) (lf 7969930293024530235454) (lf 4228079639)) (node (lf 12416589985) (lf 12483035194) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076771388835266596) (lf 1022425977131155478) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260741) (lf 6789122476433113088020) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 94564711235589) (lf 8117360108436166410262) (lf 1105927)) (node (lf 11611234467) (lf 95665565122606) (lf 11611234467) (lf 11611234467)) (node (lf 131955422724240) (lf 983140) (lf 131955422724240) (lf 131955422724240)) (node (lf 1974385) (lf 124808529051708) (lf 1974385) (lf 1974385))) (node (node (lf 2214731791) (lf 102261024309253) (lf 7969741125347505913888) (lf 2214731791)) (node (lf 132503030849709) (lf 9372080992216517935150) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881943) (lf 9372081013107238862932) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 8191075021639542636556) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268893333) (lf 119855827910746) (lf 8191327237512327004198) (lf 10268893333)) (node (lf 101716906541208) (lf 102262634922038) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826911) (lf 1022421578413490188) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 7010510423617259749390) (lf 3326231) (lf 3326231))) (node (node (lf 1319065) (lf 1135001672419295276) (lf 8117540284307098763344) (lf 1319065)) (node (lf 11953940559313576148996) (lf 954865382027067450) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121016393) (lf 1022431474957811738) (lf 8121016393) (lf 8121016393)) (node (lf 3211609) (lf 7010555462912068419604) (lf 3211609) (lf 3211609)))) (node (node (node (lf 598041) (lf 95666437881902) (lf 7674728322658879438870) (lf 598041)) (node (lf 97318390292645) (lf 11677728814) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 1144030862041055310) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 1022438074846249028) (lf 974899) (lf 974899))) (node (node (lf 14027071633) (lf 1089632) (lf 7674701306558673305632) (lf 14027071633)) (node (lf 3691405331) (lf 837768493448773684) (lf 3691405331) (lf 3691405331)) (node (lf 66526426882133) (lf 1035947767908532314) (lf 66526426882133) (lf 66526426882133)) (node (lf 14020088513050675347516) (lf 936825693676208140) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698111115) (lf 126450683084807) (lf 8191291214212866113584) (lf 14698111115)) (node (lf 1126002723126591642) (lf 6711525430) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8523604059) (lf 124804099702798) (lf 8523604059) (lf 8523604059)) (node (lf 3359023) (lf 855761998687207438) (lf 3359023) (lf 3359023))) (node (node (lf 95119098552483) (lf 139649520484396) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023044291) (lf 1144016568390025274) (lf 127008023044291) (lf 127008023044291)) (node (lf 1007727) (lf 1022438072430329888) (lf 1007727) (lf 1007727)) (node (lf 3457383) (lf 8191210134026410508308) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286731) (lf 3449251) (lf 6125039690877872898070) (lf 286731)) (node (lf 1035923583015338118) (lf 1080958476085887020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270277) (lf 126458065109076) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 1022431475763118118) (lf 1663147) (lf 1663147))) (node (node (lf 1812045835) (lf 98964972798004) (lf 6789194537325686030362) (lf 1812045835)) (node (lf 91277957943850287122137102) (lf 8855392014166615818286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311307530389) (lf 1135039055815114830) (lf 119311307530389) (lf 119311307530389)) (node (lf 9224480056518695862450) (lf 1022439175968505948) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840614172431630340) (lf 17046757502) (lf 7010555471708161441828) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 954862085102796852) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278219) (lf 1135039055815114848) (lf 51133398278219) (lf 51133398278219)) (node (lf 2089201) (lf 7010438366023221690382) (lf 2089201) (lf 2089201))) (node (node (lf 120957017686156) (lf 1144046255204073479) (lf 999903577189630012) (lf 120957017686156)) (node (lf 8523341871) (lf 131948912345142) (lf 8523341871) (lf 8523341871)) (node (lf 53332287299617) (lf 1022435872601735188) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440955) (lf 8191345238716696985614) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3539327) (lf 7010510428015306260502) (lf 1335443)) (node (lf 12416524453) (lf 810743597149618222) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644899552838074382) (lf 131956025983066) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584210991) (lf 1022421581366280248) (lf 7584210991) (lf 7584210991))) (node (node (lf 11610988683) (lf 6711328773) (lf 8191345245313766752282) (lf 11610988683)) (node (lf 8781505959783715618958) (lf 1035923578652753966) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 1135023662652194900) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 6124994649384040972300) (lf 2023543) (lf 2023543))) (node (node (lf 117657878806662) (lf 116557293224020) (lf 6789194543922755797030) (lf 117657878806662)) (node (lf 1515577) (lf 1144013269855141940) (lf 1515577) (lf 1515577)) (node (lf 9224362949183415074970) (lf 1135039055815180400) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 7969687072256372719630) (lf 3195149) (lf 3195149))) (node (node (lf 6375858203) (lf 810742497369554988) (lf 8191327250706466537534) (lf 6375858203)) (node (lf 104465954111648) (lf 12483231802) (lf 104465954111648) (lf 104465954111648)) (node (lf 131407143297191) (lf 1022435872735952918) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 7674566191972782178324) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 1080958476085460999) (lf 7674674279463350894614) (lf 581639)) (node (lf 12550791339) (lf 837765193437495342) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 15436021862) (lf 1728595) (lf 1728595)) (node (lf 16175194321) (lf 138003608223804) (lf 16175194321) (lf 16175194321))) (node (node (lf 3288473613) (lf 102261292744711) (lf 7674638256163890004000) (lf 3288473613)) (node (lf 11879686289) (lf 954862082686631988) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631495) (lf 9371927891819419615318) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496543863466033208) (lf 7674584201973245181964) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805780629) (lf 1080983766262743130) (lf 7231952435987167510576) (lf 10805780629)) (node (lf 94905178124558541550665770) (lf 14227767350) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338139) (lf 1022435872064864268) (lf 6510338139) (lf 6510338139)) (node (lf 3244321) (lf 8117315068041846112270) (lf 3244321) (lf 3244321))) (node (node (lf 11208532131) (lf 8855274919476792344620) (lf 11208532131) (lf 11208532131)) (node (lf 109964384813188) (lf 8855401027962940342330) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584129065) (lf 1022439171539320858) (lf 7584129065) (lf 7584129065)) (node (lf 3391835) (lf 8117360107336654782484) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253511) (lf 95666438078510) (lf 8191246163922941165590) (lf 1253511)) (node (lf 130304007577765) (lf 11677925422) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 1080981565829988430) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 1022435875957178438) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 819207) (lf 7305793446681575456800) (lf 1543675923)) (node (lf 12550824099) (lf 12080234548) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 1144034160576036954) (lf 53332287332377) (lf 53332287332377)) (node (lf 1139548161054703836) (lf 8191327223218675843084) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 981886983751221386) (lf 131950455947360) (lf 936849882932019256) (lf 981886983751221386)) (node (lf 68723570860077) (lf 139646433083446) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523604047) (lf 1022431474152505358) (lf 8523604047) (lf 8523604047)) (node (lf 3211569) (lf 7305766415188206534670) (lf 3211569) (lf 3211569))) (node (node (lf 774711505958748292) (lf 1080958476085739564) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1035945575395639430) (lf 1144016568390189114) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811051) (lf 1022408385884373028) (lf 811051) (lf 811051)) (node (lf 3391851) (lf 7969930269934786052116) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 7010483406417541988374) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 94566053871660) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 139652204838996) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 1130525563401519142) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476770955) (lf 98964972961844) (lf 7010591495007622332442) (lf 11476770955)) (node (lf 105015240155303) (lf 963865985822670894) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510599237781) (lf 963886874932985940) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121131093) (lf 5903597691702104670220) (lf 8121131093) (lf 8121131093))) (node (node (lf 14295408787) (lf 9060515918) (lf 7231952429390097743908) (lf 14295408787)) (node (lf 9002839869819446395028) (lf 963869282746941492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608357357895706) (lf 126451891093604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293443) (lf 7969669057857863204878) (lf 3293443) (lf 3293443))) (node (node (lf 6375612443) (lf 139647037456504) (lf 990906273405468732) (lf 6375612443)) (node (lf 140200551866543) (lf 1144040757645852726) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738332016672) (lf 1022401787874983958) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195197) (lf 7010438369321756573716) (lf 3195197) (lf 3195197)))) (node (node (node (lf 106501) (lf 837764097616855084) (lf 7969741119849947774998) (lf 106501)) (node (lf 3154485291) (lf 9371756733043346669614) (lf 3154485291) (lf 3154485291)) (node (lf 62127843434513) (lf 819296) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735087) (lf 1022431476971077688) (lf 8523735087) (lf 8523735087))) (node (node (lf 5301985295) (lf 8926462006) (lf 738678303845810208) (lf 5301985295)) (node (lf 62125695688745) (lf 1144009971320258606) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232641372183) (lf 116556286427220) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 8191029985643268849676) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410071) (lf 117656804655190) (lf 990883183661121574) (lf 3825410071)) (node (lf 66524279136281) (lf 9371981916323250487348) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 1022399588180606988) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326221) (lf 6493974567954688507918) (lf 3326221) (lf 3326221))) (node (node (lf 6375858191) (lf 810742498980167724) (lf 7969930296323065118788) (lf 6375858191)) (node (lf 13624713411) (lf 963872580610670650) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 1022405086678351898) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244369) (lf 7010501419716539875348) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1630343) (lf 1144008872412823596) (lf 855766396733718550) (lf 1630343)) (node (lf 6862972516324592599178) (lf 8855274920576303972398) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5704933395) (lf 138554572243056) (lf 5704933395) (lf 5704933395)) (node (lf 16174948529) (lf 972881979761164350) (lf 16174948529) (lf 16174948529))) (node (node (lf 5436219409) (lf 1105998) (lf 7674674284960909033504) (lf 5436219409)) (node (lf 8855234388183685070992) (lf 98964100005940) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061571270) (lf 1144031961552781398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007675) (lf 8191102043237306908684) (lf 1007675) (lf 1007675))) (node (node (lf 14563942553) (lf 119854821228551) (lf 855780690384879664) (lf 14563942553)) (node (lf 94905178124557991190806554) (lf 819254) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701903) (lf 1022398488803180558) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227941) (lf 7674638246268285353998) (lf 3227941) (lf 3227941))) (node (node (lf 12013854883) (lf 116559775957036) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 981886981401952314) (lf 1630279) (lf 1630279)) (node (lf 8121098281) (lf 1022413883174158368) (lf 8121098281) (lf 8121098281)) (node (lf 3539291) (lf 7674674278363839266836) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1253509) (lf 98959670804485) (lf 8191327228716233981974) (lf 1253509)) (node (lf 1062946280693907620) (lf 981880382318821422) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51132995625029) (lf 1080983764853276750) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007251) (lf 1022435876628267088) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 16107217008) (lf 8117459193125526880288) (lf 10134659219)) (node (lf 31339638579221) (lf 12080382004) (lf 31339638579221) (lf 31339638579221)) (node (lf 103972048106303450790821912) (lf 1035947769116541018) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14093884496544902398014) (lf 6493920524759159963662) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094669) (lf 126452763508836) (lf 8117423177522647384120) (lf 10403094669)) (node (lf 1423205656064114732) (lf 1080981565829988406) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 139652943790294) (lf 1022399588717477908) (lf 139652943790294) (lf 139652943790294)) (node (lf 3424565) (lf 8191210130727875624974) (lf 3424565) (lf 3424565))) (node (node (lf 1368103) (lf 954857685445673004) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 14630469710) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 1022424878559035428) (lf 1941731) (lf 1941731)) (node (lf 3408241) (lf 5903651740395191353366) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 8117288050842128351254) (lf 1597573)) (node (lf 335909) (lf 9371981911925203976236) (lf 335909) (lf 335909)) (node (lf 14698504331) (lf 126458199326806) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 1022424879364341808) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624270987) (lf 1144013270459334708) (lf 936833390257602586) (lf 13624270987)) (node (lf 96218744414351) (lf 8486484154289517969454) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 9298122900026426048596) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566517) (lf 7010402336126691033100) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295670933) (lf 9060679758) (lf 855774093315112996) (lf 14295670933)) (node (lf 31339772796951) (lf 98962758172724) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610379350219) (lf 1144046255204073572) (lf 122610379350219) (lf 122610379350219)) (node (lf 3547567) (lf 6125012664882062114830) (lf 3547567) (lf 3547567))) (node (node (lf 4228128783) (lf 8855220876281263800364) (lf 999920069864292412) (lf 4228128783)) (node (lf 1564857) (lf 12482887738) (lf 1564857) (lf 1564857)) (node (lf 1892579) (lf 1022413882503069718) (lf 1892579) (lf 1892579)) (node (lf 3350935) (lf 7674539170375017906196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 954857687928700972) (lf 792716001816215574) (lf 1155205)) (node (lf 3154468875) (lf 981880382318624814) (lf 3154468875) (lf 3154468875)) (node (lf 12396716465226540187664) (lf 16912449632) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194287) (lf 1130525564609478712) (lf 16175194287) (lf 16175194287))) (node (node (lf 95667176464518) (lf 139647037456438) (lf 6789149504627947126816) (lf 95667176464518)) (node (lf 91882494582086001678942224) (lf 9298239972726016966702) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038389123694614) (lf 1080980466855444564) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 6493974566855176880140) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893717) (lf 117656670634070) (lf 7674728331454972461094) (lf 5972893717)) (node (lf 11511308765289750265880) (lf 9372080995515052818484) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14832853205) (lf 1022408384273760268) (lf 14832853205) (lf 14832853205)) (node (lf 3277077) (lf 7231844330904412749838) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 94564442882092) (lf 7969930297422576746566) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1080966172667134010) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040457) (lf 124804905009178) (lf 6913040457) (lf 6913040457)) (node (lf 3424597) (lf 6494001592850987663380) (lf 3424597) (lf 3424597)))) (node (node (node (lf 204817) (lf 11678031918) (lf 7674701301061115166742) (lf 204817)) (node (lf 33538393350157) (lf 11677581358) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430150867) (lf 139654889193596) (lf 14430150867) (lf 14430150867)) (node (lf 958547) (lf 1130525565012131902) (lf 958547) (lf 958547))) (node (node (lf 14026940559) (lf 14228185172) (lf 936836688792485920) (lf 14026940559)) (node (lf 3557187619) (lf 837768491972378676) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061472918) (lf 1080981566367072342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056379) (lf 8191147079233580695564) (lf 2056379) (lf 2056379))) (node (node (lf 6107389979) (lf 8926298208) (lf 7674701315354766327856) (lf 6107389979)) (node (lf 102816351084699) (lf 16912449590) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 1022407284896333838) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 828740400788733966) (lf 3227943) (lf 3227943))) (node (node (lf 55528894341157) (lf 11543543852) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 1135009369001033786) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 1022424878290599968) (lf 893027) (lf 893027)) (node (lf 3473761) (lf 936830091722719252) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1384593) (lf 837768490630152199) (lf 720660606801412122) (lf 1384593)) (node (lf 1062946280693858444) (lf 1080959575597367342) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132995510293) (lf 131948912312398) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023635) (lf 1022439175163199568) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 1089656) (lf 8191291205416773091360) (lf 12013723795)) (node (lf 33538661720085) (lf 138550545711156) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311374647496) (lf 9372081016405773746266) (lf 119311374647496) (lf 119311374647496)) (node (lf 17114783967) (lf 8191020979543525720078) (lf 17114783967) (lf 17114783967))) (node (node (lf 14832378005) (lf 139646903238756) (lf 7674737348549831868472) (lf 14832378005)) (node (lf 4228341815) (lf 1080983764853276726) (lf 4228341815) (lf 4228341815)) (node (lf 53332690051153) (lf 1022413882368851988) (lf 53332690051153) (lf 53332690051153)) (node (lf 3473719) (lf 7674737325460087685134) (lf 3473719) (lf 3473719))) (node (node (lf 88859811120682653817520134) (lf 963864884700430380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 598085) (lf 16107044942) (lf 598085) (lf 598085)) (node (lf 1958115) (lf 1022438072698765348) (lf 1958115) (lf 1958115)) (node (lf 3359091) (lf 7010456384819777716246) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p33759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7dc159828a8deb1b9c92b86f48f671ff43d9478b8abe1bca390c7210f154c06179868ea5ff1b5c11e837d069d4bf6168827ea5f7010402191f8a5f300fc02182c7048a09e2401c80f089e200a902d2050cdd1d9e4128766a5ef077c6fa52e7a5ce01aa97ac06b25ce02b2979c63b0b651f963fe87e48e4f201c393806aa5a34b4403552d380d64b4c0f048198296022214bc29704111d16408874490032064400866ea5e314dc8f852ef88fa1ca6394806a8e771f1c397c8130e75134639784d105854bb61b689cca5d726e41b689d2a5d301ac05492e7a5aa1c92972c74f03894b8629b92e0a5c714dc47452e18a72302a96ec6db25ba4b7e96f85490a96153463852dfa5be320c2ae8cd6a5bf157c2b18c6aa5bb1b7436d92dd19de15a6639856919914b7636e86db18d2333e667855118f931a62a9855718d14b6e6198c3f0a6a30523bec80f0ef94b6635192d7901e200e401866ea5ab204c397496381ce02224afc95f12c60222969c7550e491ca6394810d0fea1cfa925c06b24961f22968c727100e1eda3abc8070ead4b3e4bf898101114b360ac8088a5970b541698088a5930b1c963c63f05594b168ed869d0bc21b92256c6d90a86475a252c4a50cee12b23d0d27d0a5e1844237846d0496091c01a47958f2a1e843eb52c38dae0e043f052c1847209040f047c3901e1f0a8e7c461239d1ed63f187b4a57f03a404452bd8f421e5295dc2c505514ae616282ac8fcf1ff43f352618dae0e0493048238dae0b8c1bf834e8deb208c3c586d30dea199c1a752b78fba164a95ad20110294ace36b815f0a9e145a958d2770c214abe40c87dca55b05a41b252ab82d2477a954c6b90c621bca93ec6070d1214ba93cc7cf24f1475606e80bc86cf1b7c8e9836723aa0bbc178927ca54f492c03551d38dbe183c129825523a54a963a78785900e1e123c4c7d90f114a8e22c84baa54318ac37947f18fe217ca94fc63f055149ee36f868d05de0bc493d8530a53b1b7c295868d06d11c6e38d88168e431c8440a86e686cb1b7c127839106c94a6e1278610a50f4a1c3e152998cf21a3425343618dbe093c1cb864506c21a0438447cd904a1f3293cc6d50a2e14542f492788df31b4c37c52978dbe09540b68366a52b18d437c51f58dbe47d2949c0b71eed4a4609290648fc31af437b47cf8da2208c41387210e3620543e792908e3b1c743f0524d80d649341a052918a2e14542f0865f0dc94a3e07e812ea51b1b7c1b2450389ca12ea27fc4ff010a140a945c46308ca00d226fc125071207e481744d989be19fc26c52898c6e1b4c35e838b0de94a1e4078828a50b1b4c372876d0da61ae431886f48b5b166c2d652838b3e168c10447ed8e421fb42f947d58e3a1f52940c6df06cd47c62b186d325021b9440a87210f9a208c8f852818ac6105c31a86d30cb6197c37984490a2549fe40c87cea4fb107c93dc41d0069112622487cea4f3199437952778b42168c01a52758d7615a43795273902e20643fb5271844a087c88a526f8c5649b636986f4a4d7075c1075269849e0ab23b6d25710451c7e38f876ca4cf08dc15a828aa4cb18142fa82768fdf1fbc2f9526385a209da930c2e3069d497e11e82e306ad49760a68128a4b7114425c46f38da61bca92cc7cd24af209440a47698ffa1da292ac7690ffa20aa929c2070c86082a928c0f70241493e02a82070c86483a19fc33f00d649363c3924b8fea1ca2924c3b507d5491e022809901650c6e0218227039e07c2188c3110cf20c6a922c73b10261d32921c4670a5549061748360a47f1a0434684d6a47b1304262868e87ef0fdc87a83f521f548ee1118225219148e6202840321f50fde1fb840121e548de0208151011148d62cf85af0c2148ce0e781eea44f015c913523186de0d4a917c5a1079d48b691186110dba05ba915c229044e09da877d0ef07ea0fcc87850efa1e60fec877522987f20ffc877522787720fa2912c40307fe43c2911c6df0492184290cc24524310006008800108fa0f12858c219043e42c2859c223043e42ca910c0550456022290fc221067548760bb8fa8a437149c30844d190261dba267c4d1099e1a3a90cc6430555485e2cf86db0d8a1a3a90ac1710631484e0be8318a4230e7c1d490ca8eab204c3aa520f844e01540e7820aa41b0a5c905c055045208323d6c8110f594826368878b0f261c8438e88150faa145428b865f0bc21bb20ddc383016e06ea903c6d30d7a0e3437d52059006203c3c7520388ce1b74298841d07d54806412878aa3ff1b4c17186bd06ae47ac37a51fda3da1642224c71b104d110e2218081089147468e88530a3bf1b7c8ef51fb8c4609ea8fcc2e9063147de2728590a3eb0d8c1b286790bfa1bba8f9c11f031147c63698635082e1bcc3328512a3df057c1ab51eda3b21f6a0dcc1250371479e34f861f06e21b9a3c6c6d323d90d4e36991e70e4220541a9878d0e36209c8f6c6f70df2196c2ee86e686a70d443308352a3d7209c8f4c8190f19479e369878b10460d4433386f6a3cb0b741a7435386a6178c37351e38dbe0d828f0c6d30f9a1f3c390871b102a209c37285dd0de5477e1248364a3bb057c11e85150cda0d5a3f7c8190fdd476e36a84530a72144a8ecc8251045475e35386eea3ab14bc3468366a3a714bc8e8c46d08de00d28e7c53d0a51) (ReplayFast.packedGroup 6 0x1aac18a53b78746478a9dac25323c54ece08f818ea76301f422653af85d20c529a6d34d0e114eb61c98362a7570e8c38453a9829204a29d3c3950e114e963978722a74701f428453a18c461bba9cfd1ed0b254e762558157081e141a9cdc24923c54e66174868ea72f205c2c953958f561efc96b848505ee1b3a9c9c403044a4b46968843ea3c31ac434991e0a723209c38d86e4a71f186c34d86e4a71b0274060538b849249029c4c1e904ed4e1e229937ca70b4e042c9538387224d028f0d1e10a2617842f486e50eda1bca9bec69d0a7247448f08513104e4df2943d28709754e063ee87db0e36476437285dd0de54dfe8ec851326fb17a4379537b87ae16c29bcc7d50a294dde124816925014dd63b686e6a6e7190c2d8537182d20d9a9b7c1690a5d4db63128610a6d70b741b687c4a6d30ed41f447ef8b321fba983d307103d1f1637392b506a119be3e2866ea6cf1904362840b0b614d9632086c50b614d8e22f84a2a6c3207c372535fa4fe144a9aec3c526b71e7c0355359813602ea9abc0f702514d5638d880aa6a703f49a8c14b02514d3e1249280a56f474495b534d8c0a4a329a5c6930a6e13b48e8880b0d9d4d2615682af049a082a9a3c7750e494d1616e8350a687026c06042c18e4a1dd41605341849e478a8e8d27f0e36474299fc1270e8a1c628eac09b23a94cf604d80bca677039c223533988c214a299bc2dd06ad4cd606f80bea66713b429a8590a663064c2ca532d8986141a983c71d0b2147de29d91f6a5fb08b40fa52f588a64b1620b8512a5830b3c1668088a4cf03f4094525f8c3e4a1292ac7250eea0b0a90ec23d06ad484606e80bea40714e48e851ff876a0fb28f7c03725e91e8636e87a0a3bb0e0c8ee51e580a24cb28e8c6d12589209636e91d090270e2492a481180ae480a407c6d723dd20361c091fe900f1b5c8f248058c424bf23ffc621260d0a5e02a82968ffb00ec96047fb8c5e499a3fac37d24bd1f8636987e080030ff400047f3882211123f8c17324391f8e1d59210821700e408541e38076078a0f0c03b03c10f1e01e83c6878b00f41e243c9807a0f22054c037015102ae01b80aa815b00dc05641278096049a087c039021d07f602681fc83ff01340ff41fb809a07ea089c03902250f2e01e83ca83cb00ec0f24201809a0802088c0390221043601c810c87bb013c1ee43df809e0f7a1edc04f07b50f8602783e08def1b4c37b472b904a1caa3bcc8250ef11e9e3fa87a68eb31fd43ac47338fea1cca3b9c7f50ee51ee63fa87b88e2b201c38a47a5900e1e923afc8070ebd1cf6403873c8f8b1f8c3e2474b8fc61d2a3f5c7fd0fe11fa63fe87fa8f7f203c4064777901e1dda3d5c80f0f7d1e7e3cf87aa8fb31e7c3f547cb8f3e1f2a3ddc79f0f751ec63cf87b08f471f643f4479d8fb21e723bac7d90ee91d863ec87608eb71f643ad479790261e8a3aec8130f2d1cb6408875c8cdf2014337472b8ffe19ba2f9c7f30be501ae396806a8e4b1cac03547238e4a01aa38cc72300d5005e38c80168e2f1c5c00b47158e2a005a94ac6d325290d3e36b834e86af1b5c1ab43518dae0d421aac6d706a91b9636886e48ddb1b4437646eb8da21baa37dc6d30df5145e36a85168a371b5428d45138daa144a28ac6d50a29146636a85188b4f16642d3531d80ae4c7298dc05126354c362d0930ca4bb014c92e51d580a24752979c59f25e54b2612292c8a4d70154935524f844e493a929c05524a5475e36c91d6a4a30104928524980ae4922947c053251d49d631a9274a4871b7492152418dbe4902919c2272465081e02a820684130154104420b80aa082a107c055041d0fb602b83ec87df015c1f743eb80ae0faa1f4c05707d11c2636d8708841b015410641ef808607ba296c6dd0a5914ae36e852a86d31b7c1b445318dba14c2294c6dd0a5114be36e852ea39f1b748e741db8b46076a1dfc5a1077d030602880c08b73167c2dc412b80a604aa097c053025d04b6029812c817f014405f40bb80a202ea05ec051017902ce01f80b282430104090412980a604a22dbc59f0b6d16d62cf85b48b67167c2d945b18b3e16c20f6c04303d907d602181f483e3010c0f841f3808607ca1e7c045079d0f4e02283d287a301141e843d5808a0f521b1c6df06c5479e36891e68ddf1b64377531f80a24c7a5ecc6d117b133fe3688cfea34b010c8d252f98c424be293ec6dd24f94a0e02a9282a45f0114917532f81a6035c86b532d81760274995c09f0c214ca61f685a107761a3a993c60904aa094c347932588d211ac01a53238c12181c0529276a643063c0c4809501654c7e06f931aa63b0ee41f5531b813e02f298cc05100aa0aaa5ecc6d50dae2f6292ac6370ade02dc9039255052133fe36a86d319fd4c5e02b84d8a62b168c30481f104f14c3e63d930ea62709240b9827aa623117c2544c7b8aae153463d530f9902158c676530d8816103c1df51a580e200940f84fed9fe23bfc2128feca1073ddc8d5842523493cfe79f9019034a420a985d087203e06947a147218da21c82957c69b047a0e149854817a55e205a985c6370deb1b4437a433f827a0cfa984c69b0c361b9e36886e6a60f0b441248278a20f444c8128325220d1d963fe8764a60b01040218d831bea0bf47165303865e0c42374c6d10dd1479611e91e4a4af)) (q (ReplayFast.packedGroup 6 0x4a2a71c22b041549460a39250a9c3073c0f653b585de4ed2a6fc43514bd05b60b68bfe9dd33ba4893825d22b9537632b83aea95f13b435894af0b25536e06d9358a4f71a3493d48258c1e094c12a8824a7bb4f74414537d88a6158c9be54d98d7a49b2a6bc6c92815535629986e4a56f14dc27692b6a857117ca1554d390121b3a292d3750de51476346851d0a4a474c1b454d18dca49649625331886a105c31686170a6e1b9440e8815103e1ecc3e6871d08564cc428b53618faa185c9b054cf8ae21c22a66c14b025949ee298841f24f51e2e35d878aa5cb1c9c97251f18a7247c2a65c0cf057a02a496a876ea99349b42f5834e88eb1ddc3df92d7060611d436754c78d9216c2395c2db0e5553160af8514a98708e41a754c1839e081aa5fc41d079d06e61c681b8a97b1a0418954bb88be141aa5cd1d924d952de1768115062952d613f827b03d2092c01a54b388c214fc9e054b18d3e0db437354afa3da1bcaa05c6df281527f629d869d0dc927d6a5794b113ea14dc4fe54b18a6a14ec50454af93ee281429c8a108203040407f868ea95b190c15454ab83f61c62a54c015078d529e17782532501529608594a3867652363c487408f530fcc1d9810d291a0f123adc75b0f51528601983cea93f00140554763829608ac1a343e18b5607f41f087b10ec507ee39681fb050202eaa4ec0cd006e012c077872880030004055549b861604823a3c7b10e8d5266027804b20dd525e3208708857f1c943ba82bea92b0f143cf8736a927020c283549181d21132a47c07d0a0d280e072844a93f719c433f84a693e727ec27684e913e527ee4fd84e5140552363cf8742a917055c2835489810e01fc225548787f21c9aa42c5fb0c1e09daa41c343075d5206311947f8d521bba19ec1cd00be01843b087890eb607fc19e85bd03c5516606c94588207040c347547d81de0432a3dc68f28f3074c0f8406780ce018c03481e10eb61d0439a94778216003405454758eae51ce39880a8a8e303c4086546f89a60fa2a36c72f021951ae1da83cea8d3024c06c80bc8cc7198c3359467a4da51968f5834ea8c708b40f854618d56047c18a831928bf08bc0f7545d8a6e15349f2545b8d3a14ec3745459812602caa2bc46709b547862af91e0961f1a843518695161d51568ce91950b0e4382a29c6ab251612a2a28c5dd24d9199e333834ea89f032406390cea89b03540658f368403085410047a39cde16ac70945db8e4a1e8c2ed544b8c3e1a743735449a6aa1ba2a23c6810d1a136aa22c23d051947fe20391fea88707340f0543784da07ba686c6bd2811178668685410bc21c4aa0ec67925014fee1eb842ca72f05240964d0d8bc215e24fcc1a51e79178638685e10ae21484299853f0e0e315c9f391df06924fec40d881f0f861c7468689f9184213fca1b93d316b650748308195200d34366698cad272e34324fcc593184213944fc53978d6a11449fb8b5a93f327e4a1b9396a8831c742c9543f843e4a9aa0ec12518414fee9fd941ca87b11449fb543b8e661cfaa1cc6b10ded337ea1b8c9d09da337aa1bc4e909ca32faa1ac0fd025550ce16d832aa86308dc9ed542f8df21bdc2ee865b0dc950b63589408a8571aac34754218fae1f5495e882d284150a61c687e0a84f0b6c96b54258be20d5aa11c38f0ded50861c386f90dee17ac3338356a83f0e3ca0f480786da201aa0fc6370df150769e886e4a8371acc96b5419870608f43eb92bd101d505e122827aa82b09141565413856606fc1d7541182be0d52a07c4530a29503632283970e11502e174932724814ee608f93b88e3f112428b45f38e3e17ca949c7710f0a0d02665caa107124a4c38486c719964f4c948529386c22a84302928d26864a4c63b54098dca1db437b5407808601041885405a64e4a02a01c6c90d1d50062f68512a7d31a7c30f93e8a7ff024c01a53a78c8a4e9a9fec61f0dc94fee34f869d16194f8e1c893e2a7934f2428b53f98c6a481a9fbc12509ce12ea9fac14702514fce17492808bc317842bc53f18c3631129f7c6bd0fa21f5496b882d0bca481a9e8c61f13c127e69e88bc90dca477c30f89f8a7db1b242d953eb8522069419653e986e21bb29f3c2e906c54f963e786f68bc32d6c2f08c2ea7af1aac08f84a88bc3178462b4bff84aa4a322f0c53317fe30ec62a86930bc2205490087cd0f2a2eb22f0c6e50bc22eb25ffc53317fe315434993d7102a1f349e4851702ba0d9453653d78a661b9453686130c3e093c1b289e102f64f5a5ffc70718aa1b5429993e5103a20543e693c90a2e144c0ae866923be4a3411a8bff0c72278430f87eaa7cb1a4c1c482810a661b945ff86130c3e02dc4f0824923be49040bd934315f609ec19983a91ec11e561bf82e302be0d5c2f892b28bc317842f1837f05c6057c1ab879525654f8e1279240a7c3049483053df84720dbc41153dd8f7e1b3a9edc0b70c720a329ecc24527af0b1413d53d58f321cf408553d3825e4a3c07f8362a7a31a4c34e8cbea79f1cac40a53cd810e020c284534b8d6e4d2a9e5c3250d9d140e09286c308a2140a9e4c41717fd4f1e307827aa547049436192a286a30b8c1a853c5829a04b29e1c22b04194ac60b6816b06ba4ac229ed1cf0a7a17ec8eb53c18d56047c25353bf880e0f3a9dec3cf09494eee22f84a6a773) (ReplayFast.packedGroup 6 0x55c622f84e0a5c300fc0708088a5b71044226429d853a4b6c614853b18110a7697092da852b0a5414e8610aadf039404c80b2aadb03c417e810aaad701f40428444aad30534263812aaacf1c943c4833aaacb1d840ff473b806607c227ac10d0e7613d2ab1c0fd24b9558610981cd03c54da62039368aabf0a64104802b017555766be85ab1b11556e6a6858f1a9d556672c858f1ca5555e04d9276aaab372c2c78dc6aa1b1824a865553aa7a37cc71682ff1b0155360638d6eaa1b09f4a31827a8e6b192c6f145059af20c2e09f8de4814f188c33a86ef0c12096418580a70a0a1cd40c1827b1a761e6c6f18cb58cae110a39ac30b0a0a376c05386230cea1bbc2a18d79196a1cd417a82ff05f6374ca7a8dd8996b16841e986090b3e09640bd827b1a761e6c6f1865729224bbcaa684112a1a32d4659c5c119651e6e06880ac8e6b14140c2830b1af236dc07886230cea376c34582590dc21c441bc92ef0f321e6c8d2873d0ee60c6418a810b04da55041cf806500be375c6ea8ddd05060af2282c6230cea1bbc3048181075a09ea053c30b0c4619d4377860904b21b8439a879d014e0ddc13e827b28c60eb417a850486ef05ec0c08db6814f1cc439e830b0c4619d437786e1014e06040c18ddb1af203c41bb8dd915a70bec09e810a86ef376c39a879d04b20e7c1bb834b1bb9029e05387350f3a0c2c69d83ab15a5029e39a879d0c461824053827b07522b4e311860904f609f4a3182f50cea1a2c18586ef04b21b8418a817f0a0b0de46ed430b8c4619d437785a10a860f4c304954f0b3e168c12c850515a609f411694632aa605e418581152aaa36fc7218d451c5a00f41ff80cd2a92050411287310e4e01340238e0726460a6410455558c461824569827d0a0a518c37086750dde08b4aa9830b02f20bd42cf85a304b20b141d1837904121e643cd87850e66555caa48dbd1b8255546dd55579a86351c69f955582820894190833aaaa71a2c33a83a9062955462089490aa9b311c977c59f25de31549eac5bb189d4bbe2e58e2f8b7a3132569c6230cea141437785a10a860f4c34586e102f6060c136934f1c5e2b4a8d2c59f16522cb42e08b2a9c5f19d434583190b3e168c12c83a9058a0b341d182092a6e46947168dbd1be625b471782ff06962b9a8d2c13b2a7a4f548d28df525de36e29eace071b764bbe078954ca34b510c3aa87570f061e6419d837906423902569c6750d160c642cf85a107a6168c6bd8d870b4a0ea416282cd074636041048d852a7a35f41908ad29b270bfca2145058c4619d437785a10a860f4c304954f04b21b8413d827702f602bc0c195410a0932ee0a1813b1b1d141665d91a52a4a364c2ff8131028604d409d8d8f1aee142427f85050822131c32c8c8a9b27364c9778d811b0e35f46bf94f507fe013406982f50e4e1e641bc52ef9b264f540438071010608bc93b85091c3238cc70280ed25de38ea9eac5a303e20bd4aa893d501e203bc6cb555180a649dc07693d4aa8318242cf85a3245748ac10551a59b26167c2d18e1b1c5a36fc6c18e430446034c11794f5027603c41ff82f502161cfc953804d0416381a65dcd930d16168c33a832f02820c540f891a50636021c041821124ee14240768cbb1c36360c7218e071c924bbe06983ff009a4bba65dc141065e364caa882fb2a7655046bf804d080a034c92a8647140632eaaa8c3790f321e1439e834102161b346c7552781b2549aaa7c043007e09f2aa6c13b2a7a4f569ea8378aa974a9c3668787068155260669547811e02a2a31c5a328c555160a984970a11550e06b80c91add32ee6c981452a76013465d8d8b1afe100c06b864b24a932ee17d8e430d9a11f465d55419c76392417d8d8e9673167c3668b38aa7f0bfc585553daa7a360c17c8d7aaa7b0bec17e8df4aa77381c17d8d7caa73391c2c78e48aa6f087c10c8deeaa6b100c1ff8e62a5a7073496955338e7a1e62a97d52f0e4554c606680d51a9951de3979476aa5f1cbc089552d89420f4a6c9c039007a361a645cc8b1b2554ae18594f4aa5301340248d60aa4f024c05d42bf8c960afaa92c2230432380aa83c40b2a0d3a2e73f8de51bd6160c6f14e7f9d1639dc2c28e7e9d17163c2c38e8aaa47363c2c78d8a9917167c6c58d7f1afa192c6c484230b56322a65fcd8508fa394265dc59f197e32dc2dd8cbaaa43304ca8fcc0f0b7a303259ccb33165a16ec59c551d9656546e2de8b30aa33031495354f58b4653d2a8bce3d0d9a3a12680d5171a02172c68455178b7a170468155158b4a377a64dc0d324a932662cf8c9b0b7a3262a89c67d0d12167c2d083eb09b95406a888de72a023792a88d5110b1e163474255119cf6162c73b550f8be21462a86cddf08fa3792a85c54908b21452a84c5a109260f4298ac07500fe03940749314aa0f167c2d084c307d90afe14282beaa0b10341e75503864a3662a80c5891bc553be02094eea9ff1034501496d9be6169471949678b3e25844b385bb12d953f610582a8a9f74d1c15e54f986360aa2a7bc0e5088931ae2b78c6aa9eb08bc0f845698de24b7c2b454f39bb2374c17e8d789ce739cc74584b51b6553c61148208a9df03e404a9276a9db059c0b18034a9d718ac358926ca497492c27a54e98bea17f41564505829a132c2058504a9cf039c22254e58202))) (q (q (ReplayFast.packedGroup 6 0x16c2afcd23d09fd28364ff95f914195a8e2a592f4ad4309d40c18310ad3f2e9c29a8ba4ad3b07dc979541b8b36506ab4dc73d0f6d5a6692c938ead2f181c3475695abbe1a3ab49c03f0082061ab48c539281d5a3e2018726997f32fc72c568d8c721faab45c05500ae16e2b43c5392d0d5a260438208ad0f159497a566788a6599ab42c6b705b611d2b41c1692c415a065038cf703f21feab3fc1970326144c2f8828cacfb4cf4156567b81e2042a243c039007a121ab3cc7b70f4a0f1ab3bc15f2c8959b62cd966ca60300c40199300aceb0424242567388ce1a3ab1ac6972c6959c63c785192cdf17b496b566d8d7e4b5ab35c7692cc20a2ab34c5c11a31076e17581daa2fb190436285b29fab03e409047d78dae1f443eb92d7257a17bc1ab44758d2e11d223dc47b1faa45f2b33c4170a31076e12381daaccb17ec307827cacc7010c01f8274acc307dc2d9565f8c2a3122b2ec03102dd596e081816eacb309d40bb8310acaf0814b2a54278d6e509ab2ac6c925e5594e07180b2aca307a413e564f9e7640540d990e4a2f70edc210447ba2fa11ec23f917aac9b3d0c80f81b322095786b2595e120b5592e0ce81991ed93d967b2964a9fab3f5423c8fd8ac97436c80981b31e713d967b2905503423c2ab24d07d21b606a480956479f223ecc0d98ef4ac8b114c2b284170a35590e0d08f08ac830e5cb1fc24f251958f6412927b250158ee68e85bd1a4958e62e58d288ef31de440455cdab9a4a02b1bc18f01c64c82b1ac6b509ce1b3ab19c153024158c602b83e7006958be99e82a6ac5b053409551858b82346a8bed1851fb611f48be529da53a183c296562ba47e497427056298daa114c400535f904a49ec1b4478b8f1611642af935f104d1dfe11e82e303f20ca414587690efd495e31d865924ae4bcaa5ec67129794e261239388ac4f4d0c060809d25015896a66812d028e0c52b11c46d29da14ac296846f083e00d2236c46d083a14a20edc1e903b55886174934eac3f107420f94ed006a04540c4561d8622521413a81770a5d208e37392b5104517ce20b85f327b5586e3109619849209dab0bd4a7269e07bab02d375102a17acb025615848a18843085613a3ce1db4a0f5375a6ea49b2403d4b1256a201aa61c2dd06d6530ab08c2c505a22a3a659c5cb196555de09d9576a80b1b7ca0252b18dbe4ac29c8c617272151b633c939a861304fca36415182a20c22aa0c5f72a81529609e94a487c30fe41f053f78d864fda9f7c6d327dd4c9e36f9326a653015c99451dd8dae4772addc6b12b751e5e0668796a93b04d4a4e53318ab24cc2331c5e50cc550f6361943ca9b318aca6c560f82960d1aaf7c4052bdd57a609e95e892c7014c4b1556d827a55b26c9c2131b25557e06e955eac1b04ec08645e18a8e1782b05c55b2851474629c91d0ac13055cac354538232514a187c22f061d562e0a3958aa887084ca2153158bee4c52a86c5f72a19526e0a8949aa8df1024a375437845a50daa27c0cb289d513606b944ca7a3185c9e853f98ade4fe214bc229052d1fd636b87f4a983089ca605509881e5422a4bc6c5292d581e204931ca49f073c9275249880e4922919c04324653d960cc819d1ec94e469c894d8abbf0bb4aef44f5827e13d2a0bc2c7282d5816900834eac0717742f19466ac0302dc31c838f0ade1bec41587690f6610be14885f1085d4b3611892ccabff0f3c01680b2abfb08b40f655fb810e02041369437005602caafcc6c90b6d57de02581390e4d57d612882a5265557ce06f933cabe3188432c55ef828a1b3427c55ed807a1e94393800b078957ae06e9358abd30bf408955e7804e0f3a3a8c2c30ee61d42af2c0e50165578e05180a10c2157860d08f0cabbf0bac01a55dd806607baaedc0df0889258e0a48962a7331b7c9cc55d9a69e488caebc16502c249daaeac0dd23c949ce939864ca91f10241f542af8102523a153c2af0c0a0a9aae9c6450c8229f2ae8d39b0c4619e437755cfa4821aa4ae6c5fd0ddd572e12282c529d209eaae4c52d0a5e119c2bd55c78c8a0e5412783ad055906e62b681b8ab8b20743f285a6ab8716841e855c181b64cf2adfc4670ae214a20dcd42903721d2c41655bd875a1962addc6930a4956e611e880ca3873e348e48425238556de31d85b0a8fb04cca3e5595a5aa5652adac5bd0681041612c81f28207041408155b3811a031405555b184d61842ad7c40b011156b602792e4ab571034a7b55a9a2ae0c8c8a555a78c8e110aad2c7070af1568e0479596ab43037c05e427f8f120d0213ac2750bfa09faa29c0290046006c01794528e8f049c3a383deab3f055c970559d805e081aa36c4f728da1f1aacdc159068d56661da840707a1565e06880aaab2b023c05543db87ea0f6aac9c53f08c214baac8c53f0ae9563e20894f6ab1b1d340e2558b81ee04aa3cbd2d50f2e5612ac4c4610a55561e2088506ab0b0f1400880aaa90f013ca4355838036008c044558183a60bcaabfc01900420222186c30d060e1a3aa3bd2d528ed5236a468112aafb01f4040850708be1422a73c41129cd55ee1db83ce861f0c1c0f8430982420c24187868eaaf304eca384099812e02643085573898e55caabbc039038a1d343a7872f0e4e001c08654e1844e5382394c0390e5155d601c813f08021ca2ab9c14d2869) (ReplayFast.packedGroup 6 0xd341bd8ba713ba0b8c5c353ef8a824dc21a6c34d16a94ae632292b8a7c3185c37253cf881a112a987c06f02410d361a696e49cb70d0c0f7434d8e1e0d32395c5bd18710d361a68c408bdb01f416b4519a4fe114c28c85ed2c510d369e7930f0e564f8429993ef069a1a5c72d836305b2114c35b869714ce18dc2b394009cb7114c0ae8af705b6396a9f7c72b261e4f3c9f08533069a114c34b83652706057416c8e5b8ace396a9f0c34d0e22114c36986b70d2e47d40ae838d0ace1bdc414882724fe146c2f69427163d4f3e1a6872b279e4fbc2a093e0a7df47d40b493e199ca172c67453cf8e221caa987c34d0e561adcb5c93e32b9e4f9c299815d1852114c533971b104e49fc2b3851499ff16649e7938e8e573104395930f19fe1adc34b96bd164a2aac68282db2e361664b62530f869a4e0c16c836502ba1cac229850b0d6e1a5c238829d2d7a4c3c72dd3ef0a2933fe395834d05d20d8c0ae850b0d6e0e34b5e930f0dee3326413927f2c8a32020b5c2f102d60d8a4a2c50909b91fbe364969c8e57251423884ff069a1a5c3f78cff19de3394664950f0b32139c72d8b1906661cac40496349cb733249f193e715364a3c1c593e08fdf0d3434b96b902d2477c1b1836505b21fbc68a8d07164e284c66b859908a2396a3f7c6d308e213fc35b8af70666299c1c5971b298a277441496850fde0dc466a571b87165b1a4a2c34d128a31041a6868d0d6e30a40b48ce7251a0d94299860f2d8214c42a386f32e2f209c38d96ad187d586e168961a99cf05a4b68928c928b4ed48f183630c0a09540b48161128a33942de8ce70d925aaab82cc290d621a5cb8d52c9848a4b22a64d70529d5500e23394028cc70ccc1c082e30d621b5ca6486632d090d361a696e4adf7172c61b56b58d521ac42a096dd0dde5ad42fd96d784725afa58fcb230b962c7ab5fc38105c614a4297854702ba5c7c37b56b5941e172c505566783be4452a87c45308a23322a62c47109fe166472b84e719a150f697a8bbaa4eb15b4a1e434d8e220d3493a939186fe2d5293ad2750e1e2f742e58bdaa4eb2f845a2838d0699396e3689716869b0d345d34bd986e24dd2371c62b27210d361a68c3e8c63032492a434d869a18c437147ef8d2e5c82371ce5b16aa1adc62096ad102a4764936863517f118c61a68e5b0e262f645aa8b870d6e1b5c34b84710c6213fc6208c1b08a2139c72b92d7105249d45fc46318a661b5c23389dd0c623104b6b8a672d824b0c11e9467101a209c371815d0a5e30dc20a87ee9cb72d543878c3f0d2e396c68094970c821b142a38571298a185c372881b0972306aa62c47109fe1b5c3378cd29cb71b5c23885332e1213fc68094970a8e19bc60d4bd985c62d525bdd50f06ad0d361a68b7b17b230a4b5f86b70d2e396cb8d8d14a8374b0ca0088290bca4b5a72dc4530d2e11c429c8e5b2e3231025ecc2e32d7d2dee1a68bd90e1e2dec614870f0d6e5beca0d8c3ea89708e4407541b88a61a5c2388c3b0c2e1b9440d92d71cb7151472d4b8784720dbca2592b5069d2dee34b82e317be2f445ee8b658a72185cb5a86e4869b2f645c48b7b168a0d345c586b126fa2d921a6c4530a721a5c3878b870c2e1b9440d88150f9a53145c2834d2835531622994970a8e53121a6cb650cd61f3420b862d2cce0d343f6572188a2139c72b92d6ae3f47ac1ab571d8bd60d5ab8dc567240b0dfc17186d708a6057c3eb851b0be217b4902880eae331b4440092d7104e206ca285717a3ce1cac40a466f85c6139c22886b70d2e0dfc9fb8e570cdd1f5e1bf82e302be1f5ab8ac6b12541500636a86f310525004413571385ba0c12b88c38f24d9519e1c28637047a519ab87c7111a055c362f7880eae174b5c3e88512ae13533c30195beae0f06847b35705904e47a4a61568d8fa659be20b968ca8431b4c676930f08a6057ca1086f70a3659bc41457038c0a09eaaddc6350c3e56eaa28d4510dc95c060b3841f0a615bfe31a856f0de55b8e310827aa5930b1413d9469282918c6168862125920914b7145ad8c6216b2b02c38706da0b74b01960529615bf61c296c6adf711c414e44b98d6a139c22887c326f612e2a25c36f28955be62ba9496a4b34964b4856f78c2a1faab7ac189031e02540b7555f8452557ab5ac8150f9a5ad2b79c383100d5bc60b78184addf4f4437256ed8cea48cc18956eb8b8230e2b74d46905555b9e41487e0adcb30dc2e58c3aadc751a413d56e187aa103432c56df8c1e107420f954f00695b762a09480adb71b1c34756d98472208ab6bcc410ade2fe2b6ac54728115b4e23385710a615b46307852ead9f010c0208318a99f1b1ca6756cda19641040cc8f52ad971a0438454058d925012b64c15f0ace508428a52f58ac64bd2a00d2d724fe5002b63c63724d931ae2b68c6aad8318dcb6054b9a9722052a64c78f10525322331c5ef0cc55b16b148826ad875b0c639c56f0ace31cab61ccef0aca320ab3bc15f284259dab60c63514f15afe5e88bdf17c21ac4b5ec567270d585631f9614ad77103c284529b8db6191494d56b982d24f9ab5bc4751035342e0fb92f31a155ad65e8968717755ace17496a6ad633dd4831819921d55abe20683d4ad5b4e3c61b56abac6216c2b54ca150b7a2862b53c39726811cae35b872aad4714d4b5156a58c82)) (q (ReplayFast.packedGroup 6 0x4944d54a8d8d6e0ccc2de8329065634940fb812528623382541c47707ca53da50ac381150649b2500c351187d267e347810305e5211e1e784aa8ffb34146054757847a1ff42f7c4152d7d115e1b78b1c86a30e04171835108ae17bc25686230b96277ca75882723d2512a2f7c3512d42211c296845786a20e0435b82e30dae1d5c3538543095a1c44311899f0a9a4b0c414882723d231144f085990d2a115c11c92d715f60d5c227815d0bdd267e3888c3a911b1534961882724fe47a43ca475786a21d5c42387111821211e35b869708a91ff636b8637047a1faa3abc7112c05115e34a82e30666077ca61836b298a1e3a1a8c3510eae115a3afd43317ed1d5e2e58c2a8bdf047c9e084ab081e06240c681c92bfd115e1a88711185d115617186d70a6a1534229941a86a31c442a086e107021adc22a86a7095a11842fd86130c46473c29796bf0a8e057411c92c3105620a441387e50efa1efc8f4835108ae172c4ef44578d6e1184b5f8239047a0e0437882e32d3a267c50a869508ae26d41bc811f0f3212ac3ab83c10b4e174c3fe4457942a1a5435b83330d9e0ca4b5484e903ee50c45004455a9925a8422a815d08ae14b62e58c0c88af150493e838129d620a43df96a10db21adc17186d70d2e13b42e586cf065e0ccc57c86a92dba51fca5b85fb0a5e14b4227868d08ce4b5cafc8313025e36b491983251c2111561c094eb104e47a4414877d0a821adc17183570fea08e422a89d70c465b742e586ef15e22a343388333065232cc0fb940288ab0b8c1c094eb104e47a41ab82390482090c2f783510fea20a43df877d0dc21adc36b869709da172c96b86cf08ae11542eb85c106660de43cc875f03fa0cb40258715108e5b7444654c98e22304438896030a821adc17186d729920574b5685fb0a5e14b4227854725865a7c41456ad89da1a5c2a086b728fe1bbc33b852b0a8e5ab496154c98d2e150435b94c90bf6188cb5a823913c15ad61c082e30dae0d5c40696bf0f1e179440154c989da1a5c2a083810d6e51fca6485eb24da5ab641487bf0d9e0ccc57d54c987020b8ca648356ad430084605569f8d2e4b5c2cc8c44ad2710d45fd56858c6a155ca575671881e12aab30c9f129862c1a1e2c5d1078958761e084aaac07008465655b9848a09daa64d2bd105e531e2ad92c28f274af441787930faa11642af86fb0bd2146aa5cc4db0d92492258ec6b7163950f69d2810e963b1a4c58f4b15962a595458e54338aae10d42c84a838c6e2a0a58fc2e30702580c3738b1f16f550c636494038c8616ca9bac07f00fa0d1a987c6050b612a0e31a8a82a56b03e4b1952758c7616d290cc6c90c760f942d852058c6e56e2687c38d2c39342e15a94309a0b00845aa4c81866650ca5bdd60326e92c7e40a85eb240249824f5c5272561219e2cf9402904b4fe44f544778c86531a1b3c6c92cc10d36171835680435b94388834d08ee0e4c62080210d6e5af461f4021869a11dc1c9837b0d2e11c4010836719da0a7467786e319d10d9e1a684770726310423b834d06f61a5c61f8c3b06ce14cc371436791d2239c9b8402188ee0d341c88393074a20946148c4108e2008435b8d050a662c7a010c1692d260d9c902818b004201b4b1080b2904b0d341d2847707220e4c35b8d0f190231040b486b7069a0dec34b847116f60bd419992050a662094940868110ce5c6c2de8829104e1df438d83292d5a342a433caab10d2219c30d96d524f548160b4969303120d9c011930e96f72dec1748af69a1f0d341d2847707220e4c35b82d916f632066768d0f19dd2dee0b49377252e4a045bd8533188220960b486b7069a0dec34b88252e2e5c6a412caab10d2219c30d96d510492dee0b4969303160d9c03680b28faf0b8c36a815f0fae59c45bd4b6581fe04ba331c663069d283e1b793df0cc74ad437644778cc61c3423b8a0f0d6e1a5c5b292050aca32025b2c47708a6486450782e30dae0d3435b837b0d2e14e461d86170dca206c40a92d724025c3223bc4771851283e331847724322f745078bd10d2e2d9290cc70f0cc7310423b97050cc611dc1a6837b17c22f745e8969f29d6209c93f943c8cc7198c23b92190e2249d2a10c22f24c949d617186b7069a0dec34b94211a2948663888bde9a235c642ef85e529721b92687c6e108e20a7458fd6ad102a4764b8d8a668cc711dc62086b718525b0c9c344778cc611dc58f4cd18c060aaa331c4772d0a198c1a68399048a0b1461f86232dba47ec13b946906364864680466388ee198c58fc70d187d283e3868bde8cc711dcb428ba7141e198c58f85cb1a0d2c7e1a6837b29d6172c41487c324ea3342331ca0f05c61b5c35b86971a1e34443318cd3089e49d4b8787c10b322002507cc4108ce198c1a6837b0b96341450596b529922c7a331cd0f1a22283cb5a8b2306d6198ab4ecd112dae283ab42c4770e2230fab0ed2750ada1f0cb73447788ee5b92b02d6a12c39543e2b78c7ea84f1904362966088ef1c3c23b8ba7284e3102a62c7770601509e35b86972c0a2bda98cc9cd23ce2b9223bc4770e1e310223bc34d0de20e6416584772d5a20548ec93f917f111de1a686f1073218fc36886b70d2e14cca1382450c424be413b9319186e2e9c0ee81e90b32186c17196230a8e50a441588290fca4b5c23b85a6a84f) (q (ReplayFast.packedGroup 6 0x20a434a86b70b324b5c22b88eb180629c460a85bd18a20f142288c24878b1fbc40940b9886a193200bc7fd298e005c19a8351104a20ac41391e90a221b5c17188290b321adc34a92d70bde18742ee838129860d5c0ae84570c7e1efc00b83350ffa0d442de8907121630546288aff09da11443678c25065e11dcb2b94310d92300c1f29233040618d418887eb078a045408d8183082a5aac0448251017202922f7c017066a0d444f245dd8d2a005c19a835107021adc29f8809078a18d4b304457866a0d442e58c56878b1b5c22786690bde1faa121c6cd0bba57c200bc33506a2090c35b83510ffa0cd400b888d142a20a43df82e3078a23ac22b86d7189216642de92d7089e305427685cb08a21b3c1978c5118ae3094168965529825812475c6b70a7e11841e28351066a2bfca59811f0d5620242558ab5081e08f4abd96be8bdf17c42f743c58d6e0d443fe8335142a20a43df877d07020b8c19983290d9e07dc27684e9078a07e44758cbd1972327cb2a85cb198123ae1a883350d6e1ff450a88290f7e1df41c082e306660ca40fb86cf09d20f1411e853f08c25afc20f8351066a20a43df877d07020b8c35b8333065207dc3fe86cf09d20f14902832b0de20d241cc80c1034a064479e83ab1ec10f1655a8a990b9616f41e2488d8ffa531c44688290f7e0d443fe833505ea0ccc1c082e30d6e1df419481f70d9e13a447585cb12be2a32475ccdb2862257c68c85c11a39223600b87fd08ae144440494c70b320b1419a83510d6e0b8c36b882925ae091460a85cb08a2315c61285bd0c4218fcaf88c51150609ea404c6b705c61b5c29f84612966047c35584ab081e0f3cabd846d2d7e151c2f188092585144619a83511891115e19a835115fd005e19a8351002e090e34a8c48802f005c19a8351048630ca1e2cabf2caa2aea121c88d0ff9090663d92c2802f0d4419a8c3306a21ff414e8471066a0e0435b82e30dae15349618c49121224144158829104e16642e587e523d24b5c62b851108b61174168862106ae08d42f18243048209dc00b81dd0f3e0f142d34335866a115c3fe83810d6e282c29988eb0d2650242ab89d494170cd422b88eb0d261ff41c086b71c220b8c35b87fd0d26115c58e836d066a269436b853b13be275c40494c691d7186c4ef48458a6e276a404c6ab023e166441588290fca1efc96b844f278212ac27183c11089200e9c085908eaf202c404871b23b251422eec4310b210cd635b83810ffa1a4c19a861b0bba14cc70845dd8bba0cd430d85990d261ff41a883810d6e0b8c36b88eb141a4b0c505882b1052200c3ab4a0d8a8e155c5f9853b13fa344440a844f23b24804295926d02ba5c72505c6b707020d443fe83350bba1a4c69288eb0c364f9437894090a76584460888db11be2984310863f048a09ec13b80b103d2588c2de95f1181e111420484770af523ae349861b239e0a7447545dd8d6e0e043fe8693066a186c8e785dd0a6614fc475d4090aae2fda2eed3e5023e1aac35b83810ffa1a4c19a861b239e166469285dd08c252cc25584e30782103c1e7846d0a8e4b0c41588290fca1efc422c5a70d9e077498145dd823e0b8c36b834911c6239461782d10c421774532971b108a20a40e492d7089e28340f58a0a8bbb091413d8277016202bc0f581e92516283219ad41b1a4a115c34987fd07021adc6d68533181a23bc4758c4509da0b4431094250bc61774936882b105220b43b487bf0e3a2fec36785572d0a0cdc19a8591086210cc32c8c9b0c7e4f6c5345425a812155c5fd4dad9b5a506c69286930ffa0e0435b82e3181a13b429d8d11089e30ac62282d10c42156ca0493810b22178c21896bf0c061962a0dd41b0a7e30ac6d6c3810d6e36b43fe541ba7ca349434987fd07021adc6d6811f0d560e0435b8c2b0dba1184a5984ab09c6103ca5f96bf0bd608f493688290f7e1b3c19783150d163114b0a8a68a7cb349458e836d0d261ff435b941b0c364f941c08af10a7650242ab8aeea8372c741b68af8a7cb0e0457c85990c36473c9f254038a7e56229f2d3e50a7e2bd29f2cafb15ea11844af8a292e361d5c415495f8c420b44122827b12be09da8e7c54d0a6e5022708c55b281136b60af945c9a4b1bc41a88a008ffb0d4437887fd1403191c3894825847227923fecc3b14022c741b687fd07021adc1a488250a16349416886212cc636b41228af711d209dc13d81eb03d202c4057928b141a159c0af853327c936b6412815f240a299a692ca0108ae2772659d4250a3520964128c28941b047c35593c10956103c04483cf038e00c4b7a4a0b87560c42422d71b240a209c0ae871b29aa0622412c7fd104a0b4431086dd08c214fc422863f048a09dc13d946912be0aac355811f2966483c255840f297e167cb0a495f848a18fca34831b055521163fe8a01163a0db429f84610d260e0437886b706920e6457b86ab023e52cc25584e30782103cb60926d105620a43f287bf0d9e0cbcb0283af03ba07ac0e481c712be186c2d3482594022c741b684570d261ff435b8a05108a210c4d784610a7e1aac08f94b30956138c2078825105620a43f287bf0d9e0cbc188831503ba0bacb118cb30392071ca458089095e130c1138a0d0b7a282a659c4610d5614fc08f84ab0782210c422961f2d7e178c2d38a0a9357) (ReplayFast.packedGroup 6 0x5c41d748af97c61aa43898c431a0a13b4973853b0c8e4f948ed86370d620bd434889c106f649b43ab9285105620a441686cf0bc6187c3b487ab0e3a17242e388af03f20cdc148828b0092032492a88b3807200f424448af916622bc92fc55b2405270614092e70d2219e49c58363276a083c9d189c1071e497a9d1c38b03f244ec290855b2279476e5f18c4a9a3f0d245f192e705ea1a449d18d1b23b6170468f51db8a72191c68284ed0a9e4adc8e881c103861f7499991db0fa10b9e1738714a84b27f42a79258a8371ac45c3530385020e625f1cbe31a09480e2c9859102820354ab34be397c6480c1a49302a4072f8c01085c117192f8e27692e70a76480c5f185c127f62eaa5f1c4ed25ce14ec5f193fb8d2219c41c992410e1e4e2c30296ef0e12207c2a39440a407480c9fd85c1175233ce38793eb19e54fee5d58cf127ef0e4cb5c53ad87264904302870897c71c3c5f152038a9e13b4973853b05ea1a4433c91d10fba4ccc06a81c10fa220548ed87cd0b825a445d5815d27591f46229853b28b64ff490183730fa21e643d5873d0f4a1214240810b07f652a28edc453103620543d587cd09024b148ed83fb087e1064b3c53ebad721c1c9f4c6790cee05a4940860f0a614f9653493e323ad4e8e35896bd25cd4e5631f8b678596196219ad2e70aae4f8c5de833516cd4e1e40a91d90ab64a829c2c4c709fd4c0e3878b8f97c600845c752ffa9820c42973c6a918914b4e06d80baa58718d42b186f28f17105c3c5523f8d52316a902c387071a2d1a8ebcba900422d5a744cb9300422f9a72bcbb31c5f00845b04d218b8216ec6904e118a761a7427686b1270936b616896e29a4b128c0bf84a89a3b1a7c9984d11abc6596a66dd43b28f9330604d816e997b1c3c2bc4cb98ade4a52659c22525c91e2e31a878a993f10d430b8591102e1b9263dc6b10de5303e29b938e970f15349c34b2b8cbe1b9258ec22903aa0a4c103421384264b4a55ac40f008a014406e92cc955f0bc41b44a99827e03c4a1e4a8da7d20dc40ef8a83a98a206a511c15d27e528560689574941f047c35593ae941b4b9caa44a0b81de1ca24f7c68b2dd916b635c85ac92bf185cb2f430f83a60c3a484c04d2955241634c9394911b0b14adc48258a86188c8eb47fd82761ca2356c5bd1a3d17be0ae81848bbf1c1c83b424386d6288a010c243004214ec2f7870f0e1a1f5a2cec39f0625090e121870f0bbe11442ce8c210b963072337c1d5041d177e35b876b0d2e19bc41285df0dca206c3e186d705c633fc3d584850ffa1ab401047fd8d6e1a5c2ef86e510361efc36781090ffa090c2ce847109fe2bcc19783110b36336432086c5111a16ca412c6970cde1adc36b82e30486167440087c100421ab434b92d710361b9430b87678e1e3082337c76b0042167423884ff104a1d9c12186d7120a151c383866e920b1554744476780421a5c35b82e30dae1d9a475c547274d20962ce882518492236a60839506fe395a412c70d04851fb62e085bd16551dae2768d048ecf20043e086ad8aaa4fda25ec04f009612f22cec5ef0e1e1dac2f785710b3a14ccadf841f0d5a1c340608021088614ec6018a7118ae02dc2ac84351f151ab62f7876b0b3a14cc1ca97088b3b17bc38785ef0ed615c436393a70ece1b8423386dd08e21adc17180210b3a167c3209497073e0dec3f6861713fa206c3be85b32d4a07dca6083e5065a048c26d85090106054c103831103ae1ab434747ed8ed617bc2b886c7274e29b4622823d05c61d9c3b585ef0ae21674a4b837b170e0e8c32086c7274e1b5c2cc861b271e205490087f502ba16ccb6994c10bf6105430782770fda18e44f7459d8d2e1d9c01084ed0ffa17bc3b586b7104a185c2e589fd10361efc36785d50b820cdc2b886c7274e185c4fe88152402206c3d586d7155e08f431787f502ba5b4c20a87ed0cd21674242848101e2042c39f87a7078d20967178c448ecf17bc387876b0bde15c438686c7274e008462b85ef0d8e29c41bf823d0b82314432087668faf315c2e58c488ecf13b462b8c030b821d9c62845ef8486005c2f787d70041177630f8a0e8487008427685ef0bba1a5c00b86b71896317c30d938f141e206c40f89e70f7e1c7416886cf180a16f42ac8c530c76090a3f7c08127451f5e29d8c5e8f8b48043fa47b58c2e1f123b5c7ef0e1e1f5a216c6410b665a940fb83d7052210b43da876a8faf1fbc3eb84710e1a0a723ebc7ef0fae1b1c34b86b705c600842768825111a185c2e586e5103a206c40a87690efa48042e088eb19e219042d981f7153a0df411e862f27d61fd2475c6170dca207c38e86c7274e151c2c8843518e922363eb8c2e904b209444647678c5e10d42ac80b70ece16440fb87df0b721ecc9fd47678ab202dc2c882910ece1f6a446c7d71865209638687ee901f1b6c363868f09c248fc404c14d29c91f5e3eb85351a091fbe00b85ef0fde30d23fec6b706660db4a2486ce8fdf005c3eb853918bd1f5e22986970d6e0dfc3eb477985c64bfa2f7c7110bbb005c62585cb18b114463bc832888af0b1caf843c5994613a464a4351a3d249fc6594241858e196200bc3510ffa0cd400b824105c60e0441391e90bde08e400b833506a2203c6194017866a0d4435b8017142a14442f78239066a0d4400b86d705c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2fdc2c884350e1e30ba318c23b186a18c411d828b0c3608d41278a730c66301211dc16b04761f642ad8d0491b314e49c747d984761aac3ec823b0a8e05ac355856f16c6005c9f48bb490e3159c6514865978e005c5b847d98ace15bc630426584ca033c131450f8f9a4dfa224d6a308924b0a22ec2552ca6062a22dca9527c62f3a147c53302d25b449f9423b82d60a3c682823a866f005c5ad42e7802e26f211dc16b0476005c5c7423b84762f8a172c63b26f508ee35586a90476305211fc32f03ba596211dc3370d564f8c53087d90cf24ddc145816b0d621f649c5837b0dee209c38d930924fe20ac414962102ba0d2431b825902d60a2c30d86b10da6166435582f50d2230241b98799169e236446e823b0fd6143c20c841b25ae0b94173423b8be208ec11f851b08b6117438a47d9851e1aac4fb93e302d60a2c30d828f0b321aac33b87d90a662a2c35886d30c6e08dc379882b0fd610549b747d9a7c60a2c30d86d30b321aac3ec8a61283e08dc415966f17e51f663558c08851f2de414787d90d521aac299829d11b6237c9b847d996f20a3c19b86a90d56305219bc16b0d620a2c35586910c364e3ca048815071e4764b7f93e314e90a3e19b828f16f24f8c3ec816b0d6213b414586a905ea1a4443286f7105220b43d587bf0e3a22cc36785d10ba6480c027804d10e2580449048658d520e3c52447d982d613b4358828b05ea1a4433c861b153a2e1ca04938110360dec1c787ab0f7e5ae49a088b30d9e21943ec4813a362067c7c7433796f21aa435585330a760a7433c81691216241c8e99280851f05ac2768b790d620a2c34894291052209c3df871b0d9e2a74197828f280e14cc35486ab053a242c9b8428f82d650a414585bd104e1c6c54e86a918a219c4354816b0d2213b4358828b285220a43df85cb104e1c6c54e882d0e3a16442c993e301aa1eac45986cf066e174c2e8874b10561da46368a71071a02dc14781f7064a16cc0de860514450a3e05b8635071a5804409828f009e08dc64d4c6d916624849684b7982d60a2c3548b792852005c413871b18da2a745d84c6d82d62de400b8be38d562e825bccb79171f1aac5a74b7996f2209c38d828b153a1aa45af4b7982d61ac437b96ff070e2d0a333c3870ccd2d9e1bd93e6915f156ca0f416b915e30f491f828b0c3605ac4fe881523b2156ca148b5c95631db437c416b82d6317254ec61b13f929a694083630c0a0e8c32c4a5986de2c7a4a5d15b1ed60a1489b482f948e0e0452c47e782ba105429746678df21bdc2f5866682d71c3c0b545f3a57a20bc94a416b8d56304c60087e70ade1aa462d828b18aa18540b589fd187905ae3f38c550c5620548ec86f30d7a1aec5bc87e718aa18ac40a91d90de61af437c85f306f64aa433c8671070e2d1c94b816b23c64ed45ca88b70c0a5aaa2f9c7e718aa18ac14586150be61aa467d8ceb13fa20548ec85f30fce1bcc35e8b8088ab1af422a45f38d56304c2f9828b0c361f9c8f88c008be71f9c14585990d5219e46978c910c2a252c5f693e3158618b4369838f14d259140ae96212502288411a82b50be529a63ea882d27f22e6a4a5c5632ced252631586f8922b114c29c94d0904708e41b78822919f5a34b4348cb886a27f440b91f68fcf1aa462d87e7115f1aac60947e7987a31543f3828b18ba0bd4618890111fa186c4fe881f0e3a14ec2218c010ab210d42ca91f70b9e16ec2e681c30382308c62792a70ae21e1ca4b8341073e460a3f3cc5d051617643f3969102ba057c5d7839327cd1f9e2a78c3c8fa349644fe46338da2166429c966f103a4e3a2ecc5392d310a2e1458c468b8f1af458f43358f9a48048ee428b85161aac606428ba5ce171c3588d050516185c9c389fc85171f4453492e70b8e34142ec89fd0c260a2c3e887e70c760cd435884ed0a761a449c0859108622d9a2ecc5d90c651f6611284ed0a76164420192028c6720548ec87d10c65176634885c70d624b9c68284ed10361efc36782250a761eac459881f0e3a20548ec828b0b520cd470886f30b22050431a80d5080617643ec891500d51f9e55893e3171d1f462e386b125ce3414276853b051619c431b87d124da20ac413882d0ed21c6c38e89fd0bc6184c30b855b0b2210c492b8c448fa30e3c2e346338b8e1ac497387d106f618cc52a96b92d7a2a723e8c6b124da18d453d4633870e171a318c37b2481171e2e38d048b93185c4fe45c7a3ae4b9c62585c7102a27f430b8cf325ce171c40a853b0d221f6c3de834909da0a2c62582f508a612142e485470b26164409d87d08b8f171c2a38c4b051617261c994968b8f1f3427692e70a760a2c62586410d2219e4338839306c61c3c9c5815d2dde503c40d881f19e612e438e8591086a31d4a678c6c8b5b0decb5c428b98864f9431888af1a0a1a449738be30c8e14ec276828b189618cc359971109da4b9c29d86b305ea1a444158829105a1f9c3d587bf0e3a1b3c2e485c70b5a22cc92f45ad809e01342d6428b8c661acc01081f91d12232c467838b25121d5c2e485c7250a20ac36785e30c3e1da414548af97c61aa43894631a7ca4b9c3488d1f23b61ac431b88af19e225244a58b7d07164a240fc882b1052209c3b487bf0e3617042e485c71a0a14ec27689fd27fa1b3c2f1828b866e0a44318828a9383) (ReplayFast.packedGroup 6 0x31b62cf91851a45318611681ee8e6b1cd46eb4bff9bfe16947334bfd8d12168433a840f094e0f4a506cddf1a92370c066813b14192fae13d8be9a96e02bc93b4be39bf216947304bd981fa555a5eac2fb05fa44925e7c2db06512e665cc8c3c967b2cf459785bd166d2efe0b596cf28152e666828cb0971f10442844b7f9a0a30f2493cd05124d2de6358854d0a6a1a5c3b5850f29a52dde3b586ce96df11648f04b67a3963e3c21291c496c71b1c2338aa0963b01bc03985070a121b1c22f8aa092df18d463d47658c821b14b45433f92de0cfc3b24aa180a6015c27047658eca156ca8747658a8e26444c6876494af1a04b15496f867e2fac2b78bbe867f295c1c9833e90cf015c23386dd0d1e219c2d0927700f60faa19fca57067e05a4182496b8b06439a19fc33f0ab215ac669433f867e1554637433f8a8e25ac4b7833e94af2efc2ac8bdc94a30e1ca1191eb2439293e07b93f4948b015cad749458252251251ec0db11d74dd41d748d9871a0e3c52348cf8a9e156c67e476582d258f219fc16926bd0c16b698603299d09960a5943484c7209c8f488290eee20ac3b287e50c3a08e416e836b0d46077c93082630602099418285a707fe088c19f48b3941e047c9f3839d0311196e1b78239070a18dc32d47938c460924a0e86ee8df7187c5ec455f81764d645ff435783263dda1a8c55f08b21e4c1a88357104e17ac37d482388120fb23eec6610dcd1ee60b586dd0c0e107cb4a45318dba5a5c29847218c3e208a28bc5650a2d1c562cc96f68deb1c841aa46aba54a071232dc6f50cb61984a32465ba4da196c37a46a987025362348c6170dcd12f612284bc8c670bbc12983688b5b3d9c86e819920ad16767af81992095139e0b5859c897b191495d44bb812a00d225cc6dd2ce5116e3b58d1309ca338a217c16b0086010418b431f82d60ba4b6794d685174b7c667423b8b0e469a0b5c23b02d60a2c25c85bd17f908ee145816b0d5608ec21782f50d2234142a8831e885f0a2c0b585bd0d5212e4628405b8e7a1c5402d810a8787172c9b2963a863f114435a84e70da22a7429d8cff1036207c3d587c30f7e1c742e888b3097a12ecb1a85d3063e480a11dc16b05161aac68287b9153a1f742e58021103a1ecc3b485bd0c66116c11d8671078615c49d6870f175619049b285b307120f5c0fb842f177d0f0e1e1816b051616f411d85ad18590f0e145816b0d5634143dc8a9d102a1f3440d82f50d225a8c2a783c28fbb0a2c0b585bd11b11ee60b5823b05161aa43dc870f0b962e623dcc16b0d5608ec3548b670f721f740b586ab1a0a18cc22d828104761aa433c86710e1e4eb41c985e10ae2589c1c480b719f214d47ba47dd84761aa43878c8e885f18e405b8559085d18ce5b187dd02d618cc35547dd84760e4c3ee845b05021aac11d816b051619c49d69241276a1c0c682876b0b7a14ec2e58cdd27f616cc0df8b1d2906081a3eec16b05161aa45b185cb19c1116e5b386ab047605ac3ee845b00421c3c5bb445b8fba2d9c11d870f08b51f765b3823b0ce21f742b893a7119d236625c8b58919f08ec145816b0b7a233c2d68a44919f08ec355816b00424fac3878a568fbb1f745b386ab02d6233c46c88eb147e008452848eb85161aac0b58d05153a20543e696a3147a1aac0b58021149d236614586ab02d6341454e88150f9a206c11d82f50d2219c446c96a311d60f0a46cc23b0d5605ac46c870f16fd2366010870f17a9233e11d96b305161aac0b58d05153a20543e68b6315425a8c53f47dd96ce08ec35487dd0e1e2afa3eec23b0d5605ac35496b30f731c3c5cc802117d110fe0268212878714d427684530f5612041e1848511b24adc8e8881502761f743e69333281e0354078810b0e7e1ee42e5843e8d572d9c11d86ab119d2d9e0b585cb05151d261ca94ce8cdb057ca08866d0a2910ce2198c9a8377057c20b81bb0e9249fc8f4851b0cda48725b1c70f047529d6310941684770a2c11d816b097216f46294a69862229260e88256944700845b749d78ab231f225cc23b02d61aac25c85ad1cae305a2d6c16b0b5a34143558c0b0b5b1aac2d6816b0516172c467c70f182116b62d685590972275c0b545ad8b5a14ec0b584ed05162a7440f871d0b2205ac25c88cf13af2e7c0108b4c919f05ac21a87d700421f663878bac8faf1c3c5ad4633974617660108b508b5b05ac35586a9182a12e45d8802116bd12e635484b90476317c0b5870f0fad12e635486ab09720a7433b828e897308ec25c85d9186a16b4b1089e70d56305c145861b0da216649f18a73046e233c60245d9847612e42d6890d121e1aac60b816b051619e42e58c592c7a151c94085fd1a0a1dac9c7881f0e3a16442188a688b5b12e411d85ad02ba12e411d86ab182e0a2c2ec823b0d56305cb228c048b5b05a461a44b9851618cc25c8393292e151c9c788150f9a1f64b4844b9872618cc32085ad02d60a2c35486ab0ce2525c2a3938f103612e4b5c8c190ed615148d684c326c918ce355863327ee302246ed68313ad18ce14586ab0726525c2a3938f102a1f3431945ad84760a2c355837b0b5a305ca4b938f102a1f342a396b9181218ce31987d982ba4f9a319c5170c63105c5f945ad86f605ac14585ad0c62525c2a3938f102a207c3e6871d16ce0574b488d050ed6)) (q (ReplayFast.packedGroup 6 0xfb473049b98d1619d418a94629317031c0698d62913b18242fb8f5e90af010467546ad8b3e31546908d2889f316f42dd8c54885f1ab40c881931ab10cc61988d2b113a10bc1bd86090bee0dfc1c48a5d09f2215c162827690af0cc4217889d1a560dfc576885706662fba44ec33106f6182434591e289f317fc304859f241e518c154442f913a167c2d1820f066234ac27c832106463674029898b157a10bc703498b9a560e2419844f9913a167c304833106f6490469585a3041e13e47028ac125492276198837b09f217fc304868b0b3e19d444e82a9241e0c4a4c4c25d29952276198837b09f20b1444e485793a62f9c27c85a303e6215c576489d8bfe1824345867513de0c4c8f082a8913355646ee433186622e742cf8331172e16f45c948758b3e168c114820a8f8f26e46ec47a38226013c1fc93a48d5b36640d28d5c8b7f01042d185a1013603e401a43318f8e26243d18e410d5a13e47168875066216fc9828cf28b7f13e42df8e2d10ea226c67945bf8d1638b42cf867506260c549078b36866313e434586751316368c1988a4f06290cc61d18e1b066203240678d6728d23512198c4f91c5a0cc44c58da30746386c1108b3f165e186c34d8aed0b7e1dc4b6c82bc8b7f13e471683a31c3608845278d83027a227444c8b2f0b7e1c9a4c5c33109f238b4345859f0b4619d40258325026e381c105820f0546483490782111ace386c18980c911322cbc65885bf05810cc627c8e2d10ea167c2d183311316381c105820f0546483490780831ace386c6fa955326ae368c0d28dbf29de351412e808d2995262e27c8e2d05ea168c1928da3131604a4041814703e254f24c5c2f509f238b42cf85a30b4203dca9e81f1010e16ac1f58e4490eb014c02a92ea8f471e8c3e385ff0c1217dc2cf86ad1382543443a82c5131609da43ac6090d162b1c51b836d10ea29724e0c6090d16090c9c18875a26e4a02121d1d717e2090c59f47a393121f1c27c868b0cea0c4c43a842f8b4619d427c868b06261e8c0f7808723c227042cf867509f21a2c189920f062a10bc2ff86090b4233cca5b8a5d24ee0aac154809b149e0fac5f48beb03220e946364beb9b3a16ac6d349c18cea13e434583130f4647842cf920f062a10bc2ff860906922fac07c927701360aac1cc89c097d713e43458675062a293c3d18beb09f2167c33a868b0626483c5f4815f062a10bc08f8cfd0bee19d46638ca70a821bba67ec4f917d2057c0108cfd18f6150462f4beb86de279a3d1c4f90c1217dc3d18a1f04f52fa66dd8d97064a36f250fc68b085e19d45f447a3858a0b443d148758b3e483c2ff86090b4601c4028887503de0b1415549b9aa0637524c4c59f0d5a34b43e38abd09f21a2c33a89891c5a26e450f831513de2cde52792ea943f167c50f8d1b0b4607cc97b8b369373167c2ff86090bee0b1413b827b1317483cb7449898b3e1a2c9c18bab1312262c27c86090bee19d41b7836d143e2cdc1628bea90af077c6f947c79c3a167c2d18281041e4ccc0fc8e090746215c3e38be690af381c70186090d164a048e889b91a7e097c42b49b99c0e13e4702868b0b4619d49b78177062a07cc4dc825b1bdd47463458609250213e470285f704b2553c13d936f0d16182494084f90cea47440bb93aea6df05dca9d53339c3a167c4c5898919e62eaa975cda3064a381a973c6090d164eda356c7110d593876140859f1c3a4b0e0fc8c529c3b0d242cf85a3041e0e6470444f9a4be0e7c6958e1d25860df427c8e08a58717fc1d4860924be0e7c154859f254b2af455b85bd158938763458609073e478c2cf8be717561f1e2de8bee89f334ac3458609073e478c2ff83a924be0aa42cf84f915823904356839f0b3e17fc1d4860924be0aa434591e309f234ac5608e1d050a35a40fc87c70bee1c44696836f143e549c13d4d2b8b3e2e4c5cb85bd17392b061be87c689f317fc1d4860924be0e7c154859f157a2adc2de84f88f8f2eac0fc8a5c8f47167c55e8ac10b762ada27ccd2b173a07e4562410f8f4613e43e3872f021e5572693d2a51cd931b694b8de08d5b31b42cf8c550d5a349a95dc405080639da95bc5a12a094a962d58e0ea52f16ac6ea52858c361a6cae2938ea4c70ffc2028e64a4c337dcab08e0aa4bf167c2d194e2a4b3167c2d083eaa4af097c1308df0a47f35246a7847d1a69480e2d28dfc991f323c7124cf38c121a2c67951f196c2305c62e8021176547862d18c60a3bb375c12d8ddaa3af475c97551db8c1217dc93151d786e20dbc57651d18bfe181c34585f715da227caec89b8a30b16841e9515b999e345289bc87310ea575a892cd3b1bae09746e9485790ae2154aeb50dd84f607ba7b5cd971ab606646db4f5f815e09f2744cdd31bb20be46ed4e5784524a0a697d55306e205f46fa8e1b04ba3512691ce271bfe09746a84d1f843a08846f84d13878212a228bc4170a2d0fb62cf85a109960fb267fcdef0b4a382a67dc53b182d33e6290857898df126c6374cf3abae4a02678d5151ba533ae0be81712645338ea9c8dda9963167c6584ce18d1619d418a4cdd807608749724ccf986a14dc6204c7b8b46168463d4cb1965e16ec59b4ca382864b92647cd7f08fa387a63ec5f70cea06043774c6d8b3e31b263dd4ed24f931be20795c298db31b42e585bb1a55) (q (ReplayFast.packedGroup 6 0xe746e1850d0c0e1a24294800f1b0e182434585f70cea05f46ef8e4325021bbc2c0894717a233b41b6834b06de2c647288a050b7f0e7c50f439d801e361c15f8d6b1cd205c40d08dde857f01442df42a98b3e16844114067801e361c033817f1bbd019e7348067032e370a0aac26104be37dc8f08e1e80cf003c0bc8d86801f003c0aa8e330212088410e8e1f137237da007c00f1cc60554719813d00ce369407782a902161cfc15f875913610afe02581551c6604f401c873f2a6a4a9a033c00f1cc60554719813d0072014c1ce87850e7e27040338d6b00921c8c3aa82bf1bee0bf4ab6810b1b8603b400981e109762cbc6a444bb8b46168401f84ba857f003c73189c1073a05540338d6b02121a2c33a831502aa04244dc8e1f009238cc09e80390b460c6c0f98e0b04b20afa033c7850e7e014c0aa8e33027a274c6fb804317b2370c07880670215274e3c2873f13a6387c0078e6313820e7402981551c6604f401c82fd2ada042c6e1800700262f64391803f0eaa352412e81e093a7014c0aa8e33027a04244dc8df705fa55b40858dc301da2f6403b81289383035c06a8e1f075a377a3c2c00f1cc61d643c289b181ae032c5638e1f1ad6382c4d4c2290f330a649414785801e398c1ce81551c6604f401c85ff0bee4a9c027804d009239847058d6b0f0a021c20592831cca0a643668e1f0cb2192c62a47858072003c731839d02aa38cc09e92a7009e4964730439d87e210041fa89c11cc9003e0aa8785001e370c07881551c66089409e80390b420aa4085873f073a377c3cc8e1f01a6065c0c88e691b4a51bc7308831809e0fe4953479982aa04244dc800f1b8603c4719813d0552042c3a087890e7e1d64112859f068221d493086570b96546a1cec3ad1c3e0e746fb800f1b8603c40aa8e33027a0aa408587410f120894418879904b6390a3ccc59f13621e644d94831873a2cda3ccc1551c6604f4ada439d801e370c07881551c6604f4154810b0e821e2408489b90636387c705921f06420e94728408f811e033c05442a982aa019c719400f82aa38cc033815502121a2c33a800f1a920aa46fb83171c86543413089a48553003c0aa81090c1217dc2d189b913a609ec0f9400f801e05cc6ef400f801e031c560400f82aa38cc112800f00cf0bec721400f82aa38cc09e82a9157a39440e2839d0e621e643b88a0d07460554084868b0cea0c5c6fb8e33027a1a2470f8b37001e35240bd8e670956390c12d83790a7626a2007c03904ba02a4a3b8831001e019c3914b378c1217dc13b4a0d82aa04242d189b91c3e274c0f9831b04b24c5470582bd05020a149ac8d6a93a705543c2c10919c10e760aa8e33027a1e1439e83410216044c27680ef1cca558c6d242a982aa38cc3a782a91bee0e7417a89d2873b055471981091372387c110813d0072167c2d185a103e2021ca43839c93a705547198109055237dc4dc8e1f04421d3c3a6872f027a00e4085800701de1c9c4e98da485531d3c3c2874d0eaa1cbc09e8039043a0bf40858341000e004c39385d103c5055650681550552377c1cf8e51157b067c56042a9957a387c0aa8a0d05524b540b98e431a92097c06780a9011a2b06af98d6a957b0554154872f0b462af46a4803f012a50dc6fb8e4305fe05cc6ef813b021603b4077927700a6369255ec2a925aa2af45608d6b011a02a412c91e1165e37da560cabd15820aa459b8df7074e377c09d9477165f09847214abd819a2af2560c2f529ea2e4a4b1c29b26b105564b18ddf05524b546e181551a922b041d38e1e9583033c597954692c7370c09d896282ab370c5608be71c3e05544b1ce4301e20aa4397810b05ea0bfca7a8df682ab055450680e5007e0aa43aa813f026639946d284112442258c705822f1bee390c12d8d9297cf283401f80f105521cbc1188be7021604fc0998e651b4a10444b14be78b4650dc5c9cdf705fe390a560cddf1b8651a40c98d6a941b0aa43aa803924be382c0268ac71582387c10a8b931bbe04ec5f38281050a35aca938be91726497c7058ac11c3e08540269535007235245978a0c97d32b0470f925f1c1600e402682a90eaa2b1c10a8b931bbe04ec5f382851ad60a049a14be79cc6192ca9a82c097272b0470f82a90eaa497c7058ac725aa04243448675172635240b98c7d0302399c255927d05392e4e0568b2f8b46096412e945f1bed2b06154875524be382c56392d5158235ac5c98d49011a02a412c91e1165e37da5c9c5a3286e37dc92f8e0b05521d543978e4305fe364c12c9653012a370c078810b02762af2560c2a90eaa497c7058ac7166e2b0259fc2ff02152cde028823105524b542d1804329ea07bca1b82f504b23524a3b95470266370c5ec8da495830aa43aa925f1c1637dc5608d49165f390c1308d92958351645608e42958f398c2d180d70196034470f8d6b1a9250dca2c8e431bee2b0612c8d928553497c1544abd874e377a1cec3eb1cc10aa67058abd1b4a04cc10c804d00720aa406187232a6a037c0738ac085532af46d285ff0c120ea45638d6b073a394415481a726b2370a563c1b1073a394255ece0b0752387c10a804d0072274c563872301a62af2563c13b157b0eac6ef439d957a0e74560cd6b0332377a55ec39d1bbe064499e8dc293df013410c872293a70fc493183f91383) (ReplayFast.packedGroup 6 0x100c0c38c6f1bca0c2c6eb87350cb203cc06b83dd2bee366407b92770126449413c8a1929c616849df8c6c87bb035c6378de50f6e0ddc6f3858908810dde2d0952c8617061c6378de51bc60144022859f0b4616844d48dd50616034469d8093006a03dc6cc83a91bb21b341928b95249231b2185c0b51352061c6ea804d18de37946f184031ba6087c01d85a106164a9c3e483a91bb20f4c23884a12bde16246f3430b98de37940a283a91bb1061e6f184031af20ddc69d80d1030e0c2c09e813f1bb22ad46f2430b816a374c4d48dd5039a013410f803b008a1684391872f061636dc1ee9470861726a46ea80dd00a2026c5ec8d9912120c9c4b18ddc830f378c1bb8d3b01a235e420180b51ba6087c01d8051008a17fc30485f70e6a19648928279109e061c5ec8d990b420f741d04187909e34ec6bc8db72a8e1cc40c387272a120c2a1bbcd790b420ddc09f8a0b1bc90dde02885a10b460114049803501da35e46f180b51ba6087c1bb80d71bae26a46ea81cd10ae042c39f875903c20964a2c4857875253ca1bbc37700a216842d18045012600d40768d791bc6100c05a8dd3043e1e661e984710e510dde2d0804f277e378205ac377016a1cda079cdd90d9a03ca05ac377016a376495b85a318de0afc6f286cd01e650dc0c54377816a376495b85a12a12379436680f32a5a26e2079c5ff0bee1cd432c8c54816b4adc6f184030b46168411794f52a5607bc17a8d79007228346f2813f0e6e02d4a1b83d3079e375c238840706ee035c1118de1009e2a6205ac03904b2100c30485f71a7609ec068947713de1e646ea40a5817a02fc04582810e1e0cc42bc88571aa638044c48e288123003c05280f3001e0244ae1840d010e02d400789cb0bfe17dc1d595bd0b3e168c67081f12aa6084e8d284f91662172c5994091801e02d450289cb0d12168433a8a0d094e05d40c083cf010e0eb404880c501963532048c5a30bee182413d81ef0b3e49241058213084a371c7078e231c8e3534048821504be0a14a6542138092352c7378d891c1a37e44f48e45006e100409f82ff04c2084a506c5a11417103c1e74a05a56e003a30ec61d06de4aba4f8c3252949215e2ab96c281e7167c9248de1084a03ca052c00f0b3e029442b92491bc1215e00785a12a0a003c05a89cb10ae060439b49ed991227b41b78bbc90af02d42b48d8913d2032c02480450b42352c04683cf0e6e01cc043840f1cde04fc0ba93231b8a33cc07683d308e2150ca3888570e7e096439980a893d3167c4a6d2491cd9029600780a5129a03ca4e5c17f0b7d253695b83d70bfe02d4304859f074a394c4a688751a4e383c158828914f9253672980b50bfe18242fb859f0cb2388c156828714f629f42dd8a7e887b16841eec47107a50e860998a0a81eb06ac1d08d4681e71684a828de2814b003c8c280a5001e0f5c2cf85a30b420f3c04380f301ea3212079c5a1001e0f5c21e80a51bce0f3c04384a11af2150c23895091bca34c406580490b3e168c0798c8d01eb082c63640f3827e00e41fa869b271e4a1440d821f2aea01ac00a80f501e61ec41ee966d07b50296052800e8f0b3a1425a8db08ddb0dbc37640a58c0e02d40658049008a182434585f70b46168433a87850b7e54240ba817f014a4a041e983cf0a8601cc043803501da215ca86894d04f5215e238868b0b3e168c0f794611396215c6fe9575041654da42bc8571c92087caba49cb9a6a360c6bd82610f76261e4f8836d139525361d383148f0b06044a6443d87ae02d41fa800f0a661e142df843c929b05f439b485785fe1eee56f8b0706de269a39bc6890b4219d41e983cf081e129a2dfc5a107a60f3c0398bfd022e215a21ecdb70b7e032c2d08d3b079e0234055840f0e6e37943dd8589087916fe29980450bee168c2d0867507da366437785bf124653b40d981b11bd656946ee45bf87da36640bb8d790196168c2d0894d29da16fc29c853728fa5a6c21e494d8b3e015463689188b7f376c1f68d991222575c5dc836f06da06c44f48b050b7e37723c2c5330d12181c0ae852f0c121a2c9408b9f02be2fda2b4c59f249112ee6348568896339cc25d84b10966369a25dce6f096e36ba1f6c05301fa12ea033c40b07d9003e0078d87149e261c03381550d1217dc33a8da5141a287c73384a31579055633e868900a6015c26e4067930e019c2638da5140a055402a8e0b130e019c2638da5141a399ca838e61001e361c30386890bee167c33a81710a5e1bbc2d5894c82ab261c03384c71b4a2834733800f1b0e17dc33a8a1f166e047c3c28ddf02fa3524a868e430dde05545c9c9e5108a27723c2c98700ce131c3c24b37930e019c2638da5143e28347338b2f8bee19d455e4ac78bee19d43774ac18eaa30f24c3c00f1b0e562c6d28a0d130e49f40b88a04930f15d4033494d929a25a429b8986957b1bbc14e47858f0a3692506c00f141a361a50fc00f1b0e010463d8a0d82fe28163c28dde93a701449ff49c18cae52424d8c4112a89208e0a995868f0b003c6c381910332370c15f8d6a8eab167c680439d81ee49da033c0670bee19d4377860700ce1d546a48e691cce0e746e1850d0d1214a40078d870b460a7408f878503e637dc4118e4304c22114504482399ca2c640ef8a048f0b003c6c3811f2a1a1d5673480671cce)))) (q (q (ReplayFast.packedGroup 6 0xfd495340658536549a006c1130e5e5632001c1050006003410c925f1c2500360018105001a000c10c8377020a003c95b8091087a383c2c78064887b497c08240a58c1217dc2d190dd1be1019603280610422168c92f8d7d1a7e54dca7a81ef05ea0964a3b958c802b03744b1400d90ae168ca1b925f2a49000e00780a50b4254b4001843d1cde0034048800f256e39dc06a8cbb1b1e00e4a43874e801b000c00780a5256e4aec048859f1cfe00546a7800d23fe56642698471094236bca4e9522801b041419780150f32000c6a7800f256e4aec2b48091001e029495b8e7701aa16841e98471094232eca91872325aa1ca400680aa802b024400780a5256e000c73b80d5020a4aec2d0952d1976548c1e983cf08e2101c2b487cb02f65552001c105001e4adc04880030b1e005406983a91c45005604880030b1e041400780a5256e4aec21e8569028616843db80390e4601ac39787b107a611c427b87cb2aaa00540bd8d4c802b39b4b06949d022600546d482f507be1d8c69347bb89ba15d23dbc0910006003c05292b70b4254b4a91410fab2a1c8a001c0a5001e4adc95d843d0f6e16841e7807307a6128423881050122050c022859f0a8633ccabb8d830f76000c4b988c712ba25941b685bd24be043a3ddc56919451ede00792b70122035406987552a62388ca9382c528b11d3e3a781c501211e6601c803b006e227469a4569a4be1e1227bc4af0122050c00792b71cda013c25a8da9029650d46e387cb0f6e362a21ec569001d041600780a5087a041404887bb256e4aec2d0879908e2128427b8e3b1c6e350c6c0858f01aa00e41e784071c6a013c9258723096a1cbc6d0957907da36f227bc0a5001e1e642508471087a041404887bb256e4aec27b89091cee363c6a780d502f61ca40788dca92131a2c33a86cd187a163ca918e47062a0bec57e44f7801e16841e78407256e02440278e6f1cda163c27b47cb81e21ca23ccd185001d10f630485f70b3e168c1088225043e08646f98e05245607ba082c00f256e041421e8091019a00dc3dd92bb0ad256b471a4105887a003c05285a1020a13dca968d8e820b10f404887bb001e4adc95d8569020a13de3668c3c820b0414737443d81221eec00792b72576167c73f83772a4610f471d8225020a39bc8ff959909a611c4a4e8dae820b089404880cd006e003c2d1804f290e1c8c398872f230a11c4b0681132bd2003417a8dfd020a02a221ec091001e029495b83772a4639fc06680370f764aec2c78e370d9a08943cc8521121239b4027806b0f9610f427b84af0ae92426048800f0b3e47fcacc84d308e252746d447998122003c95b80cd0b3e55544a680f10b42013c3cc4377801e0ddc052489d9a7a54ac6a14845844a087c71b952b1bf51ede25784b52b1636a21cec0530739029600792b701491cdea8681f28b7f034c0668d4087bb050c09a8dae816b064469c40a58122003ca8892bb131216fc0528755016a35c46af87b7113902d6048800f131216fc39b80450d12168405a8143026a2b1c73b8dfd1b5e014c917840707a639bc9e084251c9233cc4f68aef03be261a05ac091001e26242df80a50eaa02d495d884507ba215e10f8223075237c21eec00f131216fc1ee80490122544497243dd80760f7442b81771b7122760a1803b12111cde02285a107a60f3c39b8073022e227493b4785809e0134706414f8f0a39c2052c00f0b420f4c0288091037e003c02286890cea129c08b82bf014a49da05ac00f131216fc05a814e9313021c91745bf8d12168c2d085bf03e1053e04887550f764aeca88800f029e35946af822500764b943dbc04f0ad235b20a7c7b701221d543dd92bb108a053c4c489cb1b720be46df49cba57602443dd87550f6e54444228989009205dc42b8cb2931301246de8df3043e05dc01d87231a864b54ad947bb82861ab60a08e3a829f01243db80910eaa19d495d9511001e011430485f70b4221143dd81770dde09f40a783cf00e6101caeb88570d5a242610f92e48d5b37ec6fc86ad1be9215e01d80371a7921160c980908f93084494195368f7706645278d968f6f1cdc007475581aa5532356c4250f750f7601c803b1af502d6007922f016a2ff21e1ccab0b7a32a20c3cc3d1a0a2c2205ac00f0b420f4c15f8091037e01442d085a3001e011408b8035014b024c0c54091801e167c05a8091030e0eac924805107ba1cdc0be87b70bee19d4377804518f617fc2cf85a3029e07cc1d683a5014a48bc20686590e261d54356963b078659a23aac59f1a5e1d5462a8a1b0b76285a3aad517108a1d523dbc6890b4254342dfd3c107a5053e344868b0b4619d49e083132b86021c0f740a58e6e05f41ee86890c1217dc2d183ad04f602940f781f3010e4f04ae140a5875a19f41ee86750bee1cdc377817d029e01140288c7b01b617fc344868b062611042068089042216fc38484d70e26562c05284b1160516fe65e844a888317fc2fb865901e50f7606d8c6f061702f4109c093013606320c3c0b5001e4adc2ff85f70b4605fc9178087075a0eac670865903e203deaa980f38b3e084a048c0b50122003c4e585bf2a124adc6b88d570bfe1a2c2fb8675075a0eac6b383150cb2359417d8b38816b003c0488d5d256e02d46e9821f0076014402285ff0c1217dc2cf85a31bc6) (ReplayFast.packedGroup 6 0xa661c382dd06da2dea0f0c2450c46553a02ec5670ade244202cd49903c2013481d8059246640a42d288ee80b30174a4c86210532102402c90728533017431080491e360a6483980df088d0a6602e862100b3016447c41e1a0d2027e203946a80bb012478d804d207652646da8db300ba020406e80df20e6027c14f82a3054a4194308931d0cb2525c02c8b5b071a263a04fc0491e36017406f907301b23adc06e904900fe013481d9499040e0834a6081d50b5e40a413c865904ba0164427405d80923c6c026903b293236d402e809e80b301643259048813f02ec016802b013a027c91a968907d501760248f1b009a40ec6da8db32bea02f202cc04d2076012478d8db31b6a52641848647009a40ec0248f1b053208a406e82d700b20ea482a405984e23adc0248f1b04b2001402c805d28ea013481d9499001236d46d9830904b209bc82d902905f20782184c2992abe16bcaea42a9806e0124a8c429b850a0af214bc3332695019603291b9084a46d2032c429084e46ca009c0b500060f04344868b0b4619d400980651b3206040be81731b6235dc25581071b4611fc0318d590192367ca1b8d9b24261694a9f41fb802e2b8207ad5431ac6032c7114065802602d430386890c121a2c2fb85a30cea03d40be8177030636dc6f386ef0a5e376c9408297286e07ec6f180cb1aba018c08b811505362ec41a580651bb90a6e14d83a91d110a6e57a853915e107ee05a801301ea05f414b817703f6168ca1b8003078205f4678868b02ee18249408ddb0bee19d40c186ef0b3e26a403184f718da04545d58b2906da346214bc01301ea05dc05a817d0d12181c0c1852f0b3e375c06480d71aba378c03184f7022e04546f082972a560c6c3e3929716b10a5e2fb86750dde379c30482771ba647744fa40f5802602d400183c10d1219d414b817302f635e46f384ab08fe03d46eb80c928d2357207ac0b51bb635e4009800307821a2c2d18675286e374c18c80f4852f004c05a86890d16041c03181fb0d121a2c08380130c0e060463e852f052e0a6c0d28dcc8537000c1e086750d1212ac14e42978d12181c0c0852f00060f0433a84ab18fa018c14e8d7283f710bc6db40f585fe33c45854063807e168c2d089d2802702d402f800307821a2433a80f5019e0c241cd81fb0552004c7108dd71b3e389425a8d2500c605fc6bf8c8f01de1ea2031c003052e389a009c39b061207ec15480f5018a02d406180030782167c1ce801310ea0e9c6cc8d5d1bca37546368de1064e12d46ee8cd9053633c49ac952b0309004e1ce80f5018a02d400989a9074e3572009c39d07360c240fd82a9016a017c031806100060f5c1d38de51baa31b46f083b3096a0f7c3a387af002655921ebc39d016a0e9c6cc439d87360c240fd82a9016a21d41ce83ad1bb2167c6f28c6d0d9a2e521cec875075a1f1a0fdc67d0d1207ec26e439b873603d2184c0f506120e6e06880b51bc6033c1d68e228613539c184437780060f042d28cff12da0c946cd4309882203d406780b50186375c32b844a852f11e460341fb8812544a07ac0f51a9634dc05a8d3b00060f0430386890cea07ec0bf81711aa214bc69c8b2f0946541c0d48d5283f703d46a5859f0b420fbc3448003078219d407a8d4b03f6354ca8384a91a6e02d469d867d0d1617dc33a82971a7205d46a886ef053a058c0b38866852f030c0d381a51a8e34cc27b8d4d017e035c14d8d4083f703d46a58d3700c619f4344859f0b42151c0fd84db08160faa0fdcd3501de000c1e0867d0d121a2c341859f0cea4ca4205923f1a9e12a4259829681eb07ec69b80f51a660c246a680d71a8226a469f8d3501de02d469d8061074e26e46a1955313e10c2605a8d3b03f6018c69b8d3501de0f5c00183c10cfa1a2433a94e7247e353c25484dd096a0a5e64c830881eb07ec69a8003076634dc05a8d3b00c603246a080f51aa20a5c2d28d3d074e26e214bc00308fe0f243cf874328f903d605a8d3b019235040ba80f483f734dc0fd80b51a76030c1bb8d4d01ae0eb46a041fb83f6353406b8d41016a0eb469d41fb816a34ec0fd8d33019235040b880f581ea34e20fdc0b51a760f5c061867d0d121a2c33a82bf1a7207ec6a984e10a6205fc00183c10d1219d46a894e70a1a353c2518479192907ee02880410cfa1a240bf844518f610443dd40b5819a031c0fd95311a660a5c69b95f301690dde27b8d4b096a1fcc6a74297819a07ec1bb9531018e34cc4d48d3f09ee352c2d5839b00a22f6414b439b8006167c02189770b4a34f214bc0cd03f634e40fd80cd06ee031c6999531052e06546a3429785364cd20fdc37701aa030c14b875500a2024c4d48e471c1e07ec1cd8dc709420654729439b8b4650dc6fd94ef1b16364c12c80b283f7035414b85a306ee50dc6fd87551352383c0e68051007e024c93b80ed00be018406187530eb21cfc1ce8da903f60fb41928e53073638da1cece47007e0e7459f8d8a87db0184061832703f50a5e2d18377018e167ca3485bf052e35a43a783ed032a356a3a7cd69033635622dfc0c728d2563c27b8d6d00060ddc2d194371abe16946b085ab075235c42cf8d650d9a345a27bc59f0b42523a250c29b017510f608b84aa86ef16fca34898a820b0844111821f0149003e06981c48007003c50680028123)) (q (ReplayFast.packedGroup 6 0x17be49389708bbb0a7c4bf89950e22172c4c6406580ca3dec7be84231ef10a7e3a9861d18aa25f414f85bb13090a7e14f86950c3a17bc44b86232a9e09244698825125a0b7423a838512fa1a8c2cc875318aa181411a9663056618dc36985dd24de20ac414966b25ae1b24228893e8bbb0a7c34a861d0c46553c12488d3187a11d41c2875318aa181411a9663056618dc357966b105617744a446958c3a214423a87530d2a187415a8c548d2b17bc30e88970c3a214423a87530c3a25f403a801900f20b5c020804303be3ed488682fb22160e7c3a7461d8bde1d4c23a801900ee01d401f804300f21d1c1a3861d05ae1a544bc8849111e0ad4199914b2216098476c46958ea61a542e5807900ee0d1c01f8043112621340ef83332226097c764469580ea1d4c00c807905ae01dc1a385cb1126213419987428c3b1d1c00b85ef053e188caa782490c3a1a523a3c7630ea622d234ac6b1053e1d4c23a8041007e25e446888930b321a541c282dd0eaa5b1c1b58827109a47a4412921d12560574b14818d0a82253a2f7c7530b3a17bc3a388b50ec7172c458461d8b9623322f7c04300820c442ce861d08ea18dc01f8851116e234c11b880d075617ba14fc29f120d1d5616e94668ea70a7c38889068e9f0e3c887474380861d3c2d2910a8c3b0104021966307520c4223ac01910bd0a7e14f830191fe172c476429f803200fc021829f060223dc42f8881107218741c284748c3b23b430d801910be00fc021880708eb1ffc4604301853e0c0401f8043100a11d44194301853e11d445a429f860200642ce861d10d6217442c869b053d1876476861d11810c0645180190e8623fc44091e705b60ccc1b8881b102a1ddc8ec83012512077c43547438d261a7c44b466782d647e22cec16b25f511d60b58041007e010c23a801723f220dc40288d088eb00fc0218c55100a21421d0c2db0b390e76950876d27c10e6e90091d90ab6199a181cfb31fe2163c7f9429f8d7a29620f0c04b0741006600c839b03c20e74349829f060611d44548017118a4f8c44391e706e2077c19982db150511d645183030b320a7c00c81e1073a1ac4369801708ea1d4c43e836502d21d0a3a9d3e300320e743a3c01711811d0e444937d110911d68f3837106660b6cb5b4303853e00640f0839d0d261ac41cd86d300ee011403c874310361efc3a38347125222c4447833306e21b3c3bb833305b611d4181847d1c611d1e1ce839b27c624a4458802111991d0e0f0829f0c3e0e7434986e706de1d1c0f0839d0d260a7c30f86e523ce0e6c3a1888706ca14e40b488888e8f4f8c460429f87361d1c14f883e8e8f1d1c14f801903c20e74358836502d25af44204747873a006414f8837002e20ca1cec39d053e21421cec1e1073624b434e8019073a22dc35e8b1f11a61d1c95689548e8f22dc0f0839b125a006435e937d12390e760f0837106de225c9f188d283c3241c1ce81e110710e7648388ed073623fc3a388db1102172c38893e307391d1e47f839b0e8e077c17a88ff073601dc03c834700ee0104021807b0a121dac7dd912305f6446a3a7c03f0086011488b8ee104ba453a3a3c9290b961c444954743a3ce1b9c1b7887c8dd30ab492982a68737239c47f88ed0032228c00b88c127c622041cd89070dd214dc95688e28dd30b6c1998695151a20e497c85cb11ed19b6025933e8bbb155c48e45bf8a9a5c521cdc6a7073514962ab896e854b155c31a852480330a9400c890c87bf01dc020804500f61294a5d84aa873701dc020804500f60f7c22f839a87bf010402283de8b3b166496c44a184be44421efc54309550e6e28385430949007e30b86ea80330064386890680331b841cd84a1008201142528077007e006c00c801f00f60a7c9d3870f0a0e117c2b884ab0cea1894210929b02de06321cdc041007e006c00c80450a7e0f7c2df839b030a05bc1cb96b3268219e434684a90b3a138c1b085472d6614cc14f870f11fe17843498c9f110a0dc441e459d91160a7c1b888428737239c47f85330a7e0f7c2df85dd072e4d04340940d0a8e0104022868d0cf212a42718077003604a4b598075003201e434983470dd21c3c40f85e1017a1c7464f8593073616722eec041007e006c00c96f08b7f150c48343df8a86241c299829f02ea0d9447f869307be232442185dd11550f7e29f83df0a8e15542a793a70d8e24d21efc5330a7e0a7c0ba836511fe0f7c40a92010f9a238c46085af0f2a0dbc41945afa56617c433643df8d260f7a2b7c1ad034a408228ccf4503523c0a286d0b505fe434a259c68d09551286020804508ff19c433f84aa88f71a3425443efa10227e480b43ed87fe5272184c61707dd0a9618483ed054911e60a08fd887db236c18483ed1182008445143ed86120fb2223c6c728ad0fb646988b712e224743878c5500ee01d403d84350a12112c1ca837f07d90fbe2a888ca87db010402291a1234e11f47f243dfa7fa20e21cec8d1004222d2184c39d06110f5e30d861f10910e76386836502d215141b28075008200fc0c7933d2b8d0e6e453891d06662212184c8bd132a24cc9f1889b066601e403b83470082011403d83090a1211ea184c93306ca05a44ad815d132a1a5c9f188bd11360ccc16d86b70a6614644058b76854b22f449989950042235214fc2c52cc5) (q (ReplayFast.packedGroup 6 0x244634784a3121b0f0400149099d62066474d490785d2588401f88ff82f21eda47cc69716ed23de12491fa91db3f8c17e912691cf0ccc35b86ce91b7236c3868c4a91b71c3446d8c5c91c71c3462e48db8b961c443868c5891ab3f041d28fa291a702149d848d1ace2129a466ca0f11970e7c920405b961e2cb43528cb68013002c0048007000a016ca3948c981de2b4a463c6b10a9a1bca331c36d0cc517a62a093a089ab035436784d5272517962f485e52e152316a4a9596911f05a444748c180aa073c43748bd8fc215349bc47e18a9a20b437b854d105a1be431a86bd0a9a20b44a488bd0fc22daa45ec82d103e153429b942e8fc320b42a686f90e2220b42a686350fc22db245bc099016522d645a90f70b1243ca45ac58b0b1e4702454c69f1151228e30d88a2915715b40929287115522c607182d6915715b490348a9807600e41b69712808700f401c876b0085121e2298486914f20cc99e48a38d36169a44ec53f10cd226e6c982ff0eb21cfc0854019803233ca44bc01918f51ee600c87b891270064522488f80324d7a445c0192d55222600c963c910f00649f74885803227aa440c019280921f600c963090e70064b1b486f8032588a436c0192c3d21ae00c95de90d30064966486780324dc228ec0190a39219600c94b490c7006493d486180324c9242fc0192561217600c932690b70064990485980324c8a42bc0192581215600c91d28f4300643d0485180324b2a426c0192515212600c9276908700649104035803200d2044c0190111210606480cf1d4120fe12f9254905f097c12d8ece884320bc1c58385168d028e0518420907b1a24b0e80029073006467987b28bd71b6cb6d45e38bc617ac55886e48c8319143208208906f006420892be9067037451e405b8072016a048c04f012120861748bbe86a31aec1a848198d1a295a0ddc383037510fe01d843e901b341443248078d3a245203ac04f00e91bb630f86ec900b158495147ff82d64852085c13302151f1e0788ad2888f15c422344bd872a12f23a9c3950ea51ede0b593ae8f6705ac9cc47b182d652da18cc16b06310c560b5831480b3012c02c47af8ae22d8a216c6c508591ea60ca967e8f3305acb12477f819a56121e2c76b07891d8e2fd96de87c308641f04753848a4ae2085c0ef0215006eaf6873101560014008801a8123035404846638e3647a416e94b10bc60d3a2f8c01902d214749af441583263c6202ec90f11d2235c02e843511f623c402b8055120616f493a88f480bb235c20a80b70cc60172215c19f0362406a20ac8e911ae155c31a805d0ea620ac3d9842b0be21054ae488a502ba20340b488c28ea74fe4452429b842a4d1c14d4665874a46aa331c861255a230c4528017120513560a181410d9d01762bc890f00ba13544a38913082e198c2f78753252a20a441387bf24fe199402b805303321d56837842520e519964a3805700aa01440298f511e36064428d865f0cca116449b84d909c630f49e588ac8ea70144029874f833e066c78d466380ae015402883ad074a420c153838f10d11356331805d00ae015402884d500a2014c48889230a6e3e3c83c8199036244141d291b08cc7017438886630d2b247c48d85cb122d198e02b805500a2135626a86630bde0eb41d282a721060e341c7885a8cc70144029858d1f16066483945ef80ae014487f8f45084a43e22cec58921fd135602b805116cd0c5e0b583168913131c9e24483829604a409684d50201023e12f808e80eb0fe403a410f806e043a23ac3b307e60f221efc3fb007a03540a0872287af1a4c34e8ca4874f3f9c77d81b31f2d0c4e20889c0860300e401b8ea2853f1df435b8333284e0ca20efc287050a44ea03dcf5b1e9e0a0c7ba407982d60c4a03bc13502823c2a03ac03b287d01160b582ed0631010e244865f090500fe1cf939a803b00640298818803700f41fd935c8033006c0b5801905b25b3a00cc30100861a6c30d801900ee00fc00e8859047a198c00e807700ea0c041b7874f1065007603b8301008a0dbc00e404580ea1d3c41c40418bea181413e403f80ee01d400d830102d60104022853300f20dbcb67868d095600fc29d85ee807f0114020801b02d65b3c34684ab007e20fc0c783a72cc501e603b804306024c2440a920100f5007603b804306024c2440a9201053e01e400c801d040e1de40ef429f803221bc3bc88b680f714cc00d830102d600641ef85ef0a7622a43bc886280ef16744698019053e235403c801d040e010c2de917d175501d6a03801a80871674460801b053e006403b8075008200fc00e804300f201ec23a83d7259e598c10388b106222014159837d065e25e48be862f0d2a25da1ebc83907ae0c041b7847511621de495e88210dce1a4c4be43d787ae0c022cec59d0035177677b8fbf05123f1a180c5dd120d006e00d830111ed1d3e01f8043075209d23a3c69f27c11d0e30b96f28d830df440346a3833e06c480846958d821dfa30ec08d25d1077e14f801910e616f48be886c803700fc02188050bba006403b801b003a01e430e889710a2264c1b88207068e22dc4be81df0252441a30ec29f0c3a1c3c44d461d8e1e00fc02188050c39198e1c186628c3b0a7c42a85dd053e26641b8807700ea010c03c807b117a0d1c199911303be4b3a2eec70d0bb9) (ReplayFast.packedGroup 6 0x47c0b58647278212ac49086cb031e072446a8647023e192c11193b90d1a4f040de816b09562484365818f03920fd4265874b026e0bd41d2878106761e1c3b98abd1d563f0c7f28283057a097c7ef4abd823e063c0e4816b27721a3446886470895248608f93b90d1a05ac2558189031a0fd4a7f8f991f3e069c1d28fe491ab4b6c4ae478186460c9446a474ba5b63e62365c17329fe3eba0dec14101a606fc111864b023e05ac17a84710c8e4ee434681bd04fe1b2c0c28ae103223e7a13fc11303c21d042ea827e8d971ec4507811f28261b2c29f817b044605bc045809b033a066477f8ef91d261c1c12f930329951b2e323864b27721a340df8b03037e047c0c7819928d23bf22d9c19b1df506f69dc868d037e192c159811f02d6191c0de8189030a150c57085b3200a065c0ca907320be1c1c38945b38c8e06fc196c7b127721a0408f81890a860c4438983af0cf61c1c38294c10b662af20ded3b905b21ec40a080d3037e088c3258a0f05660bd4238864702ba2c3c01c811305461cfc3a0872f0f121d341a081c50d9a1adc36585d513de4a9c0278049163e0ebc1bd832d0ef61e0438d874b037a16042ac93e1165e150c4904b2f8c0241b258fc12924ba021403e94b3089a05bc04d8f86961f047c3258647160a110c7cc4b0ba5aa00140544b05a7721a343d88a0f24ba52cc0b7802d15612c0e08f816b031e53fc2554ae1940653fc569c41109512af6346925d025e4f5c92488189563558c09493d7153302141e74a8d8e0e21bcb7a460180ae047c0c78601031126ae269812e8cf70ebc1ca87128c031a3408f816b02f6025425583b510d517e608f816b03022344acf93c08997015408f81c9038e4ee4188920f0d021a3492782270b620224449840727ad0fd60a487b102510446398873d02210a8e09e94a30225005630080150546161c33d8d8d02f2065c6e442a3802a180436e86d91d0236542c7858d1d1a2a3474840158c020fd400a82a31d02163c74687cb073e36d40cd8e5e854716142c38e790f962a6200ac601002a38fc2c38e38802b0a8c55e82a30c023a042c7858d1d1a3a440848687062a00549e28db4802b393c17d813b0c1a17e4464819b033206443a08e5f1aea37443c4801502f638ac13d8d5504be26ac90f42a38c0204ec1fa86db0dbe12bc5588e810b1e3a342658db501de393c56987390e8a066c0cc81271cbe35d419283990546385a558c5850b0e39e42658a99833a36aa300cab10c0237b23e5c40b09960534283467b8b0e160473e43f587ea18062ad8a9887eb19ec55886dd0db237b47408e750b1a013c1fa8e910c020ea471f8141044a151406a8471092e124c6ca8e6b0f96006c6e8817b1aa91a161cc83ae8cf72ac4342867b09ae4b746f68e810b1e3a3255ec6dd0db60a2a55ac2270111180636d86d90c012ac636d86d9075a180638985f90c02196254cc6dd0db6275e2a789d6951b125c2a24a83809a012479a4a7b809e01348614a5d8446089410c912e94b3086411290be94af3af410b8ec094a70bec17f911487bf0124759905d20be0234112959725aa0f7a1b9c2fb06e529161148207058a48ca51ec14119b928e6112968e944b08a41034a1facf60d2c3a0879d06e521c62ad8b7f10e1285e094814b02920eba506d1550c96460a455c4510d7622aa402c4e91009282e2298b78940b0bc440c49ff910e30c24fcc38f071a28ea45ec453117927c65c08c552d022a8a4f5cc630b8231924f4cb7f1815274e62a84351801272e36484dc93832524b8a88d88e3f153438f88c693370ccc0fc893293333cec83f81a5202926567ff908103323c9a4c9c993035606540d38f0293270fbc0c981911e1d15be28c856f0322065c78d4519932615bc28c49939e3a3fdc0d990888fd704d40998fa48fbb336c054429b9fd63fa414d8fc28fa741ac8278f9920ce013c1f98669827a1ca232ec5e5280108de30f82370da2105c31c865d0fd61f4c40e92c50cbe4ff232ec6690cba53421a7c36f0472187c3ee834e931f059412a928d074a062a32dc61f0cb52636206949083db07440f6498b827e050c0a28fa69313026c05082ac930f50cc8f685248adf064c2b745ed810617b24c2cf2120f606647fc480187b220043e0925a92ff075c105497d937e04944ff412382464c2c0c881991e6125e609e81411f2125de89485a5234125764ae8eab019e3f2a4aec0d101ae3a9a0ddc54f0375164e3ed8592905f0b6c35e940088ab1a8422a41d383a607ca1a6c239069918be417895c8c5318bc316862914f9128677484a104b6098476f44a189423b42355c6ab068125ce13089718b4a277a4b6c081010e0b5a4b2cbad12c72e9c21a8b9e92bb448412e8ee68517156c145493f929e24fa4adc03d007600dc766495592aa2f845c5837d155925564aa8a5307162d124aac385070229024a7c38907060e3c5a5494d94ba0e3451c493f926a0dfc1c68a5c926b28944cd836b147124ce35e8328925b17fc407492b8ab2155463844bb8ab631aa179d2df097500ce018803305e50a6e1f9829a9253402c0cc8f32897712ec1458cee8bb716941ff85da924f2d0416d8adc85430a8498f8610924705ac17495cc8b8f1a7c1b685c6923b447c8b682fd1fb9245e19988f8922b0bac0f7491388ce17aa3dcc41d0f71205e2ca88170dd5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d678280751e251e8e79b9011036643423a5c6a3033241023a2cfa507923bda39cc99313091cb69e0811f094a1cb4040885a8e5b118c1e74601a11e42548458f9d21263fe475c804d042e03bc50a44f585d60bb4435887d077d13264ee843513a911d67eb8ee31ec61f7482742bb844204f415d4407827a52341a0430784a24cac15542bba5260af215cd4df14cd052e0648f40824f05ac9eb890d0d1d002602b840701110016418811f00120614004814b000a569c08f82f508e2049c15c864b04463ebc842901b0266062486f8493244a0aea15cc127001200140a581592b4e047c17a847106860e7c32588b502761e8c15c80d928b2224c12c91932346287c85442b993263cb40cc900484ff25fc9078318824f052c09385430916001432382b3073e1c4c0b58a1705da4f1424484cd0bd617fc38441fd86962592093d1f30013052cad3811f08e2049cab18009031e124c9128a6a80130014ad3814b024e558c08f82f508e2192c111818f09260e7c4ae800907fe419c0cd91a08397066c7f24127829600140ac95a7023e11c40bd809504fe192c7d784c9203604cc077947d0e721d140e58507095e049c4b8901b08560c9c7a083072189072e238864b1f5e51f439f87a70e721cb4111816b00e60fc4205840f11a2078487990f108c6119442682b908ea1e040e585bb03fa4312264d56302950c1e06c884284ff05ac08f817b107a052c00281592b4e0bd423880d30c96088c13f84f50f4613240f083f10a0e066c0ce81990c020c1c1cf91a31caa133c8d54601823e0c6430094691efd13260b5811f107a36ac83586010816141c264942a89eb047c7cc811f033613d20e7c16b107a056402a81cf109a234418685070d92483a27ac39f1fc909fe9a980048297001427a85430e96052cad3811f08e209fc91c8a6b8c96088c80d8ec51f5e033c0f0427f8c8e1c4c17a84710c96088c13f8009080a41c40cd839f234d002609d81130e7e00e406981e1254e416475a825f001109fe7cc819b033a09fc7f2474b800a052c2d5c11f26a6061227ad3b3029713d4a5995a7000a047c17a84710c8e192c11185ab0a861c4c0a58a6b0e96117c36393d7013e1372535d01b24723ebc86f908502660aee0f082bb143e25c61cf90e68e97088c17a847101a622d409d874b02261cfc4b890ab032241c24b8c13b007215d43c448b59f3e06447cc414b8a861c4c36d816b029516ae27a91f28297052ca66845f0d8e4f5c1e0800329c913d608f817b012a4f0423184650f02192c9e0845f023e569c002826513f612949b485b705ea11c41cf84f512e222d43d1901b218a43ec87385ab096a0c9c5ba47a38072088c069813b0f4522d645a91be89eb0e7c4b8874b203643cc91c90fb01de12d427a49719f5e25767f2819b1f311e0602a87809243097405648d580923c4a41cc25d12e10fa61fc81e087774da41f483bb095520c61d580048fbb02343ee4789880a161402c92a68f0321ac01a81cf06311dce0d081991f350f260cc819f1f2d08060b793b5109a20e20edc1db015e21320dec0e725b6047c07393cf094904460888159082252ec5814111823e4f0425284632a09001608f816b05ea11c4323864b000a06f4100817503024ee434687871fae4264771916f01e204440474201837a001432586472b4e11c408f8fd705ea435c09d81130e7e1ccc997853f141e0acc3d8916f040205ec0b78ee301161dca100d0d721320cb40c8904e837b192c00281bd07921e040ab811f02d64ee4188868d11a2080406180c9019e3d8c771805104264b840f580b284031e0408f864b000a06f47eb822308e20e941fa84cb22ea413c899947d03c20c9c14187390b861cb41004781823e192c00281bd1fae00e411182f508e2435c997813b02261cfc418917f0c024ee20dec1bd01ce191c96d83c987924f020dec64703791d2e09d8113248a003a1e4c68d2771003609d800c86f33ab4761833b87fe078213fc7071fe106f69dc868d160500160de82230c960acc08f816b05ea11c432393b906221a3419d813d02260a8c3a087890682170400285430016030c15c827f07ea132c3a5861c84ff19ec38994c122fa29aa005c54305ea04f423881130e821e241a085d50d9a172c39f87a70e5e00e408f83110f62191c13f92a713de002c1e4837907ea132c81b849320610de633d94c1201e4974863400585ea088c19d813d08e2044c3a0879d05464ee434681bd0c960acc08f816b0c8e234400280c301920aec225811f05ea0de41fa84cb0c3b18741918325074a44e230ed03506420e9482f43798312437c7a0837926b21b8433d4005837a0cec9dc868d023e05ac25582f5044604f423881130e821e241a085d50e7e1ccc39780390c96191c13f92a713de013c002861d160653fc1fa84cb1d5e40b43b9c25f015118769dc861d07ea132c81a461d8c0243ca19dd3b90d1a06f432582b3023e191c19d87730c3a030c3c0895c8f0f07243a5c44d279e2b4a30ed3b90d1a1dcc08f861d030a07241fa83a50e961e1c3c0d2db0f011e1e7cf81a71fc91d2e0e4811f1f321d2c3c0c44d081a4f5a3b9c11f02d606045708fae8c3b088c08f82f502ea05ec7d78fa91d460c04582825f1f22012c09b86cb1f62124c96d8fad01be0ffc30e8ef48d971014aa5433b8566192c0de93b90d1a) (ReplayFast.packedGroup 6 0x4d62183cfa5217a086458f42a9815a047c070853f004a042c50787b103b6132c52e83f50392071c0df80510926150c00284710c8e0e942fc8713055202241f8830707da3a9a183c0ad01c2001423881e1001640f2154c64701c2150c08f831103d618949dc868719c202b41548645060e02f22fcc0d108763b647698edb06422d520edccc10309042ea348025815a047c0708005004a1ce41a181db07563d5c07590cf030a042c2fc41db83b63d5a39ccf570f621ce40ba83f516d6424a39cd0cf24ba17e60cc904283b706040bd8995219d00962fc81db068602b408f80e1092614fc00282f508e20eac1cf818501d6042c01283f10e8a2cdc484873f0e661e9c39c874b161e3d542e783ca8e733afcad98f36804b0d141a19583011255fc012816f120e07bc33345f983b603840bd8181068a02b42458543000a191c1cf87130bf24d9c50a45f98c8e1c4c0b585070d8e1ce43e584c70baf24b438441db83b6191c00280e1015a28e41fa8b7901a2132c0df83a5054e0aa21f6cfc51f920fb47c942a9815a297408f8a0f01c20014323896505720e0c7e3800b2299076e23882f5023e001432380e1015a28e459b87b124ba175c18884930a8617e433d81db29822cfc099800d14ba1cfc21c82a9161d28e65078543030205ec1d7832d0cf617141cc40ad8c8e55441d480ac942b191c50a8a8c93df00ac16bc02f02dd09ae10b9566815b4ee4175811f06221ec450780e10a7e0eb4a1b81851982047c5a5831127720bac05682cf03dd02b61d6811f16960c449dc82eb286e0614056810b80a60534a1a84fb011102b61d6864705ea047c0708b4b06224ee434082eb074650dc59781850f62283c249853f0a8611c452589ef09f61c4c5b183ad165e0e8c32381331472042c52282d704b202b41358f62826704f409d81332025292e1d6864705ea047c0708b4b06224ee434082eb074650dc59781850f62283c249853f0a8611c427e871314962d8e1e481ce949704c41d68b2f0746191c089873f0e6628e4085816f011629142f68259015202b47504a4582de02843228a45056128e651c83df8332067c1ef904c94730124089872f007248943918a39040e296251cc575274d27beabf816e921351f4089813b2021175e4848ebe8b8b1ce438387e287db04dc00d430b8bae173c2e28d1684d70504089873f0e6609ac054808d1ef63c5411283ec84d73bac1858eb4815b04ec089873f0e6602b413549958326424a0edcfcb1d4e3f140ed8fc892e300e420181e113de40aa3f5c055011117e659b90cf219a48948648fa524763afc09e801a8617089419d426b84d63a545bb8e9c84d706640d0819f1d6e1c1c75941db828208941ff801a839f3ebc9128fa71f223a8c7d6813716c506f64c98995033e066c78040e1823e03840de93c103b61a345dc818e837b191c0de84112676073a109c37f1495073e0de811f01c2191c0c780b125b506f608f80e10f0206f408f816b07562dec9dc818d0d1a12ac46895e70bf106f6070811f031e02c43c081bd03d20c2c412816b0c8e073c10988d10fd605645078a38839f0014070811f0f02063c058830b037a09ac0f480af104a191c4668a39068a0e7c4b8871311261b6c9b281cf151b5bac61e4a39823e05ac9dc87b1075e1a3425588d1079e009c54687128f0307ac1a1831084270144109884c8617047c13681bc83b702bc08f93c1094a118c2328781079e01cc0ed41bd82d60c64188868d02b2044625588d12bce0222070c11101c2036c08f830a81c3044432381bd022203841d68a3927821a345dcc3ab277128e608f818d2ac628e45bdc1c9038e047c0b583ab074a283c9dc87b10d1a2344044957f00ba05bcb84948a96f3001408f84710fba0eac2658a5c9473001408f82f508e208441a187dd018a2de40628a39161f3d5c5878f08818b03140688f5696f328e477b4b77880608940f04b75a8fa044c09f904496d706948214b63844a006a51cc037009256cc398873d167e3e4c7e58fc5026e28e25a5c22d04620c4259fd47d022604f481e47dd9d4e3a6c76e8eb101962c3a21bc43b086e2fe2070c11101c2071c3ee83ab023e05ac9dc868d11a22ce6abf80b28fbb047c0b580870fba1a34aff84aa966f2cdc06680d51db92cde75f80d1219d2cbe5978b39166d2c0e5818f40967303440658e96966f3b140628f40965f033406a80c71d410446597811096634544191915e965f01fc08f885a8223047c088818e963f433c8088b0f88060782582c1b321fd2c0e21590e695c306640ce8f5c821700e479c8f411e0604f4025810b044a100c9d24ad39e2a06747c549d5828204d47ca490d921a45ac2c39164921b16342c091668fd7014406c80888fc715bc4c24111a8b21cb408f8189012a25c4418811f0e5a001417a84710c8e0e7c1d481110fc61b6c55e8a6b039f2af4238890d13aa3cdc80890cf00921fac07784390e5242cc10c81cf217929ae5358c3c957b513ca268f5694d7175c2ea8745001a078480847e38c8e04441d4839f023e001417a84710e2612b4ae7885b29d2030c3f189d5219e28564e985cb2d2527563a58f570b1a3d6a3f1c3a9073e25543a2800d0fc525c608f8915aac60622486cfcf1f9616347d248b59e6e40440d887e29063047c2d9c311122a4ee21e4c3c90b663bca3eec3432771)) (q (ReplayFast.packedGroup 6 0xf040018499081e1234249849b000a11c41db80b1015e0624a50843b075e056442184bd22fa02ec924806107d3192c879901b07d23eba21dc6db07261c044cf43b78c8e53fc00484930936516442d848d013e0eda21bc6db0bea17ec38485290726062408196f4876f0abc36384e10e0e076e3258b0282975604347406181ae052a004c0050c8e076c207849b08e253fc004806104220c1c91d843700aa05640588088801308441e08003081e124c24d86db01c60ea400494a1031221cc52c806f012a0b1413482710c82567430883b7006910de030830729c242ca203c1e11f4d0c061808f91008a25e41764301826e07847d08093087e3e8a0edc1db093611c432394ff06022c7c7d243018c8e53fc20784930936038c42d94a104b20b14166826d013e4d941048a150403406c7d790df2176226c86241db8c8e030c96d81db086e433a0edc3a9081e030ca508499091a124c24d84710c8e216c16282cd04da027c088936509fa082421b81da81570ffc2d2830112410046af68407007a1c9c39880ab00224d72070cebf219a40440708f37006e04dc1ff8200880f1cc4a4f43f7abc600d21fac1d303e60fb62d1868e87970c6c52e437987f64b9219ec25b13bd0cee813833b22550cb63258fa485d710c43258b1e84ff0bec20341e5843a0bf4af4873f0eb20794a2185a5227d0806393808d0e6202aa0f1d22503c2406a0edd36929fe43cc80d8faf21ae42ec86283f928fa078417e8325067a1d02093c04f009a40ca02fc04d00923c1a00dc01b044a087c85a401b8862489400d805f024e076a00dc431244a073c099837903c2006c80c41db9d7642e4068801a824f034421d8ec30b4a30da06cc43b15ed00962189225004a0362078d463045a51ea070c04b05d50366806900f203207342d281e30eb60f2a022c04520460bfc825409b8a1a0bec17e90b681271fc47d382f91f41011617d82fd20490096806901305f24052005cf6103363c2a004c2110fd62962002c0050012038429f83f528d216ac06c400581c2191c2488443040200940708005023e0bd42388045037e06040ba83a50756132c52e860100163f2c8a880f10c3a5292005c11f0402009400282f50bf2002c7e68ea71f263f1401b804b0272042a005c20114ba009400282f508e22dd4397800b027e25c2005c201004a0384002800b22a5011608f800904020094070853f0a86001417a84710c8e024c0bd8b3701b20d0c1cf80450dfe1b1413f8307065a30f400685c11f263f1c7df83271709011606c83430136047c36d80510089036608f8a0f0f62076a049c11f0db601440c280d9012651643c08479068a02241fb9527097a09fc102884d27ae0fb409343f7823e1a0433f831927ae041c0f483f68bbb191c2e2c9d3187911e633d9526818b11e484881b11ff1002600480c507eb0eac1fa44918a861c4a062c0e1001205d40c08201004a001408f816b08e2191c1d283ab27721a343c384cb14ba03143008479161e3bda23cc1ab034a4102180c3010e61031603080c50fb9002632384430011085e3a580ad9e122b840cd87071ea5002608f80250012514c0b584a908be1a349dc8345025600141008abd05ea11c41cf88b50b660f24006874b0b1e3d62004c0e10a86191c38980ad023e08040758009042e0ebca4183450d95085e1cf839525fd002636d80ad023e08041e0800301c212440028abd004a14fc0b582f508e2085c1d79483068a16ac18385b308f21bfc004868e88f30a9c15c8479001a1772004c0eb00122af417a84710d02137453585750b89085e36d80ad023e06140ae83c100060384248800504022af429f854302d60bd4238864706f60e7c3808707072a1c141c993b90f6234440b782d9005a022c52e917d0c4a2ac431487dd04b20c1c05487310e7a2cfc10b8fca8d9700249b2827e8d0f10d446b45c588f216ce3a58f56865b11e4196916288f3161c2c79168865b16148b340ad81c2124400282010a86191c0bd87130782000c1968345073e17140b580ad142d0cb619685c484030ea410043f7879a00d21f6c3cd10d50c063d283ca85db078415482eb80923c0a137c1e10552012478a4201875a080210bc64712ca0ae490e87910ed21dcca2242018c8e0384012811f27720c44175868d27ae50dc4c6853f141e1ec40c28cc1165e0bd410b826f014a0804162809f29821a042db8a151d563fbc77e8fd7006e0124085426f965e0c0477a8fb11f4e01244c5810a842f00e408f864701c2150c0128ce127720c44175868d27ae50dc0c2898d0d021a1c3d88a0f0a7e05ac17a8471165e080412c82c504de027ca608217001a04ec0898d1102de1cfc016808b0e660f3c05480850b6e04a43898703061628543c48eec842f2cbc1fb8a7b05da044c154873f14ae1ccc054808d1e6a085c79c42ed931604f486c42a9807254ba100c11f169616ca085c2250d9502b609682ed0bd502964c58478804b191c22180ad01c2001401280a502160aa41d5800501c202b401280a502160aa408f90cf030a558c821819b04010aa608f853f141e1ec40ed817507ea424c82181a7074a457a100c39f22bd029615483ab004a042c08f818501360aa41a2834300a202b4070853f0a860014323839f0e261b6c1f682af0d8e0116100816b008a040c0ee80a487db224c9b2827f2c5e) (q (ReplayFast.packedGroup 6 0x26744bb8283050e3d2a0e6d0b103990cee3239497000a11c40c785f906c24dd496d855f0b722a341f7833b033e06848d545c38b96286a2dcc6470886078450a90cf1d8a42ec05590f085d70e7c05641cd83c20bac0e645278782000cabd936c891b04dc008426f81a62cda0f0cb3701ae033c76240ad801202b40f2826f092e124c1d78313091a525c1d78471151a070c1808a1512ba47540f0448d88e2006c87390ff036a406a137c647015a09bc21fd551075d10ee01c803b006e3a921f7ca8d0c962432137c0ad04de0eba1f0c02d2cb909be05681e5001209ba1dbca8d142a1904259832d8b76172c5ca426f84de063c24d949707be0cb454691d506773e242c08f8a865b525c546858d0b0e46c415bc19b20f109bea4b826f059e0b149ac8271942a0eda137c18f093609bc86f90f11d8a25cc85d426fa92e28520f2c00903ca125c0c241e58012062a056c70d0e021c1400486db000a191c1d1839304ea079424b818b091e1274056859f22fa485c0eb843a815b126c36d83930e02123c24e849102a602b4208848d104509a6678912513bd038600182751a82386c4b98df0815b256c1d18275072a0e4c380847104120204043840b26b208340938a5d015a0fc459780e10c023d94317850d0e46269413482f922561e5c7674269ac964162070c601076d02b659b80ad01c24322104c48d0a0d07960c781850a7e125431280f71a21044600480258936124c0c74009800a00940ac800901b308bc1a3409388164cb2048ca8d06020f240e087288013191c0f2802502b210fc1d48009012602c4048884307e213ec9b39469290a1c1c238811102ee03641f483c903c304ec50a830b04de078419d82ff20b10446ac98574812300941d48093015e191c0f2870702b210fc3818009000a11c425e952722fa017c1048507299e130c0de817702f60bb49cd834702de0844076811101220fa41f0813b06021ca2104c1590403021c1a340d9942a0ada049c02503ca0014049817702f64dd442d4093a8b20822012d46901b213f4041808503ca1c1c37f800907de05dc0bd82ed075e192438186db04020964136826904e20b149cd83130c22149c913802526ca0832012c17702f616e40128301012500969128024860317342ea85c31a2d08060bb817b10e60eba06cd4690c8e0794383843f07de0ebc071800902ee05ec17686490e061b6c36586fd04b209b41348271059a4e6c30888930a4e4d94905873907e20094049c32d09c2017c23896f501da0f241858728804b05dc002847101260c2c100802501b20c0239cd5832de91bf60bb817b10e51b2e0f2870707de0ebc0bb817b058a21ca33dd5270379192633a883c87df51a41f746418c3a12cc21a8c870b823212259c4b322ea417c19291388c3b2e342e08b90896712cc8278321206912ce1918327226511fe1918327226910e61918327217d0fbe0f282098e0e06f60de820883cb002400283ef02ee05ec23f81e502b20ea41cf870926ea0d1ca10885a856f01847d790cf0446078a0f2c00907de05dc0bd82ed08fe4e9c04a8647056e525c1d7870901c6181430180bb23c612dc294816f005e50dc96d920b10e609640f242ed8cf212ca0f2c471142a08047b283c9065a08940f2833a856f191c21f82b685af0b5c12b42b78c8e1c341d18479056e0edc5698199034241ca15bc3ef02f600240bb86470e1a0e8c23c847f274e001423882b9056e192c05642b79eca5134b23964f0f4604cc17d82b715ee10e417644b788ca1184b7a43ef87de0e7c25b45ab891612542d545f9891e12742d5d49702b21b6c1a380870a0e1b1c2d543ef8e1a191c2fc8479087e0fba300c64912c60ae415a89e52de626922fcc3a3096f51a425b45abaae212441f5450d826a050482743ef87de1462265c10710910fbe1f7864b0fc512de0de851889231684980448d87d655c221fc4111405024e0bb809287df0fbc0c8819720e50116a3e804480bf012c02f44379e520664800442b83423c02175c2eb03c5101e78a842b20bd0fbe856819d20090de601e80d506f1049e0258126860305dc180840687d3034c55e432d83862a32183c645269108261f789931e3a06c47fb41cd865a3eba088c0610221072e190900e80c3018455e40938136024a088c3e9060d040e0c8819b033a429a019d055032e3fea004c0090782000c24c840f091a124c24d86db08e2191ca7f843f016202bc0c484370066141c36385eb2e121244081917b0e06130c0b7946905de488c445811104e2084404882170996067c325905e812304d40e5803928fa066c0cc873f1ede02447b841cb942a072a019c0050936124c246840f093210fc3238437015e02c412c94ff00120f0400186db08e2020c0988159075e0b14136826904e252841e7809f2af64d9430882090dfa1c0c34780bb00660d240e683e1008a1d047b2879d06e6285482c43e1942a3e620e6c1cd28fa1d047b2964b0f3a0dca0e6c3a7142a3fc47e18feb1dfa3ee425b81cd051210a41f0443783120f0400187052af610da022c0450225124636394970921138609d89d48997192c78a4491a4921382056c0ad15c20684824443f891a001421f80e3055e23ac3638707013e138221fc4930936216a21bc6db0e0e0e4c38084370a5234421dbd01b160a3d02004c0090446191ca7f80090566) (ReplayFast.packedGroup 6 0x12cc10b829a860f191c27d81c908961b1c0029265004a1c242619365052b0a5457e4233846612cc43c80888123072427d8157012228543b28ab522f9024636392650e12130c04842a3ac82081a14dd0591ed206c48c541e59bf625cc6a6407780ee002415783a5075a522c9b3808703c908761b789b2817709bc05d864b05360db41b8821d13a109be196861c83cb02fc05e864500560274a7e407780121c341d283ad29164d9c207840b010e01ccb04826f041206fc002807702fe123c08b817d02e20bb4271830708e2083450a84b30c52030c0fa8acb151a02ac49a81e50a56151c2cb87df0fd2193407a81e283cb15d40f282a285db263c9da928d0c1e073a03bd48b26ce021cb048307000a07d4238820d142a2974259802500ed09be004826f02fa0824002948b2c120eb41d2936704ea0c6c1db426f801209bca45808726ce036c05f80bd097a00ac105426f801209bc323849509161e1c0c0820929160eb41d2875326ce09d4a6083b684df0024104948b2c120e943a9840f26ce09ba10bc271042d09be043820d05da4e6c412800512be285425980f504dd0c0657f8af50a6e2bda17ed09316d63d5a175c4c3292d0af65989042853756a481f427384e656c2093c841024e024c23a87d3026e09fc14d8efc8297063413a950d091e045c0a542a3a086424c0d4916681573b9c890919122b2033c05542098912082214ac6470fda172c594421d817617041b68baa841300241d29397039213349d380bf09f6191c225870d075a08220ddc99d0376269a104d397099a1c2430294970f96001410e867923c6082203bc077005d082650a95630412085c138829506660a8c1c4837f144d0a8e85191ab035a3dc214aca0d1ec606b484c42718b96187210bc217165a16ec5994217842e2eac2dd8be484df2d1c5cd8ad72de6291a10ec7090bfe117c407421786da02ea104d09f233206b47b441bb856a26bc4d181bb1359079615a89c906da0e0c5048a110a9e46aa0f1c11106e20ad4561411194420db44e8402f9f9645648a882fb054500260048111005e00243e5814d149e04b4ab1839f0312117c26684950bad073e01a884d077d00be004802f0223131cab9958b0aea14fc0c440f58b961704621406b8a6e30c2017c009149e0024002811103c613349d384fb0f961c3436d84710c8e01ac01783a3122a558ca608a5d030a497424a8a0308f203b4080953500361cd407a87fd191500be00480050222078c27d814d00a6073c0f9802f025101ae00480050222078c26684fb08be053402986db093201ac0e783f483c70534283808703e200bc09541118012293c00487cb000a191c48a849509164f1407b880e8137026c7d08fa705f23ea2012c111004a3f7c17e9120839f215c1d74111804a0bec17c8fb881e3068c0d08f708187185c30c89e481773484b1c8d1880ef01dc15a89df0b9626da03bca2f0b9628ca035c3c10006126436d87011011009688c8fd705fe45ba00dc04f009a01247a44009800a006c004815901b1002600d86db000a002438386ff004a1274247806a804b001436d801b00121c1c37f8025092a122c035c0f1075d002603b83af018601dc0a98497091e127400281110036191ca4b831b00121b6c23882b3045a03c4aa881f103ea1b1c01593b5104a0abc283889307e20b140e78a150966257c31480bb0c9a2cbc3fc877700d622ec45088a910ed073e05d8270818701dc00d8009018607920e6c2cd075d030e1d78005045a07c40c7802b005e4ed429f816e80ef006c004800500ee127424781170e021b6c1fa83932a1a052a049c039007a00dc75440778e02006c36d8005004a12542458393072a1244a6086db22fa01d40438083041101d60f8947907d90096004818e8037191c22180050036002403b8497030a078403b8493004a006c0ac8093000a00240e681cf00e901de0e68009000a006c0ac8025012601dc0c580c309f601d40f0d375267901d69b2830107521c1c0758843024e28541d48347042209d44ad8075151a070410b87250c5e1dd44ef82bd12ee16ec1c489c2839f05640028200839b006c0ac83a9004a024c37f80090db611c40e78497092a122c249873526ca0734347822b12fd073e00d815907520094049800908e201dc9b285b88187056400282010a0d01de24d818e80eb09bc0f0401b804a1c1c323843f004a1c1c004801b0936125c0a9818b018601d41d7809326ca0c04383847123aa256c035c30b00ee0bac286806b0e4e1e7c1ef87311ef61dfc7504077839e0f7c03b41cf839e0fbc97283df0b1a3c620e7c04b25ca0f7c0cd858d1ee903760cd81991ee101d600480250036126c24b818b0186054c049847121de01d4048d365142901d68788ec521ae406c24690d7043a42ea00dc0250e0e00240028185031e124c061801b0a8611c403a84c32b22063a03ac3af0db6191c9b2807501ba57ac98d82c50c4a03dc14a407580ea0f7c112800a80eb13841ef83c90122011403a873e803711c400d81cf21ae08940f140c381864cf459743ef809e2352048c3c9009603bc048413382663e4409b8fa686770cec0ca819120810cee848819b1ff10bae027804b20d502b657b843515dd0096004800508e2191c056802505d6525c1d482750676125c2d5836126ea4f0c96d855f039a28542d9862f13be)))) (q (q (ReplayFast.packedGroup 6 0x1cc63988add06e22722398c36d06de2692312cbab143a2cd43128d288e532adc5218a55002e2aca37ec2d10af61184294852b08ca01dc0bb86cbab5612922ced5050cb11196232859c88c7118c36541cf839e1bf2393d0ed235e162c8d84725ab160fdc0c4445b88b6328427484e519891bf68cd90e30b0a467a365d19b21c6163c8cb459d8b3a1bf42c28587238d167688091050b0643f2232c6cb0b39073e23281ce8d23193c348446388c6162c2c691948bb7087c2ed4705848e00d237ed1cb0b1e473237ac4610d4715ec295459d8d46167488146cb8afa16042bf90fa8d47162c2c691c88d23194c07288b688cb15f42c090e088c743842c490de839f43942c5919c812b4f0408f91f30d1a1194231818f063202540e74287850e2f7a343cf450362408230cc64f0c3119a600b8021198519762c3858d236117ce5f68b3b144232441c385f32985165e2ab939f0a490df66838bdb002e2e0a143c5971a290a0e1be8283050e3a621bec37d1d3d19063208283050e3c7a320cf27050a4232317cb8906662c92314cc130a6a30c2312c55b070e189230ec54d0a6a1872312d4c323d650e230ec4530cb91866329861087ef27bc1f080fd07ed1806532853714e117e67fd8f23033241f22ebc15f19d916e668a8b270b72284a2eacbdf139a56ec5dd434f8dee209c8f4871b0baa175c331834f135d175e59294c31421175698c8bde8b9b104432c45b98d26187c16e82390de916ce2d9819b03323dd22d9d063033e3c6224dd073033646aa207c153081e126c28445af87fe000a2d5c6b10d32582c19993dc8b2f005c5c4456f96fe32ba28cc6990d2e2c42286c541112d13862a7855918ed132e28787da893b13ec27e957e88175934205907903323e3a24cc61724e6007a214c1ad1e7903160628428892b005c520449389263cac0cc90028927064c0c88f12885711e428c8929033a10aa248c4932d75123e44b829c891b5784b2740a582760292245c535117911e60ae856e88eb156c495442d8c7210b2087c0cd021d10fe2a785ae85331a7c14c44378d92222a217ce5d1b9e06546f544299ea63c240d38f2088435b343518f0903363cda20ac38f070e2532205c19d03423c621f5c3eb2d850fd6409910487df5b0c2ad89d687d30fa45458a930a6e2a221f6c6930d210f2e61e880d173106361e5818c87d70fac2ab854d14ed0fae553854b15090c8e191832120710fa61f485350a762a921f4ca9b0a722aaa1bec2851da90af621082bd17de0df45ce42bd88422b1207ac0f505790f7e00b8b7c876f434432590fe86f30de406a80d322cd0de686880d721fd031e06a80c71f150d6e7e8864b1fe10d1e8ae864b23310cb61b8836b17610c1e1ad839885fb3f847ed82f91f790bb630a861913bd09be176826f032e067480442eda10e407c0d4910485d7037c9ac42bda7aa311a153c2a723810a8615091e4855b1e8c570964320910a9e2148f888547000c972837907e639b214dc42f1ed501861f48060824f049c8028f2d0362428a093c29b024e3c5214dc1ab034a417a138c07300de141a0f1cf3f086e064c0c88f10837726140dd819303223c220ddcf37034a4042091c1bb024610549854127834e3dc203dc12700f6078c8b0426fa15e064483c4251a94e0a8a126d01f03623d0a119d0cb034e41ea10bc00909fd082604a80b283d314842a241e3851244c20efc68b0d12132a0e7c1e90069012e02583ee8377048c804418d844a088c10f910a8297021ca494133a45237643348d78824f077c03d40c38282493205dc22912fd02ae2fb860904f90276230846d108d025eb498c36812317dc304827a80ef17ec9e3402f8bea5c0a015c4e10265002600483ab0012055c323820900ee117c0158497092a124c0c081750f0e0eb41d281c9005e085c36384fb08be1b6c00283f508e2285415e402f842e1b1c27d845f0db6001423882592a1a477c13a830b0bd60c6c25e9581092202fc50a80ed07d60bf4259829b04e2049a015c009074a01dc004802b02e205f408b849b093a1b1c22f8209037e1b6c0028647042e00bc1d6870d03924b6c048836306ca4a342af926b0c0a1c241fa84c305da09bc25982fd0c5e20d2048c6c708be1b6c1fa82172e121b1c36d84710c8e189405d80ab012219149d384c3012e02f498d809d0c2207940014097854e0ab402a860f049a09440e74091817e0bf431789df0376172c0f1402f8db6477c1d6814a8057191c004807709f6055c10481c9074a112cb84870d075a19240df86db000a024410b8307005e0634a3482fd0056538425982a705360cb400280c28057191c0e4844b000a009411980b30056025c1078645055900be323844b02ae06fc002847102e64cf415e94e114ba12cc153802f05360bac061c0c3126a0ad44e381bb2de626ea15ec025046601540448211005e18bc4d985c1136d00be15e802e865b4a342fe8605116d0c1e0048077074a085c50a42eba76a07ca137c6470b8a1a1c2e08968842f0bac9b240bb817602b2048c647001201dc27d820903920e9422583ad0d8e024418382172736477c0b2816105de05cc99e93132b9617d4a60888b096609ba10bc009041201dc27d83ad074a024418386470392112c3868005065a0634a348216865b0244183864709f60724225870d000a4cf410bc31b22fa) (ReplayFast.packedGroup 6 0x3c32007c7731dfd001e00780070d1619d434486830cfa24442fb86ef05e615dc14e8e8e801f225c003c007001e30f438896e4801f034c007886705e5003e069857b001e0d940c4818b2b16549c215400f81a615ec003800f239a44140a1809502ee562c7789079019a07143a692d5011a0e440cd91b0811b441477880cd2b1641e48cf808d12fa073c12f95eb22d502367788259015202349a18f8e812b441404a839123624f4c15b4095831e549c947840a801f034c433800f012a047c14e409581a6003cac588670af6001c04a915b0602277461f837121ca416c0cd918f0722584c533416f9eee41940cc90ec812b003c0bb80d3049236b4389400f81a6219c2bd8095001e063c947829d091a4a649c19526812b034c433857b000e4f8c3db826516fe025439683e91732325c5b8838f024a0e7c8324095812a0a72007c0d310ce15ec003816f001e27d41378cd51a2a09cc1c893d317120e349484273800e27d41378caf1a2a335435d8ced02ba0fa4664942284df0dc458c85391611003e00380d302de063c2bd92992706549c0b2816110ce0824180965300fa04ac1568c3d0e26191c9ba802b1eca18bc19c82fb06e2003c7d9416f831e034c0b288670af6001c058928f053a129494c938326b245ecad5805904b21b7c61e87130c8e586c1688273055a0de431d8c37007e17442de85d3005623cc92a40d3800e12ec06981890af605bc1a790a121ca562c0c8905a82df001c2bd80d302de06248f9829d04dd0d3e06981890af60d3c137d58b04dd0d3e003857b01a605bc5d3830106da175c1f0416fab120f2a069c34f05e605bc069834f0af6001c1a8829d0a52467a1a8c16b023e12da0b7c00701a60d3c2bd82f307aa467c8ad8ba706020b745d3815d070e0d4c1a840d3869e15ec00380d3012a0bcc14e91cd187a2e645bf856f078a2dbc64b40d3869e0bcc2bd800702de0a748cf91cd01a616742d996f51fea03f423e9079237a12d4acc91c482df0d3c0b787128b6703e466081ce87c3456c5d3830105ba0e1c1b6835082df27bc1f082d102de499401781f102ee021c9de434f869e1c4a2ceccd5179a0db458b458b92ca2bdc1b68c3e869f001c1e5815d0af6001c2ce94b309760d3c61e44bb8976335c2b58c82869f0f542c583d5069e17522ced3390c0617ec23682d100ee05dc2ce84a4849b16cc12696b08b7319541d7458b8b722f821a7c387069d0d46676835119a90f562c583d506e24bb22c5cb2515ca0dbc4d743d594220dac5ef43d387aa0f4c043873a8a532dfc2b78bc706de27da1a7c6b1069d034e6578bc706da2c22007c00f01a61d42003c74508ca001c3888442864f04e419343c5878a3292193c14520250a2e0a0813520a1001e14580072b160622086cde9021a39f2145c007031651a414542eba112069c810428b800e1d14215410d8b1e3a1a06cd075064e4512003c0070e8a1194294818f021a03640b295a1039d03663a2800708ca14a40c780f901b233043a2800708ca14a4086818f039f562c205410d800e1d142328529031e073c06c829d1726047c34881650516562c2c5825f05d6568408642eb87460e4417582ac8b173b1c2c58eee8d231cc45d8836b15fd001e06c80070e4d04362be86fd0d0d001e22180d90e4e0b4436580d90e4a1d14086829d2b56001a086c18f01f21a42003c2d10c8e09640bb82f322d644148e691bd1fea088c0a180d3080a00f423e82c324aa1dc4003873d02191d1606c85728e4b1b2c06c829d0c4215dc327872524464a3c98f840a8e4b03642bb864f0d960a7416886210c8e0964b57828b23123a448b59105239a46f40a082210e4a034c202803d00b24952365c0d90d961c9a39cc67f09451b2e22180d90d961c9e2b984648d97036416886210e4e092413d81770d9512de25b84a68e4f0b44327816e8d971b2c0c7416f8c420f842ce84a502ee03e413d824b02dd17ce34e84088afb15f439340d981b217ca2c4c9cf06e22ba207dc0fb0e8a16242c590e687f30fe48df46fd8b66162c0cd819f1e2d036606c84428afb1bf42c2857d21d51bf68d6858121d11a8e83c832722911a460c7949b04e9084e109894c8d0b33ec62f410b828a042a294c0e50411128609b901c88eb11d427684e5152d11d654884e9150d10364b6949081b3219c06c41d99492095c0ec807888131ac427688028557103420483be81b303642f940fb8e8a469c2c690e881b314a406c818b0dba1a44ab5862105a2193c3d080fb271221b207dc189024203ec35140d98be603640b185290dba0aac2bd8475039e195c329864f0d22063ca4d84a113e65b8477791bb12e644b2155c0d902ce058c29486dd29ba15ecab5846d10de195c3278691031e048443580791182074430c931f0555036606c85f281d702c407540d98d0a0b44310857b2ad621bc9c4824701b209da342c5f305a2193c1d7862102ce058c2bd886f048e48b413b931f11820aaa312cbb118b6005c5af45298a52195c2f9c57b08c914a629486f485570aac1cc452982c652cc37e84610e2215ec23a8529039e1194437860f0c064c7c121956f2ad604ac34282ab29c2081425089df0e6217cc2de86248d0b11842948465039e090c98f840b0e621ce4342839f21da162c8d74745a35a46a42c790ea8e730e1c39c47418d2650b239cc38f14b5)) (q (ReplayFast.packedGroup 6 0x1c8c35692d519c61e5c92b879a891318242fb827700060f043e540918a0a0244190c6090bee060413d868b055f087418c80e10f461fac1d595531349087634585a3104607ca048c21d012217dc2ff86590b9a53dc3978184812308741a782af0f0e0244057817b0912077a157c21d0c1217dc13b82af030a038440687eb0e2607a400489e0855f05ec30485f704ee08741a781590642131c1579459016600a43f6432182f6516414d421d8a8e182434585f70b460064190818104f608741d5831503e61106aa9871101e5087630485f704f606fc1f485330d16167c2d183ab062a07ccaa9818701c21e8c22084310b2a1f6c8ec80f30e1e0cc49548bab043a2cd2190c3210a0b1504386857886430c841a785050e5f148465e45058bee17fc190834f0cb20614072850528b202cc014829b2ad604a2282c321069e06142fb85ff0cb21a2c18a85a323b607c404394f6869f1d14389432187d207a42828185073e20e427b873d0ad2110c190878729ea096417a954128d254941a78ddb1af220d46db43218c1217dc13b9459258e1f241a78db7064237721a7c505000600f41e080b50e460d3c3978d851b8232fcabc4839830a0e7c1f485ff0d1617dc32c871310720c643c380af0a8a077ca6794cc907317dc0c2839f0c1253d413b83e928b227a444c834f869e06540cf8d5a87bb36fc0cb8e4c821f0fcc1ee837711de043a41aca1f1bb9208e3c383149027000c01e80b525c920466ed8d6703423932406c59f06ee03d4622426f92164b8c472414f82aa015c02988e111d209bc0a748099c9a200e0018d5312e6380213cc6090bee09e469189de86ef000c2d28df4862f0154029868b13720c5caa9887906ee224210cc22504323812087c0031a8a36fc1ff810e8ffb156c198433d8c1217dc13b80030782392c7138dff17fe0cf23fcc003007a379c0618e3c8fe3000c01e80b50fbe1ff492a8d7e8fdb04ac14d47eb84b6097c69e47e3800600f46f58e2919361f7e09d81411b011e96aaa87a5069609844e447778eee26a43c247dd9b52163c6d747d3832a55523e5cdd319e247744ef477f80a61dfa3e3c9730f490fce05583f300051e966fe858f1bf51e8e0018d45107237d23d0c07300da11123cfce490b0a39323cec0b51bae033c69d479baa8e1e6c6e34797aab634ea3c4cd5d1ade163c6b847878b46517a06bc0b51bc6035c6eb477f80a20a6a083c10700c60a6a39ec73d00051ab6001803d0e464b9496a8de31b6e568c69d43dd9bb6050c72442c18582347c10d8df282730f7409c43c387861ab46f24777809e01246b64505997614123bace8f1cf6161c6f343f39ba6376c4b98d3a848317fc2fb8240878705140a18dd88583347c70c41399bca04e46cc422180e601b422641e3987a34141e141bb87e606ec2fc81e3044204dc01e82c08ee313fc003475ba42206f2249c04d00922a0c7a5858f1e990ff624b84fe87e7078c1fe83f3092643d209bc141026d129e42684a68eb31b7490d4401a7420e94a36433b8802495209bc137028a4072119c33b046640422fcc5f90eb23ce40d290128eb3064c0c88f0a8ea3435419290c08e9b13a42ec4201810a08023a5cffd03323c92211cc5519be108a3a2c707075d1cf61f983fd1cdd18967b39057034a4272250c62518bd0c9e27e815a85170c9c14584a121b118f631e85788e77117cab887319126136a339c6b70ce50fae8cf894b07d5128e26e809f09451cb6112821f222511fe22f84aa864711fc1919052884f1ac435e84268e4f119c26c84db0d922042359c68d09b91a4622f84dc8ce71acc5cb409987d212a433980988bab515434885d48d7319c433b84da884f1ae45ca44239a0a32b2153c2a70846109c7c14725880610141ff91b68dfb21f410740a5814a262c37e432782860c9a29cc53917891bf686c813d827a05047d846cba982493c93446c3987a2c9c568801715c9072e0e5901285f3294c7db82f91fa501de05380768d2316142c190de80ef0924311802f00ee1842317d51d18a916ce2d992f48b27143c2c945d997ea10d461045d789d2239a2ead1990b1e43922e9c59108624e522e8c69911cd13563df84d487431b0c1d045b38faa20b44b742e785ce278a2cec5d9180d0f7e1ef8cf48adf31747178c168a73324c5118c668a53308c00b8b5081470ee4051429f85b60a7a1e5c67d0795147636182e325ad080e10194ac89a323b48b942b792aa463a04ac2b7012a43b225bc0cd210206d47fb44b580724e943e343e98cea1a24689800287c3147429743cb8cea1a2c3448910878b1a2c8f0831886b3026c2c7802486af02a41ab42d78cae4f3a050c0a105ad0d5e60384ed18450d3e6db832183563572135c2fb064209aa0d3c34f034e41840d28f72834f069c0d58f1686730ce414981a71e35091612294f886a7088441f41d183a231821a8d4a706b209540838034869f3cbc85281b1200d0ce60d5829285d7097c268808e856f025417542939eee429c0d2906484df09bc485413f827204fc0a28f9484e7033c0648e9e84df14ec46f4257827204fc7cb41d583aa0a4c12b4265809a01247a841c5838a06541ab41c5a14e067c7994095812a07120e7c2cb2bd50716081900b03463ffa069c5fd0c0a1962066c1a9035e405a054c4e909ca304a04ac19503224192046c1930322) (q (ReplayFast.packedGroup 6 0x7bcafd80d704b209046a8952b1cae08648f740e180060ffc009803d07822ffc6ff83c7043e4d6a06bc0132bf6063a055c00300260ffc01e859f0b4604c40a98159029a364471e8db101de0894336832504163852053c59f0d06004c1e581e3014e01b605580130b3e019c29a80d7112e01b206bc50d0c5102ae009848e814f004c2cf86830796078ca808de71d0a13dc738804f028602d400183ff007a19f4344808f00ce03d41ab865708fa1dac26e8e271b22176c11192511bfe0bd4a9587f88123167c48188f50b7a23c2047c59f01ea01d662284f9189901b661685bd1855019e2cf95208027004c0bf83ad0641004e033806f00e6004c03685430a1101b603380710b46004c05381ef011e01bc036807302aa15044748b3907e601d4110870b0aed01d60018ce30f8e1e5a009c06700da01cc22285f70bfe019c047801300e6551403a865907524b9c083407580de01cc2848713001223ea009c067002601d4387822080eb019c047815500ea14842b940758efe019a009c06700e217fc304868b0bee168c009865900ea060c0bc928105a20ea41d181ef021d01d62fb85ff00ce004c32c83a9062d004e033808f00a2014c304868b0e2601d438391e300260ea408381790535004e029813900ae004c02a804700a2000c01e95250e6a0a8c3ee81990f11023e02b80530cfa1a242cf8aa104e212c44a089390b7a24ea03ac59f12f613e44c140678cfa1a243458675011e019c048818302f205fc2988075014e150c8f0880907e602ac1d489b100f21c3492884db05e502ae05388090e22000c40689e90b0e079203ac08f0cfa02442ff80750d1619d4344808f0cfa019c0bc853102fe060c0768545023e543203ac65700e90246033817f0156029c033808f0a86060c0bc80d713621c442d189e9012252240f740d78f3a000c1e085ff0bee168c32c9535069e0b040f78211279a3a2c1e189670d59024600183c104d20384048879e8157019c0bf80ab00ce023c33e86890c121a2c2fb85a30cea05e413d80190a6203b44d880d703e651842a240d78c1217dc13d868b0b46122407088090f461fac4ef80d7187a34141ea946113ed03b634586750d12023c33e806702f214c400c8545092e047c74583d507ba376a06bc0030b0a480a055c18300cf02ac1d680668157019c34580ab014e060415740ab80ce023c33e86890c121a2c2fb8675015609ec10e80e106321e8c3f58803003205d41ea85310756554c2a789ac81570604033c0670156029c8f083c507521102055c0d7011e019c33e85ff030a03b44dc83f30fbe4eac1f980ab00060f0438981cf0596195c72b87c92a6a54a440988110ffa200a076c3a900cd035e03380ed0e22019c0bd80d701da038c07983e928b2594c01482d3093a58b414d40ed8b4650dc3458319075203da06bc06705a2023c05380670cfa17fc03ad3ab0e25019e001803d0c1217dc033827b0f3a087424480e10f461fac4ef83ff020a07f42d286471a7a35ec161813b0ede2c2c64d4067811e19f4344868b0d06167c33a8121062a06340c3821d00ea0c6c12c80a7010e05ec05785310a8a21240ef847107d203b4033814b0b5e1e1425780d70c8e1f8c3f88ddb1af2376463682fb1642153c58a40d78b5e0fa4238800307821c4c501800901ae1fc409941878cea0484345808f0cfa17fc34485f702f614c40c3865901ca1c442a287f307d10486047867d0bfe1a2434585f70cea05ec29882cf043a08bc05380af016215140ef83e9003a173409042cf8d1619d4344808f0cfa05ec29885ff0c1217dc13b82cf0cb20394059945900521c442a283e924ba0a6a167c08f0cfa05ec2ff839f0e120cc4389854313d2156c21741218e260e7c38440f38d1619d4344808f0cfa05ec2988544811f023c65a808f075a023c34580190242029c8f085c300f21c4440680f303fa4bbc1b58ba8830f1a2c03c80f68243006404785c3020e060c0bc812128c647843d882cf058a02fc42c4121811e00642e1810702f2060c34580790746043c1fe954502a6125c2638081024200a405e829a821f02ac1f9868b00f2061c396810e830f0f543cb87a51131041e00183c12a6a26e467095530746041c0c283f303d202d43ef847107d2541cab9877710ea086415480f3039e0f22083c9b919c2554c1d1817b030e03cc8ed8107029a131c095834b8052594a083c6890d16041a0c3c9b92aa6000c1e081870ad2338c44c834b0fa633c457341878d1626e418a955307d2061a2e1c3a9011d15a6aaa8db68a0b03a42088868811f141404742c18bee17fc32c82c0869f17dc2ff86592a560b06070880d01231fac0fe408f812205fc04741fd8b3e277c27c85c31431023e04885ff0c0e17dc0bc808f07fa551424b85cd0a8a5b4c389408f8122060c3ce86090bee09ec0bc80190b4607f427b873d011e0f0c1a78647058207cc0f78115010e576c42c42c18c1217dc13d8003007a0f0407082c10f461fac4ef9255009e2f8a047c091030600640bc81fd09ee1cf43ce86090bee09ec001803d2a5615a424480e104461e8c3f584430c8e0b0c92a876f02864b546e5808f1a9d07f62ff85f70cb20d3c2fb85ff0cb2182413d952b0912038440682230fd61c4c383872f0e46050c6e58e7703fa3962397c59f109e212c2e088528e474aec3ce8003007a) (ReplayFast.packedGroup 6 0x163c8c342c38b0e16148c042c186e654cc46442bf85e205849a7406580ca3fb423e91c2857704a439d42af83ca062a156c11d064d0a8e092821e8543014c98b4101820204ba054c2230d761b4c05482a10546304c48088fd1206209461e871113c6311c2a98c55000a4a8457e882904c60e845d7845913fd0a8e1518711002e2eb460884ad187617f427488cd0b562bea151c2a309d25bea151c6bb0b9630dc2a992a110521efc2e88c0d000a2be2054c0a905432d74388829f96ae172c5ad40a9844602a4687871118a90a6e5d688fb110e30ba054c22308e20a6c05489e88537088c31588aa84f705742454223844609ec3888c2084f730742e58c2284e3156c1c3836d0736198c40a88270f1909be29b843e844730945a8826f04e2309c111837f17464ab413cc57506c1088e5a8826f184a09c46138c230d6e088c579833305b61a7c13c8ba306da198c3bd832903ee12f44ec861f2db109e66128c1b1846088c57992ad18321c3c29b8c210e8e206c14f85c1183d09c65a88c1b0a520e3435e8ba3255a09c41b2426f96a2298c1c4826f184e14a435e8ba304f223840b4857b111109e660d8c25184e298c1118af30ab6584c4ec827907460e94124869f183215dca2e91cf02ba184c9a7827b16ca549c23c4279a3be4aac138c15d28ba3062137cb5114c60e24612822315e6306c3878c210c2e1b045d183931846170460f829f1036479c3a389d90a6e4aac60c422384de309c3b38c2304de309c60d800506ae09c41c9822284e3309460d8c070a76170460f8693292e151c64f8bf484df30946118c1b04de298c45788270e3649fc41487bf0ab61ac43498271180e14a45d18a0f065e1b3c27194b3183214dc93c93fd02ba58844ec4271953a3072137d3e30a522e8a134c5370f9d099e229854d0b25048e0c581892a4e293c091424b985e10d45fb424184961c12115c1790855084eb29818481c308acb1740a7929e084a04ac09501c2029a113c249269e05ecb7142238b3a2e8a0a2c621028904161c781048443187c4ed421f8d6e320210ec2e7139103ce0798c5484371a7434d8cb684330f7c5e9400380061d62108c0030c3107f600183f683e7000c15041f18006244a0f2c003116d078e001848283bf000c2f541db800612e20e8c003101d071600195e2832f000cb0a4187800657520bec0030f65055e001830c82a3000c0a84155800650aa080c0030201053e00191e4829b000c267414b800648f20a2c0032445050e0018610827b000c347413b8aca201a09cc5630b6504d610a8c9a82671db44a441318c7e115a090c38d29b104660cf904c821f3d847a383251e1d041e10a821b221104161c68a3e82071a7c34d8af881ef4d8428b400f801e591a079cb730cd22f22078c2ad03b6192c078849a81df1bc420a40ed844653ea053c095014e12dc0818ffe81d32db45838333192103860d184b681af035c07081af034606dc78e40e181ae071484481ab1e89035e06b80e108524202070c19703423c9a06bc1c521d903360ae8338816b0f8494e403d85b600f2055cb650f31029e0cb80cc812303a416b408f8aaa140a045c6b10ce501b60a2813c80cf1a4c28c406384ce0742009c0132801013e34684f4807b0e2c4cd401985f60aea009c5e70bc900463008a66800719d42fb801300220064039806f009e1424324800302e21bbc01e404f802617dc33a86ef00321a0c00983cb029d0066008804f29ce006400885ff0bee56f200cc013158e004c44b80030022168c14e8649023e05f4a868019172607cc180832d1019013e0098ac70006004c44b868307960a72001c0110026023c323800302e205f40278dcc8007000c009808f0022055c2ff85f70c9214241d685cc8007004c008800302e205f46e6808f0c8e013e1d680131aa2392c7138105009d000e34180130796000c7428d9108fa019a027c0cf05d500460488010807b49f41374011807a004c2d1804f0c92047c00880630e6e0fca031c03d00c61604008804f0026192408f8117112e029c2fb85a30cea1bbc00c818b2a1a2e4c18082bf03e6202419695691ace06646d14063802200f402780130c92047c00c950d00d90046053958f007a013c0098649023e11c42ff85f700c6023c05586590752518c1f9800307fe02d42c688451a9a38dc0a0801080c7168c2d08013007a013c3248117006a047c44b85f70cea53bc03180af0dde00640368b930116376c1968300811716346e381931add01b62d181f30cea004c2fb86ef07aa0ddc61b404f8b3e01b40f1403d8026029c02786490b4616840458313007a045c08f8035067a02bc0f9403d802635440458003014e013c32483ff1bce02d401e8e2701ae54ac71e814101c201fc11392db1c2a191c02683531c95038600986490bee168c2d081f103de046443240d78026000c1e08bff04f1022e0018013014e013c32483ff08e2379c1e085f70b46168433a8e7b022e047c01a808b01ae1dd4a838e71076623146a88063015e1bbc72580191ae607cc2128bff13d9035e001801307fe02d41e085ff0bee2b0432c946307522ffc6ff8e3d12c228f2055cc3d0b3e1cac61b404f8026379c05a80a70006167c27f87ef279a12bc0f180ab0112224c2088e710eea013c1d993851b6204d4001801307fe379c05a85ff0bee168c047865901c2))))) (q (q (q (ReplayFast.packedGroup 6 0x8642e58c3083d7209438691f0839b10d45a641bf80ee1e0403b862328fe07ac0c182cd04e90636527818480ef1c34009818d00ee03d20c6c23503e6188c0df4077846a07cc03b939b23be51e41878175039901de0f983c7063615e441283d3046a236c00982bf0692191c12c86d907220e7c1d283a3031a01dc057952702f6060c9a794a70d0251e401a88710b6e020c9e6948907ce0d1c1ad8a0d04ca0de409680a50e4a0b0425a900a846b07cc41289e9078e0d24009864704b21b6420095d10f260e7c1d1807702ee15e422183ef08ca0d1c1db835b141a558c48682c10c9641ca0f9c2350e1a317411a870d17661c3411a8e2f03e508d614c8baf053208d4618882513d20e1c0af848b03b508d6311882500260a642a085e90cee27a43238afd188e185431586d3175e02a42ad83870df2274c41588270fd247a407a864d056608d438a87e7266d08d611a823d04ee29bc18d943085330a645d4801716ad0a662e58013904a004c4f4428fa3561974876406f80de436486b858321b5004e388870d18aa004c62c83370535004e386801284f700845ad401383e6004c29a845318b25b245d6401383e614d422988db18aa1ac4505854d16b61a5c00982d9063a09ec9a741f3904a076a06fc0df03e502ae05585df20c1076e0be852d182505f6609951f182205f4605870f182e2bc41478a6103b63032147cc1305961c4460a82711742093c1c88b4f253e0b6c199838d2c1607dc414877d1265076e3878c1718262bc4388855b071e18dc3588c150532186c3a08ba10a660ddc14e417d982205f43888c1482fb304c0be8ba10e1e0fdc60b417d851e304c0be870f182d05f6364816b05d2076c604817d089e0a84358856727e649040ae837b0dee209c93f86310a350a3e3878c1706ae301c60982e50cfe2d3c00b8ba1051e187c46e428f802e2e841c6856d0d6a1a4c147940885cb2d3c603870f182e15b460986b5002e0494a148ba1105205f43e1844f05ca12fa1abcc07181215843708c0b09fe0a742ba854506ae47321fbc017169d0c4e1d583a506250ce634c86b10df5053e30285fd01be053a011c02306710fce011889c8483008c12043e9804614121f0c0230ee10f7e01184a686a3008c1a840b5804602d2003c023000d07f601181fc809f008c02743dd8046223a1ecc0230be10f4601188368797008c3dc431f80460c7a1e3c023110d0f1601188888787008c44243a180461d8a1cdc02311010e66011886e86ef008c43342d780462192167c02310c50b0e0118860854f008c42f42a18046217211dc02310ad08ae01188548397008c42841bb80462132045c023246d00d601180348113008c044407380462082038c07108721d42038c1cb202d01be16182cf2305019603291af0b1e46aa032c585047501868d4865d21d5017621a881680af06c48054055833a3cf2029c4cb0b21014634e853b0811011e8fe86f2804f156cb0940238f42240c032802311f61b8438987650b8223d2011c055004e1c3c023805d00de015c011807305420d8c340868d0af215ec29f8944808f1c3c023890e804f01940138054808f0e844614027873e0e8c1d2870f00e2017402880610c8e01bc02b8047004e014c0398399050215e429f85210a120f440dd407180ae01c435795b7011501c6150805d0a660dec349854700e250243ab861f054e0ba42bd822b09c61b3c452833311050a9e02e8227107501c6028805300e222fc2fc8333113e0ba4b0b8078854333e402e422b80ae014c34086b2837f586412483a304fa05ec8ef406592160154386805d0a8215e202ac05500ca1d9448c870f123e170448d406580aa01940df876500ae01442ac822b1f0a3e2c21a870f07360f644c1422b80a2015c02982d7033206c42f783a5210506fe02b805100a6251c3d789370ad60b5c09288ac80cb0154037805700a601cc032854b0aba24dc36382a12ae21422032c05500ae01440328b1d2385019602a806500ae014c27184d904450196474805700a22c748e184e91205015646b8055037e019448741bf921e235c111822b037e017415084e30a6623a42cb89028457015446b805d0a6601440298635082e23a448184790e3d01963c5853300b9015602a822b12b20ddc46b893112ea019402e422b84560a9a1d9c38719710a9e46f837711c908ae46b805700a223a429d82a700cb11c4037802700e60f4403285090541019603285570aa2250a032c07300de11c4280805700a2014c032817f04550e8600b88a486ef14fc02e40558e221c3434a83a111d2015c02a8377095a17d42da80f511f50e864cb89910b9626021cdc93d0f5e25421bbc05700a601bc039850909b201442ab91c306ee24bc274892486ef1dac272894086e74c1c37540b98c5a02e21a7c54b25890bae4fd82eb09490a9e1538b668323062c95a818e80675924019819d0322426a19ec7b714d10ce60b5886b02790cd6a5893550ba10cc62aa91f6865b153c19a4135816e18e49ed813505210c9e4d0836f15b10aee17186bd14a103be26c86b908be52e49b140dd9606037420340818102021404382ba814f03bc0534193a1963d4c0c990908643117c2514317a12e41340d28f6086271edc0b893e6861b19c439c42eb813e135a0a4c14924cd091613a802f0489030e15484ed01850b5e3aa8f1a859f) (ReplayFast.packedGroup 6 0x8bc18a4105868a046c3db40e5823e1512017c41105d2054c18a8159063208bc04480e507d205ac36f8b8f2afa141c0a58105005e06bc12a82532bba080c01a816127cd06be17488cb0629054e0a9811f171d01d603a81b5036e06bc78042bd836e06d478c42b3a36206cc7ba42a18c824242070c07f01c10a6e5ea911d05fe45c214cc02f049205cc1d2928c852705a41e240cf9fea0bec8c44037806e033a017c2492dc600bc47b8712805f00bc1c98292852b0a54317419dac8e1dcc779819d001d0a4eb65939a851f1b348704137999e317a011c02304de562c16583ad07461c3c2bd81370976064602d816e826f0b4c0a983d10596008c137870f0af60e8c1d4958b05260eb403080a7276a289403889f916c1008e149815303960b4c16a82cb05a20eb41d483a30ca21c3c32a84ff13d2054c1e888930046182c3078137098a13042bc83cb03ca064209bc061014e28148f1406180c20a3c2bf858121cd008e0a983d100460054527814303ca06443d88063026e01e2011c153098a13042bc930d0dba57240b380231fa90a4e0bc83ad149e0e8c0de426f89fa13ec0e5407180e212cc2c6812e80cb0194874896b21d9023e047904c847308e41b7854f02be482413783550faa198440f86ec84fb482440a87cd04dd09ae34984d51051099eac594350309091e36b851c82171b74085424187b2339a0a7c60d029d08d630b93f08433013413540cf819e0d4a101c35d06a107fe36a861c83e7059401a41eb830a07a40c741df82d215e20d4c1df0dc206a41b8836d1375077e4e38b4906d62b620d6c3c7006506a61938ac88307117c27d83e5139505060a4814082ab0e341bf8aec825f0c8c09741518cf211ea0a0c36305e24ea209cc2f9123904de34686810e622062096c1b5036e3c3207fc129025a11ac07f81de825f44ec1919063064a45da084c1590a0d0416266815481eb117c17540dfa31e415c0d98f6681ab0f247d5408fa2f206cc7b04083852601d603a81ad03523c3a03acf2703663ffa02dc05b071a0e24556405b94820e3c5c54053800a076a019c07503b62dfc04188db0066016c3b580530106236c2e5812f0b562c6a029c76b0d2e1ac431586d308a614d42b388c70c3a014c13385cb105620a4413866b05b2192c3b4927f120a4e0ca0787a9145d016e01988db010618ac03a86d30e1a233c57e805b011e1bcc4158829104e1da43d5927f1862114c29a861d090e503c289882f05b20b8416f815d0832106c9c1928111b222e45238b9104921c5c4e287610ff616ec2e781fe811f00cc46d808300ea1af45c080d511b500ce03a88db27c6037c46c80f5011e122c0ae94a72c420ba49f3839f00f207bc9e68151149e0e9494086050bfa1c3417a83490af200ca047d3e311b6020c38680df119e270441487c319ea2e042dd808f19ee333418f839f01be33d404193e311b61c3446789c1170216ec67b88290f86023c666816b05d223fc1cd40f580ea037c9f188db01061c3446789c110561da446c82e90c8e5204a3f89232b9e17d40ae839f074a122c03c83e113e253049f640dfa7c6236c04180f51052172c06f85351855037e3b586b1130e037a07ac6b124de16fc08240df8ed61a5c3d587bf0b9623e419787b7021212142298c7480671b8436c842b0066037c11281370baa0d041ba875d0f0503562a6853508a618ac57e805b105e2d72041c71101ea020c46d86d318aa060c358869709da30bc229861d141614d409c82670a1e014c16c832f02821ef406a8043090212141fd810905ee089418a889525a103d603a89e88107076c03ac0830e2203d403a41838ace156c67440f5810603d2054c25502ca4a32041c0a90306020a0dfd30f2519060e36c86a708be1b2409e82f105de004c2568543075a0e8c2fd887323ea293c0b28321006a21f420783be81071b6435380a908be1b2409e82f105de12b42fa8183095a17d405486c90d4e117c36c8543027a0bc4177870d00fe020c0df8129086e15e405f816523ea0e9421541bf8722093c10141838d924fb42d8820710fa0e444c48364815302a446d415185d20c5472d8666825f172c5be410b88ce5c0401140978d3e1a4c57e800518a900c6ac593c5025e04b42528031153101de2ac8c9e8083234c232403b88a2166c35f88008027188c03b947f03e6060c9ec8077104a076c01d81dd012e188ca3f81f302f2588429996dd002627a4020876b0b96261c5fd404196ba311c5d782e3046900ee311807728fe07cc0c1827500761a3410c403b8c4620944f4807728fe07cc0c182750db20104123811b0532061c0bf81bf040e004c32384432cca045413e824104764c3424983a302a22cbc38681792c420bd401d82bd0b961ca404b838b070a2d0204bc0770c4651fc0f981792c4207aa01dc647088600ec2e285cb012d00ee89491a722ea00ec0854299875252f2123c2472ca108661d4807883e701dc0f987b70e1a20948f8882513d201dc41281db2dba188ca3f8533002607cc3db83150622086435086d305b2077411a8b530c3a1ac45ae42358d4218542cc86d30d7a18745d286a9105620a441687e525ae1c742d384730ebd08660ed8c3716ae30ac35e844917f500a60168029015e0b5a0f9c01300ee188ca3f89072dba20940f581db065e27a40f98a0b16ba2ebc22a8c4683e7)) (q (ReplayFast.packedGroup 6 0x1456e892700ee2ecc5d783330d7a04841c688290efa24cc19581f7024a50c4111430d80ee2ecc13b8b9f0d7a0c260ed8ba70d3a155c29d839c829f2ebc0a78077176629341c58b9f0c6a1af413b8ba724da209c38d830903b62a745d4430980ee2ecc526838b0d7a2e7c31a8277174e49b4413871b10521efc18484e317521a6c607938f174a14cc2308baf0ba21b3c56e832f02d6047c9dc84ab0d02027cadb430980ee2ecc526838b0d7a2e7c31a8277174e49b4413871b10521df45d48c0f271e2e9429982e103ee52cc56e892706520ccc5d742e18c76595497985b526d20c3203bcba700ee088c13b8b9f05c2076c18487d885c32e7c5d78077044613a42aa82770d262d0409282e1063600c4299870f193e2eb218dc70f12ca110c83842e180ee085c3ec4077975e1f6413b869300ee2e945d39331173d01de13b870f175a0b84adf85330a7e2e9c0ed869d175e1dac03b8b9e85c30c6c4f4831b03b60b8413b864712ca14ec2e4881f0e3a16443b58bae85c30c6c2ac855505c22ed45db85c90d8e119c40d83cb16861efc5e08adf0ed6174218dc6470c060c745268b9f0e920c6a18ec31f063a2e7a18fc64717760c6c2b8853f01df002406580ee863b107c14080c10c8e110c4b2831b016e15642b88f8a8637088c10b844312ca2e9c2a88baf09d2472428f8b410062049483843198c664a341b1860504aa0bc421b427f89c233a42b28c7e84730c0462041b3987630bc29b82a280d314dc11c400d80d20bec13f84f3001901560d98054862b093c9c6431187ce272a0f5c1270c960312009c01303d506a600981a881d3004c074430f80261282143c013050d0c06009868485ff004c1ea40678026019a17ec013172500460098010826f004c09b41e9802607a2088c01302210be6009852685ef004c18042438026090a14ec01305390bae009871285cf004c55d42e5802628d2170c01317850b7e0098c5a85af004c5f642cf80262b0a166c013187d0b0e0098aaa8583004c55f42bb8026317a153c01318050a8e0098c568543004c538429f802630ca14dc01316bd0a3e0098afe84ef004c5d8426d80263142131c01313c908ae0098c48816b08ac31980b506d2107420f826185e200d212fc0130b15084600985d500ca0844121425d880610141fc425b88c614842ea40b38dba065c059418d81ae51a40c6809483f705dc21540e5877a11bc07241558026280209ac01302aa2bf403389e903b61dac575853b03f604d457441fb80262bac03b8ade82ab004c57e81db0ed627a4033802115b214ec0aa8ad500ee2b320aacafd026b04d4387825a826b2bf409a81fb159d04d60098afd04ba2bac43f887b15921ac4378806702aa27a43b5853b2c16156c37194092702178c41585f31c222ba4309861f0ed2100c0e0826b0ba604d4526425d8de22bf412d8afd002e2b2a12dcaed15b60084589425385360bf20e2c6510caa0712117c16b023e06ec255421f843e08bc76d825b1d9508be130825f221d087e88f915704ba3b92108c38d03510816009854483ff1d344e941e7845a51e2066c3f303ce205490091d918022ebc1d98c5d0ae25c2492180cd06f6057457e836d2689079e0ff81e6840715c406641ff8cf205ac57e91e703fe4ddc4f141ff975e05ac57e94b103df186c62341e78dba117c23f88d1187a52fc04e95bf0a5e151c0ae816918ba079c0028b5d240a31545d782bb24620b9c0cb8a6e83cf2bf40f3827117c9079e57e861b29622eba0d7c37726ee05a428f82ce820b041415041ad8a6e057c2a7832d102a4f8432f866128321452005c00b20263ce40d890d483330a3c8694195a86211dc102887c82b309b445840eb84ee03ac0f38088819b1b1c236810a8107198c3bd821e80af033404180571e65054e32292688233067c0ca8f208017002c0cc81188197293c07a8030818f031c87f80cb1e89053e5d485cb175905361c683871681004e0d68711029a004c5d6411b8a6a046a009c0130b962ea20a6c8db0e22004c00b829e8297172c5ab411b8d2e1ac42a681ff08a6282c16c850f065e0c543de967480670dfc151401391c600cc00989e2806700cc2a081ad240a046c0198c3d0e1a1c442ad857b0a7a0f842e284430cc9046e0d692050e22315461e855b1292209c8f481ad02362bf4a618bae823700cc2a08467035a51fc2fd852f02ba2d741a68bae8067238c08d80332409046e3868c5d006630c4009811b187a1f843ea96a31801046e3888c55187a15344a489e30e2231540ed8005188e23f44808baf04c62bf208aca13187a26fc00b89cc820b190484582891e41039e52684951559039620f8034805f0c4c388870f01ce00bc00381050f6e039408294dd0e1e00bc07380070ca6193c08a83c50a460a9a08ac70f01ce15ea082c70f005e039c003871105d200fc1cf8343276a5ae417480e503de0c62073c70f05d2039c9409241020a00bc36f93e324ce193c329839f042201e4a6096552c0e13641e1857881cf195c07383a505d20924129816b01ce046c388835d04aa0b0c307802f0dbe57940c5818501ca293c08f81150e4e00d40a696af077d046e04381ef09cd039e08293e724ce093c0a7825304aa0b0c307802f023605a40b0803505560224073857909b20ed49eb8711053a1514126411ba7ce0ba4a4181710ffe) (q (ReplayFast.packedGroup 6 0xaba02cc01d03ae0802016c01d03ae08041d183ad29ba0074000800f0e1e09bc16882cb05aa00b40c5952701ae134c20992472b2615e2016c53f01650076000800f04de117c16882d305aa0e8c1d681cb00b200740a385b90ca20614b29802d079e026202cc1cb05a60b5402c808b00020e8c16583ad0cf6061202cc00f075a0ab2006c3a3075a075c10094dd001e1c3c13782d10596021408a400185960b549ac83a9012a0e8c007870f04de075c16882cb075a537400081690a7e003412d893f01f500361d183ad29ba1c3c16882cb187a0bfc0cc8059001a134c02d85ac80b3068cb83400d8256067c7b64001874619441d685b929ba0254007870f04de075c16882cb000215e41f780c700b24ed40b081652bfa00d443e94f107c609940e5811d00b6003202cc2ff03221232000c70f0af20e8c32883ad0b72537404a800f04de075c23882d105a6119400a806f02f205ec0e28b2f0146050c0f6843b013e016439286b901fa0eb403683a300ca175438782d105960fbc0508303276a0bec089821910fa1cfca7887330f4e450c8a08ed70002451a04ac70f0cae0eb4007826f03ae0b4416583a301aa039c04a817901f624fc2314095812a0fcc2bc40e787460b440eb800f04de0ea407c811d0396104c1e68115276a07ca06ac0950af2148416882d5075a216a04ac00f04de117c0eb82d105960b4c1d183ad09b2135c33886c92c1e083400d825d149e4eec29f80a5277611c40bd8b2f03ea0fbc006805b060601bc14485d4801b02948d7918f22f243b4938800d1fcd01669b18179262100ae0e7818a801f0e8c16981d700b21c3c23882cb05aa0eb4acd93c529ba02549da83f30526157c51285770046017c063802b001e0374005848d08060a2204ac2d32b360e8c38782d10596025461e82ff01ce2554361833322d9025616582d5017e4f141d682d32b36008c01583a329ba1c3c16882cb014e06f406e800b01aa16b40ae82fb08060894088824304aa06a4571887f0372070c15440598e1e01640e5811d012a0e8c1d681cb07524f4c0ad4095845214fc0eb82f30aee195c16583a3075a0b4404a419185fe035c72781fc8257019417f918e812b084417f82b6810b175449f806480b30b441d6808500b204ac1a5826680b3195c1d483f1045214fc23882cb07460eb411682f3061a12340c8830d018e0164145806f05120c0c0bc809485130bec11282a8845b08a429f857284530eb4387800683af0b4416983a9106104be7d58fa305123bd2088c12f0221067624680c39eca0bec0ce403986ee05a42f083c4801b0bec01c800d09e213ac35540398072030c972412f825e2bf2088c11115f90566116815881a308a407e868103ae28944bf89ab26e500060688000863740bc1428f0e85570aaca48430da6860632184c435054d03561d6802301a904563618115187a0b2c4aa80e725fa0df4199966680d701ac16f414d861205345b0430986fe0392149c54705260bca01dca95157229fc01d8a8e860b183c668408d933202343a542b38566418a16bc53f0de90b2618281752e110b0605b8aee826704cc2e442878a6e49fc38d8b2b069d095612180170351039e61e80e7050e04545a2865b171506ae1d6875a83370b7c0358c3c83272a8c68e8a80825f0dc41b582d6824301c49d696b90ae9017662a861700b904669a98aaf26a104260c9811920f6064c08c81ab1e6d01c603881210d8a1b1c34083932706478c9e9866f16aa299c26f8c3880e301c40848121025e13a45ae412f8242155434096a70d8e1bfc38091af06c64f4c83b819b0362440ca6d8f8c82131b1c10b87d700e31b1c340839306c605a42ba868107260d8c338867f0d8e0484160827727064f4c9da86c5041e478c30782550e1e01c40ba853302d20574084809727a21b942218315102a1f34a85824b01b904261c9867f0d8e4ed434091e304aa0d8c307867102420b0413b938327a61b14107870f00e203660b4820480e34ed40b0803502d201c408483ab08ca15f4155812f01b230242a4853705910366272853b01b104be9e09375089901c60b493b5025e14dc29d8c0900e205c49ce83de80e30ebc206807085931a8c8d842c18dfe0b02084d30d02110b0638781210d8e1a04380938327a61554092906507120b04167821709d241da13bc3932735065618a934306d101fe03f82c92cf9053e89d85e122790486363822281cb01dc5a040b1816236b2059c579031901de5d48077175616f45d74077973e03940598add04ee1a7c03b8bb30d7a2e9c152861b175102ce03b8bb3173e1af413b80b3175a001418440b3829e01dc5d986bd016503960a7807717661af40908bad061a02ce5d3827701ca2ea434d85fb173e02cc4e4861f00ee2ecc31a855725e21bcc5d288270e3627f437281db0a664ce4ac9857b02c6059c0ca40e584ee2e7c05989c90c3e0b2c321807717662ebc3498ba70a4a4bc44138ba50e3627f437281db0a6652cc08f85cd0cb253dca73818e81670b2c0b58621271222340148ba903ba2ebc5d38077176609dc30d869b14ea02c429292f11056209c5d287e50e3602cc2d389fd271e03941d083c103b614cc21e430d82422eb40a7864300ee2ecc5cf827715ba0dc416589c90c4229d40588baf174e149441487bf0cb2174422284e92432088a090c14f061a) (ReplayFast.packedGroup 6 0x4c38c92e50f5a0a54012813906b210d41ed819f1f01003e52c809b055204ba005c39300b64ed401a8003008205ec1d482812bd60eb40098009014a11c451285ed2bfa1034094843b165e017c007849f0e4a002c11292a70e7e01141e4812e801f0a0402d896d07520e4c00180412bd64ed40dd801300120eb403886df027a12a41af83b526ca0be4381800e80830eb48ef82128007016c1c983ad0502293c00180410e0601940bc806080cb0e4c02d83ad00ca477c22e928c80cb000c0208117002600241f9805b149e0e4c9da828102ca57ac03680350376016c1d68393002601c42ba869107720aac50a80dc8083045c009800900b60e4c9da83ad00e21c24a4b818d0c0605940bc803503760aac2328a8c8007016c1d68393002627a4032818d02f2000c0208fd480cb016c527839305020eb438180612bd605a40bc829d0499018636f928d037a17f40c3405b802601840328393276a016c15a82810392157c03b949707ba0034107817500dd01de1c98061050207242af81410026016c15a807700f60944043844b03d501ee009805b056a018403b8393050207242af814100ca26f41d581050712043c0d2831a80ef0e4c14081c90abe01949da816902ea01b4107806f85fa01ea036c169007215d2032c393050209dc8ef817129b605cc13a86cb02ea4aac03d829d00124a62030c39300c2019403887090c0a04641d7406580c21b7c1d781e30cf24d4c1b1406180c206f402d807102d20ebc03280130aea01cc10093750896192c06e4065802a004c1d7820126ea112c0784061850201c42af883300e6048202dc39300b60184210810926a60eba030c05b050201849a1823280c3065405f867900fa03fa02dc28100b6036c2af405b80e2004c030805b00120504062816502c205d40b893b5253212940dd803523c60ed430287bb0e1101860b482c927a6031202dc05b0282031202dc14902ea0a747ad90470362458202cc4ed0235015611880e0807706d402a402b88d20c4200ec39702a5005603893ac8027004c0be82a316b608d461d8015003a0a8c29b802b0546025c372402d981e00ae40a87cd24021e5200ac015003a142c0d94015807600ac072801302fa0074285801504f20e4c00a801d0a165be402c401580b60e4c1518c550d264ed400e86452d4e093c1b2807f05e2057400a802d0dca20543e693c880b70e4c01c805994da4ed402c8c4c80734ed49b2831907ce00e202ccb5b071216a40fc820f029d00ae0158c5880770074285827e807305840f9402b987600742b38b5b2852209c38d82a3181e311200ec2eb007600ac5ee801d19a62d6c62a82a306fe30bc01c81250a7e11840418b2302d6047c68188d10b7a0eec9b28d0880570bac6178039054614fc01d802b08c2315400e8b5b044601dc274833515f605ac08f8c4511a216f41dd9365189900e615180131816007421184ff193a31545ad81250aaa00e40798bc906fe020c0558b0c8073004c01c8c08807700e461740158d8e117c1ca8753097a005406d820b038e4ea40c18088803b00746174023872a110c125918a803b0bac3638571274e008c01d8059074614fca018163040656fc1cc8443268602042fd860f074a00740658446803b0a8c27e956301d6007424640598a7e5c2201dc01302f9008e2b8839307b9004e0098c3b05462d6c011855b0d3a14ec1c3802b1a1900b69e882a2805708d4151402396b6008c015801380263162015c2a318761af45c38c2e804700e4072401398aa09ec072876b08e20d240098b5b004613fc01585e106ee15d2015c07107260a8c34e84710da24e9ca4b93ad235e0e2401d82db1461008e038834900262d6c01593a7072601cc01c8023199500ae1c9807100e615c46178023854630ec14b8afa803b16241b6836f1369005636d8753058a51a41d7824502ae09d2009c33f04fd003e0ce8294801b01c49a6400381f20024b1940018746003c32b800113d2000c37882d105960b541d6855f001a21cc12080230af21192006c00f05960b541d1855f00020b441d6820501b205b4b29800d0309003e32b800113d2000c37882d105960b541d183ad001e0824af5801503d2004c01180a701f5005616580030de2029c0078657000227a400a81c50caa19441d482d105960e8c1d68061040a05e42918143067a292409c8134801f0e8c1d6818d0cae00044f482d105aa0eb40158205053a18f4439800f0316008c32a801c8057000416882cb05aa0e8c1d686dd0ca219540c381e50026003652781bc800700041d180030a8e1c3c00683dd13d2156429c400d8006151c00082d105960b541d689e9040a21cc32b8465017e008a001c00105960e8c1d6800d0e1e27a41808003040a32f418683f4803b04340f240038caa0b4432882d50dba07941d182cb075a000c00e81848007195416a82cb0dba02fc328800107461c3c4f48301075a00ac0a180030a460fd2015c16702d21954168865105aa1b740f28657075200044f4870f05960eb40ec81d51492090cb2a825b0046004c2688b3c803b293c0d5400f85a20eb4a2c802a801b1c3c00084ff13d20b2c1d183ad07c2116c10286dd0cae194432a81870af601947c6819f220500061d1800f04de000400e802d00b2511c1b1800c80b30e8c02c8651075a16e4000870f05a20b542bc86dd0a7e)))) (q (q (ReplayFast.packedGroup 6 0x11c401a403786f65c2401ac9e90022000c4b18217086a018c0ed82a709ca11442e4853b0d3a3a0c40d8247008d006605682dd18160b3403986a50f6900561d2800f801201040078009003200d41d79353002a4f8c9a14035801e229c00c800f00120ebc9a980148033003c012800902920eac0b4817502e20c4cae085790112023c1d3808b05f60bda007c00906ca02a402892d30282006400780b50af1003e1b280a900a24b4c1d68141018a07241b182f1001e4f9c31991df004a00240bf818104e600d41da809303a6087c00c857b0dfa130c1f1805f020e069c2228257024e132419d403580a205041b280a925a60eb49468035251a183c1b280a900a24b4c0a0801906c61a3400783bf0d0206fc935804b030205fc1d680c5004a18940e381c90012011424883ab034e137418b813f080a15dc36680370a7e30f4141847480a34a3430285fd06c60bc41b291df0dbe01440c29527037a04a403e81e480a34a345278315037900560ef8014804b002401289f914e60e245b04025804a025c000402586f60d94127800900a201540aa802500fd01569da8365049e57043744051a76a0d949f1824f075e07841d780550dd1013608186e6809300144f44047839a2d52021c9eb004217045b4403b987a0b7c001803b17ae2f0430b813b266201bc5e5403b85be185c01d854f0a6e057c3e8801f06da2bf40028c6500864cc201dcc7900d600ec2ac843512ae254c16f836d06de2bf40028c0907ae02142e48c9f103e13ac277871d0b2a070c0768cf5070608f405b85bb085a33da01dc559086a18b416f86170dd6017424c8373102a07040e19201080a00ec50393df170100ee4ab895304b203b43bc8b80802b00ec00a40438d26086a020c155000100fe08186e48077021c01d8f0f0342405a01ac1eb00c1006603a8056802b02540b7400d80560054182931f00ed001e003809705d25884124805b02ee00fc3db40078012001c04b809b006a09644f4855b001a4aac1bb81af06f614cc0368627003a1be4213882b10521da43df8019008e010416f81030bc60a4462781f916b9010621389e90ab61be441487bf008e00643be8041051e00f614d803d04d9010603389e90ab61be441487ab10561da42f1828d0522076c0268215008652bc0288041038210ca023ca6f008e28a200cc8290f7e27a42ad80490032010405b8a6f008f076c48b8a3a8083300441487bf0f5627a45f98043295e1dac47c804704d603a200cc2c11451003601a800713d2156c04b8041013653041248079017e016c00082bf04b2081414e857907d60a64048914922d63e3c0508ff5019e0a140649189001a0062003c09707e602742bc86df049201e404d80bf00b602bc00082990122001c032817b0cf21a04007815108560ed45028100800f03d400340a1a6a202541cf816e813b0fcc1f783f30492025c03c809b017e016c00082bf24ba15e414c809508561234048816f02f60c1c01f80c305ee102a01ac0350575026e00d809c813314cc1bb8136806b025c5808c5d013204dc04b8b0118ba026461a801b188201045b086b705b60ccc04d877b0f8220141118035013b00941c892c8806b2d8453994c1071200d4961832881371c6c9c78c4a81331b7c9bb92ab06ee06bc16c837b0a7e00ac0368b6103b629cc00e86b70666314c47c81f90a21025e0018154812b1d3c3434091949e07ea045c2b3057a3e3c0d890788113037c096905b03623db2043c03b034606dc781401f8a9e09f400f40858c2e02e43fb871b050e1724604408388c252cca01959305ae13141e5408182d6118429f811f019a23442bd809c8047187c68640038c8e000a009c64700450006000801280f70b84009405d8c8e017203cc0b1002501de098801280e7191c12f40718c8e07fa017c02f002501be323809680db05140094065844e004a031c6470bb10186069801280b736b400940458c8e4f3a020d61b002500e693a8012806b5954009402b832e004a012c63f0025007631d8012803718840094015858e004a008c70f002500361728a371456506c51640098e1e000e0048393000601c4009800d002a15d40398010802b004c0018009001a0e4c05480c10ae205a415c844327a6049a008c013000600240068011072615d400e8039054200542e08a7c802b1a4c2e09331153d00461c989e9187a0fcc2ba80390b822aa2006c39300e2005438483dd001a0574008801b058629e461e8a9b0d2603da00dd497003a006c2e082e680371a4c9f088150f9a006c2e08517153d007657e8193059d006e2e095d280130e4cb1f80092b82571a004c39301524f8c00d96a7072658fc12783610c8a007415880d12d4e191412783930562007405d80a9001e58fc0b48361002615d401580250012081412640258026002414e401b906602f2007c2ef04c1002ea3482448007016c1d4839300060ba4920806300f1000e007800b0006016c1c980a901b20102007c00b0006016c1c993b505020ea41d68377031e056414e8253144a45f414a400b8006016c1c980a9075a004c004800b031e062494c80e304ee0822005c0030726016c020816100b60e4c001804102f60ea414095eb075a004c00480a508e24ed451280350762002c13b8151079a02441da823b165e4d9400d825d03ce056c21d93d3095e003c185825d014a) (ReplayFast.packedGroup 5 0x24012800f186a0e8c1f981db000e172440e8769180a342c013400782d20f142a383f303b60054004809916c2001c4f38c5d09da005c40d881f0f7e1c742e88591160210c401e401d8046007400a8009004f001c4f34023802a0024539401d801200542a78537046e301200bc01527fa1a4c62e4015802e001c0118017004a006400e801514ce277457b8c3d0c6e0ce200ac023002e00540b4815d003200742ad803704d2007453289db2c262bd2011c017001e00541ae816902ba009400e88cd03b60a744f4869d0ab6122c5a982211a19005601a8001002e0054017803c802b007400b80150a66009400c802714ce28a44ce8a3b0ab61a7c0114027803a00e45aa89bd004e2b2a01cc01d002a14cc94488270e364e3c4ef8533003a040c9fe4037802e0064a0f94291475005600b8015003200741bb818b0312048ca2c8a4f011a0bf414e837111660bda01ac039006a156c6394035803a00dc00b80251292209c38d93e100720a7400280348073005c012801d006e05a41bb83f3078a14cc0ed85470dc604cc5aa40378d3a014c0814035803a185c3158017000e00fc0cd82fd06720bda014c04915ed005e01a80e5003a00a42e3801715f900d601480e5003a2b2c1388b548053007401a8b5501ca2d743588693005208741b7861f054a2d32014c03516ba052c000801b00524e2401a8b5d003a2d545ab8037111a077401c8525169900e641588270fca1c6c4518a9d271e0f040ed8533045d00de00e803516ae000400d802927122d743588b5501ca28ecb7e88270e362a749c781db0a66047c1178781013e081c2de803916b100d6072801707021af400e86f1006e30f40208c470d36186c01a9408808330f4040806a806f00740ed80370a7627a201bc01d0d3a039400b83810d7a2dfc01a81ef281100d62ab8c00803b0b3414d80370de20b7c187800700320a8431b928910561fa401a8001003a0a3c017800f073e283c0ed8059053e05a401ec06127e5007614d928910521efc3be86bd0d3200f42eb8333003a088c1b38bce806b0bb41318035054100de012838101c900d615a864d06120b3200cc391001d000e0088047006a006400885dd0006258c010853f03b500d600889e9006a001405640358022000c4b182cd06da185c17a804d10361df4b7982b9187a27a429f83952e12088c019c03316a90066008801903b600140568011006a10d4153800312c6185c2ee8071066a011a01ac011086a0a9c30b801903b6118400189632e12080c2b8837b015a14ac081815d26d50066008800312c611c401b803508ce080c2b880ad0a561a940ae8019086a0a9c30b936a806b)) (q (ReplayFast.packedGroup 4 0x17440fb84e300f6003462981f914e5002e00d86b708c21a4c00a86dd02d6020ca59811f271205740b184e3189612ac1d0861b078200ac53987f50f221e3c3f287bf0b4e08fc3674009802a31743498005186a1b7400080e5029a2d842b787210a7e279c00d80091602020c9c4815d02c6312c1d0938f005620543e28a7280130db4199918d073e45c2002c0151882039400a853716c200b46254003800e0394007815f0006004400980690a6e06b4004801f03b60db400289a5145219141ca82c500165052009c61702be00ec014869327224daa007c00301ca00445a9800f15ea00140ed80210075003e6148b5306fe0db43a1801314c9000e07280110006003c0ed853f2b4e006400b821704460014018801d0e0e008c5ae8acb09d20db48ca402386fe049482f401d8aaa472483984e9024a2d7200cc53f002215c4077401781ca004400781db000a2bdc1b68223187a0fb440d877d0065003e23889e90d3a000c008853b0b92207c38e833104461b1c2338571274e5c040078559193e569c060876b1f1602dc537400f800600442e4881f0e3a0cc411186c70ae24e9c238861701ca003c57796f314bd003e23385712e021b1c008816b02160f2c0f881d1076a013c0218c008013185ca1240078032001c00a80091881001e0118015003a) (q (ReplayFast.packedGroup 1 0x416f85cb04550006003800302aa005400482390a6631743498005186a1b7400080e5029a2d8417186b70e42279c0058b010cc60ccc3bd880b0652) (ReplayFast.packedGroup 0 0x5400082bb0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33759 : (runProg 6 (evenMask 217) (s33759,get4 s33759 0) p33759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h38 h52 h64 h78 h91 h94 h96 h102 h103 h112 h114 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33759 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,Z7180,(R u1 Z4 1)⟩,⟨Z942,Z5161,Z942,Z942⟩,⟨(R u4 Z1836 4),(R (R (R (R Z5660 u38 38) u102 102) u103 103) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),Z6390,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4266 u38 38) u102 102),Z7298,(R u68 Z170 68)⟩,⟨Z1129,(R (R Z5265 u103 103) u124 124),Z1129,Z1129⟩,⟨Z2157,(R (R Z5736 u103 103) u112 112),Z2157,Z2157⟩,⟨(R u121 Z2938 121),Z6664,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4503 u38 38) u102 102) u124 124),Z7479,(R u65 Z428 65)⟩,⟨Z1310,(R (R Z5362 u38 38) u102 102),Z1310,Z1310⟩,⟨(R Z2290 u112 112),(R (R Z5838 u112 112) u114 114),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R u128 Z3244 128),Z6901,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4692 u114 114),Z7718,(R u78 Z693 78)⟩,⟨Z1566,(R (R Z5485 u91 91) u124 124),Z1566,Z1566⟩,⟨Z2458,Z6126,Z2458,Z2458⟩,⟨Z3578,Z7017,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3879,Z7199,(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z5190 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5676 u38 38) u102 102),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 Z2783 117),Z6466,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4313 u91 91),(R Z7359 u94 94),(R u65 Z218 65)⟩,⟨Z1169,Z5288,Z1169,Z1169⟩,⟨Z2180,Z5760,Z2180,Z2180⟩,⟨(R u57 Z2954 57),Z6725,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z490,(R Z4547 u103 103),(R Z7525 u94 94),Z490⟩,⟨Z1346,(R Z5398 u112 112),Z1346,Z1346⟩,⟨Z2325,(R (R Z5860 u114 114) u124 124),Z2325,Z2325⟩,⟨Z3341,Z6920,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z714 15),(R Z5073 u91 91),Z7770,(R u15 Z714 15)⟩,⟨(R u96 Z1640 96),(R (R Z5522 u38 38) u102 102),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6190,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3620,Z7068,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4158,Z7229,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5215 u91 91) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2056 u38 38),(R (R (R Z5692 u38 38) u102 102) u112 112),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2843 117),(R Z6534 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z4374 u38 38) u102 102),Z7414,(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1207 u32 32),Z5309,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2216,Z5784,Z2216,Z2216⟩,⟨(R u57 Z3014 57),Z6782,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4612 u124 124),Z7609,(R u4 Z563 4)⟩,⟨(R Z1420 u32 32),(R (R (R Z5419 u38 38) u91 91) u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u78 Z2384 78),Z5982,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3418,Z6940,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5096 u91 91) u114 114),Z7819,(R u15 Z765 15)⟩,⟨Z1712,(R (R Z5539 u103 103) u124 124),Z1712,Z1712⟩,⟨(R u52 Z2671 52),Z6258,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3718,Z7098,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4208 u38 38) u102 102),Z7260,(R u4 Z153 4)⟩,⟨Z1093,(R (R Z5248 u38 38) u102 102),Z1093,Z1093⟩,⟨(R u121 Z2115 121),(R Z5709 u103 103),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2918 57),Z6602,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4480 u38 38) u102 102),(R Z7448 u94 94),(R u68 Z371 68)⟩,⟨(R u57 Z1245 57),Z5330,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2241,Z5812,Z2241,Z2241⟩,⟨Z3158,Z6831,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4651 u112 112) u114 114),Z7656,(R u78 Z631 78)⟩,⟨(R Z1495 u94 94),(R (R (R Z5453 u38 38) u91 91) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u15 Z2414 15),Z6050,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3505,Z6983,Z3505,Z3505⟩⟩,⟨⟨Z885,(R (R Z5134 u38 38) u102 102),Z885,Z885⟩,⟨Z1790,(R Z5571 u112 112),Z1790,Z1790⟩,⟨(R u53 Z2724 53),Z6322,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3762,(R Z7133 u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3858,Z7184,(R u1 Z10 1)⟩,⟨Z966,Z5170,Z966,Z966⟩,⟨(R u68 Z1851 68),(R (R Z5664 u38 38) u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),Z6414,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4282,Z7304,(R u68 Z174 68)⟩,⟨Z1146,Z5269,Z1146,Z1146⟩,⟨Z2162,(R (R Z5741 u103 103) u114 114),Z2162,Z2162⟩,⟨(R u121 Z2942 121),Z6677,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,(R (R Z4507 u38 38) u102 102),Z7492,Z440⟩,⟨Z1317,(R Z5375 u112 112),Z1317,Z1317⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5843 u112 112),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3263,Z6905,Z3263,Z3263⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4706,Z7727,(R (R u78 Z701 78) u94 94)⟩,⟨(R u15 Z1570 15),(R (R Z5492 u91 91) u112 112),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2465,Z6142,Z2465,Z2465⟩,⟨Z3586,Z7023,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,Z7212,(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R (R Z5196 u38 38) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1995,(R (R (R Z5680 u38 38) u102 102) u112 112),Z1995,Z1995⟩,⟨(R u53 Z2807 53),Z6482,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4330 u91 91),Z7377,(R Z249 u14 14)⟩,⟨Z1177,(R Z5293 u112 112),Z1177,Z1177⟩,⟨Z2186,(R (R Z5768 u112 112) u114 114),Z2186,Z2186⟩,⟨(R u121 Z2979 121),Z6740,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4566 u114 114),Z7533,(R (R Z540 u79 79) u91 91)⟩,⟨Z1363,(R Z5403 u114 114),Z1363,Z1363⟩,⟨Z2342,(R Z5866 u124 124),Z2342,Z2342⟩,⟨Z3355,Z6924,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z718 15),Z5078,Z7783,(R u15 Z718 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R (R Z5526 u38 38) u102 102) u114 114),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2613,Z6210,Z2613,Z2613⟩,⟨Z3639,(R Z7072 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4166 u114 114),Z7235,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5220 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z5696 u38 38) u102 102) u114 114),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨Z2875,(R Z6550 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u4 Z340 4),(R Z4394 u112 112),Z7423,(R u4 Z340 4)⟩,⟨(R u96 Z1213 96),(R Z5313 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2223,(R Z5789 u112 112),Z2223,Z2223⟩,⟨(R u121 Z3039 121),Z6795,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4625 u114 114),Z7627,(R u68 Z577 68)⟩,⟨Z1447,(R Z5429 u91 91),Z1447,Z1447⟩,⟨Z2402,Z5998,Z2402,Z2402⟩,⟨Z3462,Z6964,Z3462,Z3462⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5103 u38 38) u102 102),Z7834,(R u96 (R u78 Z798 78) 96)⟩,⟨Z1736,Z5547,Z1736,Z1736⟩,⟨(R u52 Z2675 52),Z6272,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3729,Z7110,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4228 u112 112),Z7269,(R u4 Z157 4)⟩,⟨Z1105,(R (R (R Z5252 u38 38) u102 102) u114 114),Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R Z5717 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),Z6618,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4488 u38 38) u102 102) u112 112),Z7456,(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),Z5336,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,(R Z5819 u112 112),Z2248,Z2248⟩,⟨(R Z3181 u64 64),(R Z6845 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4656 u112 112),Z7679,(R u78 Z635 78)⟩,⟨Z1499,(R (R Z5459 u91 91) u103 103),Z1499,Z1499⟩,⟨Z2418,Z6066,Z2418,Z2418⟩,⟨Z3540,(R Z6995 u94 94),Z3540,Z3540⟩⟩,⟨⟨Z895,(R Z5140 u103 103),Z895,Z895⟩,⟨(R Z1813 u103 103),Z5582,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2728 53),Z6336,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3799,Z7146,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,Z7190,(R u1 Z14 1)⟩,⟨Z970,(R Z5176 u112 112),Z970,Z970⟩,⟨(R u68 Z1862 68),(R (R Z5668 u38 38) u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),Z6429,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4292 u114 114),Z7334,(R u1 Z186 1)⟩,⟨Z1155,(R Z5274 u124 124),Z1155,Z1155⟩,⟨Z2167,(R (R Z5750 u103 103) u124 124),Z2167,Z2167⟩,⟨Z2946,Z6692,Z2946,Z2946⟩⟩,⟨⟨(R Z465 u14 14),(R Z4524 u103 103),Z7509,(R Z465 u14 14)⟩,⟨(R Z1335 u94 94),Z5380,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2302,(R Z5849 u112 112),Z2302,Z2302⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6909,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4720,(R Z7742 u94 94),(R u15 Z706 15)⟩,⟨(R u96 Z1581 96),(R (R (R Z5496 u91 91) u114 114) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2475 u64 64),Z6154,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3594,Z7038,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4127,Z7219,(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),Z5204,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,(R (R (R Z5684 u38 38) u102 102) u124 124),Z2030,Z2030⟩,⟨(R u53 Z2817 53),Z6501,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4346 u91 91) u114 114),Z7398,(R u78 Z268 78)⟩,⟨Z1181,(R Z5299 u114 114),Z1181,Z1181⟩,⟨Z2194,(R Z5773 u112 112),Z2194,Z2194⟩,⟨(R u57 Z3000 57),Z6752,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z546,Z4584,Z7574,Z546⟩,⟨Z1396,Z5408,Z1396,Z1396⟩,⟨Z2347,Z5895,Z2347,Z2347⟩,⟨Z3375,Z6928,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z722 15),(R Z5082 u114 114),Z7791,(R u15 Z722 15)⟩,⟨Z1659,(R (R Z5530 u38 38) u102 102),Z1659,Z1659⟩,⟨(R Z2660 u116 116),Z6218,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3651,Z7077,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4178 u124 124),Z7243,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),Z5227,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2086 57),(R (R Z5700 u38 38) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2894 128),Z6570,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4406,Z7431,(R u4 Z347 4)⟩,⟨(R u96 Z1223 96),(R (R Z5320 u91 91) u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2232,(R (R Z5796 u112 112) u114 114),Z2232,Z2232⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6803,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4636,Z7637,(R u68 Z586 68)⟩,⟨Z1470,(R (R (R Z5445 u38 38) u91 91) u102 102),Z1470,Z1470⟩,⟨Z2406,Z6014,Z2406,Z2406⟩,⟨Z3472,Z6968,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z843 65),(R Z5112 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u114 114),(R Z5559 u112 112),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u52 Z2680 52),Z6284,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3737,Z7115,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4247,Z7278,(R u68 Z162 68)⟩,⟨Z1118,(R (R Z5256 u38 38) u102 102),Z1118,Z1118⟩,⟨Z2136,(R Z5724 u103 103),Z2136,Z2136⟩,⟨(R u121 Z2930 121),Z6638,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4492 u38 38) u102 102) u114 114),Z7462,(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R Z5353 u38 38) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,(R Z5823 u114 114),Z2256,Z2256⟩,⟨Z3211,Z6878,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4662 u112 112) u124 124),(R Z7693 u94 94),(R u78 Z679 78)⟩,⟨Z1518,(R (R Z5466 u91 91) u112 112),Z1518,Z1518⟩,⟨Z2439,Z6082,Z2439,Z2439⟩,⟨Z3547,Z7003,Z3547,Z3547⟩⟩,⟨⟨(R Z914 u114 114),(R Z5146 u103 103),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z6354,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3806,Z7160,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,Z7194,(R u65 Z20 65)⟩,⟨(R u52 (R u4 Z980 4) 52),Z5183,(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u53 Z1888 53),(R (R Z5672 u38 38) u102 102),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2757 53),Z6450,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4309,Z7347,(R u65 Z208 65)⟩,⟨Z1161,Z5283,Z1161,Z1161⟩,⟨Z2176,(R Z5755 u114 114),Z2176,Z2176⟩,⟨(R u57 Z2950 57),Z6718,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z476,(R Z4536 u103 103),Z7516,Z476⟩,⟨(R Z1339 u94 94),(R Z5390 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2320,(R Z5855 u114 114),Z2320,Z2320⟩,⟨Z3327,Z6913,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z710 15),Z4730,(R Z7756 u94 94),(R u15 Z710 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5504 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6174,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3601,Z7047,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4142 u38 38) u102 102),Z7223,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5208 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2047,(R (R (R Z5688 u38 38) u102 102) u112 112),Z2047,Z2047⟩,⟨(R u53 Z2822 53),Z6512,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z310,(R (R Z4359 u91 91) u124 124),Z7403,Z310⟩,⟨Z1192,Z5303,Z1192,Z1192⟩,⟨Z2210,(R Z5777 u114 114),Z2210,Z2210⟩,⟨(R u57 Z3010 57),Z6767,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4600 u114 114),Z7599,(R u4 Z555 4)⟩,⟨Z1409,(R Z5412 u124 124),Z1409,Z1409⟩,⟨Z2354,Z5966,Z2354,Z2354⟩,⟨Z3412,Z6935,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z728 15),Z5087,Z7805,(R u15 Z728 15)⟩,⟨(R u65 Z1698 65),(R Z5534 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6238,Z2665,Z2665⟩,⟨Z3692,Z7089,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4194 u91 91),(R Z7251 u94 94),(R u4 Z144 4)⟩,⟨Z1076,(R Z5232 u124 124),Z1076,Z1076⟩,⟨(R u57 Z2095 57),(R (R Z5704 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2908 u116 116),Z6582,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4473 u38 38) u102 102),Z7439,(R u68 Z361 68)⟩,⟨Z1235,(R Z5325 u91 91),Z1235,Z1235⟩,⟨Z2237,(R Z5802 u114 114),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6818,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4644,(R Z7646 u94 94),(R u68 Z592 68)⟩,⟨Z1484,(R (R (R Z5449 u38 38) u91 91) u102 102),Z1484,Z1484⟩,⟨(R u15 Z2410 15),Z6034,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3493,Z6977,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5129 u38 38) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,Z5564,Z1782,Z1782⟩,⟨(R u52 Z2689 52),Z6306,(R u52 Z2689 52),(R u52 Z2689 52)⟩,⟨Z3756,Z7123,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4256 u91 91),Z7287,(R u68 Z166 68)⟩,⟨Z1125,(R (R Z5261 u103 103) u112 112),Z1125,Z1125⟩,⟨Z2147,(R (R Z5729 u103 103) u124 124),Z2147,Z2147⟩,⟨(R u121 Z2934 121),Z6656,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4499 u38 38) u102 102),Z7471,(R u65 Z418 65)⟩,⟨Z1299,(R (R (R Z5357 u38 38) u102 102) u114 114),Z1299,Z1299⟩,⟨Z2268,Z5833,Z2268,Z2268⟩,⟨(R Z3235 u64 64),(R Z6891 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4678 u114 114),Z7702,(R u78 Z685 78)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5478 u91 91) u124 124),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6110,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3572,Z7009,Z3572,Z3572⟩⟩,⟨⟨Z935,Z5153,Z935,Z935⟩,⟨(R u52 (R u4 Z1828 4) 52),(R (R (R (R Z5656 u38 38) u102 102) u103 103) u112 112),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u117 Z2739 117),Z6374,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3828,Z7176,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,Z7181,(R u1 Z5 1)⟩,⟨Z950,(R Z5162 u124 124),Z950,Z950⟩,⟨(R u52 (R u4 Z1837 4) 52),(R (R (R Z5661 u38 38) u102 102) u103 103),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 Z2744 117),Z6402,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4268 u38 38) u102 102),Z7299,(R u68 Z171 68)⟩,⟨Z1134,(R Z5266 u103 103),Z1134,Z1134⟩,⟨Z2158,(R (R Z5737 u103 103) u112 112),Z2158,Z2158⟩,⟨(R u121 Z2939 121),Z6673,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4504 u38 38) u102 102) u124 124),Z7480,(R u65 Z430 65)⟩,⟨Z1311,(R Z5364 u103 103),Z1311,Z1311⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z5839 u112 112) u114 114),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R u128 Z3245 128),Z6902,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u78 Z696 78),Z4696,Z7720,(R u78 Z696 78)⟩,⟨(R u15 Z1567 15),(R (R (R Z5488 u91 91) u112 112) u114 114),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2459,(R Z6130 u94 94),Z2459,Z2459⟩,⟨Z3582,Z7018,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,Z7204,(R u65 Z25 65)⟩,⟨(R u52 (R u4 Z989 4) 52),Z5192,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1982,(R (R (R Z5677 u38 38) u102 102) u124 124),Z1982,Z1982⟩,⟨(R u117 Z2788 117),Z6470,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4322 u38 38) u91 91) u102 102),Z7364,(R u65 Z219 65)⟩,⟨Z1172,(R Z5289 u124 124),Z1172,Z1172⟩,⟨Z2183,(R Z5761 u112 112),Z2183,Z2183⟩,⟨(R u57 Z2955 57),Z6733,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z493,(R Z4548 u103 103),(R Z7526 u94 94),Z493⟩,⟨Z1347,(R Z5399 u112 112),Z1347,Z1347⟩,⟨Z2330,(R (R Z5861 u114 114) u124 124),Z2330,Z2330⟩,⟨Z3351,Z6921,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z715 15),Z5074,Z7776,(R u15 Z715 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5523 u38 38) u102 102),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6194 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3633,Z7069,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4162 u112 112),Z7232,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5216 u91 91) u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z5693 u38 38) u102 102) u114 114),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2845 117),(R Z6538 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z334,(R (R Z4376 u38 38) u102 102),Z7416,Z334⟩,⟨(R Z1208 u32 32),(R Z5310 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2220,Z5785,Z2220,Z2220⟩,⟨(R u57 Z3015 57),Z6785,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4620,Z7620,(R u4 Z564 4)⟩,⟨(R u96 Z1431 96),(R (R Z5420 u91 91) u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u78 Z2393 78),Z5986,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3420,Z6942,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z767 15),(R Z5097 u91 91),Z7824,(R u15 Z767 15)⟩,⟨Z1726,(R Z5540 u103 103),Z1726,Z1726⟩,⟨(R u52 Z2672 52),Z6262,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3719,Z7101,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4214,Z7261,(R u4 Z154 4)⟩,⟨Z1098,(R (R Z5249 u38 38) u102 102),Z1098,Z1098⟩,⟨(R u121 Z2117 121),(R Z5712 u103 103),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2920 57),Z6606,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4482 u38 38) u102 102),(R Z7449 u94 94),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),Z5331,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z5815 u124 124),Z2242,Z2242⟩,⟨Z3178,Z6833,Z3178,Z3178⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4652 u112 112) u114 114),Z7673,(R u78 Z632 78)⟩,⟨(R Z1496 u94 94),(R (R Z5454 u91 91) u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2415,Z6054,Z2415,Z2415⟩,⟨Z3506,Z6986,Z3506,Z3506⟩⟩,⟨⟨Z888,(R (R (R Z5135 u38 38) u102 102) u124 124),Z888,Z888⟩,⟨Z1793,(R Z5573 u114 114),Z1793,Z1793⟩,⟨(R u53 Z2725 53),Z6326,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3763,(R Z7134 u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3859,Z7185,(R u1 Z11 1)⟩,⟨(R Z967 u91 91),(R (R Z5172 u112 112) u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1853 68),(R (R (R Z5665 u38 38) u102 102) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),Z6418,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z175,(R Z4286 u112 112),Z7320,Z175⟩,⟨Z1151,(R Z5270 u112 112),Z1151,Z1151⟩,⟨Z2163,(R Z5743 u103 103),Z2163,Z2163⟩,⟨(R u121 Z2943 121),Z6678,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4508 u38 38) u102 102),Z7501,(R Z461 u14 14)⟩,⟨Z1328,(R Z5376 u114 114),Z1328,Z1328⟩,⟨Z2295,(R Z5845 u112 112),Z2295,Z2295⟩,⟨(R u128 Z3292 128),Z6906,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4708,(R Z7735 u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1571,(R (R Z5493 u91 91) u112 112),Z1571,Z1571⟩,⟨Z2467,Z6146,Z2467,Z2467⟩,⟨Z3589,Z7024,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,Z7215,(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z5198,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2001,(R (R (R Z5681 u38 38) u102 102) u114 114),Z2001,Z2001⟩,⟨(R u53 Z2808 53),Z6484,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z4342 u91 91) u112 112),Z7383,(R (R Z250 u14 14) u38 38)⟩,⟨Z1178,(R Z5296 u112 112),Z1178,Z1178⟩,⟨Z2187,(R Z5769 u112 112),Z2187,Z2187⟩,⟨(R u121 Z2982 121),Z6742,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4574,Z7540,(R Z543 u91 91)⟩,⟨Z1364,(R Z5404 u114 114),Z1364,Z1364⟩,⟨Z2344,(R Z5867 u124 124),Z2344,Z2344⟩,⟨Z3357,Z6925,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z719 15),Z5079,Z7784,(R u15 Z719 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5527 u38 38) u102 102),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u52 Z2623 52),Z6212,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3641,Z7073,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4171,(R Z7238 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5221 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R (R Z5697 u38 38) u102 102) u114 114),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u52 Z2878 52),(R Z6554 u94 94),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4397 u114 114),Z7425,(R u4 Z341 4)⟩,⟨(R u96 Z1217 96),(R (R (R Z5315 u38 38) u91 91) u102 102),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2224,Z5792,Z2224,Z2224⟩,⟨(R u52 Z3067 52),Z6797,(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4627 u114 114),(R Z7633 u94 94),(R u68 Z580 68)⟩,⟨Z1450,(R Z5430 u91 91),Z1450,Z1450⟩,⟨Z2403,Z6002,Z2403,Z2403⟩,⟨Z3465,Z6965,Z3465,Z3465⟩⟩,⟨⟨Z811,(R Z5104 u103 103),Z7837,Z811⟩,⟨(R Z1738 u38 38),(R Z5548 u124 124),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u52 Z2677 52),Z6274,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3732,Z7112,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4230 u114 114),Z7272,(R u4 Z158 4)⟩,⟨Z1108,(R (R Z5253 u38 38) u102 102),Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R (R Z5718 u103 103) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z6620,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z384,(R (R (R Z4489 u38 38) u102 102) u114 114),Z7457,Z384⟩,⟨(R u121 Z1270 121),Z5338,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2253,(R (R Z5820 u112 112) u124 124),Z2253,Z2253⟩,⟨(R Z3182 u64 64),Z6857,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z644,(R Z4658 u112 112),Z7682,Z644⟩,⟨Z1505,(R (R Z5460 u91 91) u103 103),Z1505,Z1505⟩,⟨(R u15 Z2419 15),Z6070,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3542,(R Z6997 u94 94),Z3542,Z3542⟩⟩,⟨⟨Z901,(R (R Z5141 u103 103) u112 112),Z901,Z901⟩,⟨(R Z1814 u103 103),Z5583,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2729 53),Z6338,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3800,Z7152,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,Z7191,(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R Z5177 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1865 u116 116),(R (R (R Z5669 u38 38) u102 102) u124 124),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2753,Z6430,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z202 65),Z4298,Z7337,(R u65 Z202 65)⟩,⟨Z1156,Z5275,Z1156,Z1156⟩,⟨Z2173,(R (R Z5751 u103 103) u124 124),Z2173,Z2173⟩,⟨(R u57 Z2947 57),Z6713,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4528 u103 103) u112 112),(R Z7512 u94 94),(R Z466 u14 14)⟩,⟨(R Z1336 u94 94),Z5381,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2316,(R (R Z5851 u112 112) u124 124),Z2316,Z2316⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),Z6910,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4722 u124 124),(R Z7748 u94 94),(R u15 Z707 15)⟩,⟨(R u96 Z1583 96),(R (R Z5498 u91 91) u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2477 u64 64),Z6158,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3595,Z7041,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4130 u91 91),Z7220,(R u65 Z33 65)⟩,⟨(R Z1018 u116 116),(R Z5205 u124 124),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z2035,(R (R Z5685 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u53 Z2819 53),Z6502,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z277 u102 102),(R (R Z4347 u91 91) u114 114),Z7399,(R Z277 u102 102)⟩,⟨Z1182,(R (R Z5300 u114 114) u124 124),Z1182,Z1182⟩,⟨Z2196,(R Z5774 u114 114),Z2196,Z2196⟩,⟨(R u57 Z3001 57),Z6755,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4586,Z7582,(R u4 Z548 4)⟩,⟨Z1398,(R Z5409 u124 124),Z1398,Z1398⟩,⟨Z2348,Z5954,Z2348,Z2348⟩,⟨Z3376,Z6929,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z723 15),Z5083,Z7797,(R u15 Z723 15)⟩,⟨(R u1 Z1663 1),(R (R Z5531 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u116 116),Z6222,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3684,Z7079,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4179 u124 124),Z7244,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5228 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2089 57),(R (R Z5701 u38 38) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z2899 128),Z6578,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4410 u124 124),(R Z7434 u94 94),(R u4 Z351 4)⟩,⟨(R u96 Z1226 96),(R (R Z5321 u91 91) u114 114),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2233,(R Z5798 u112 112),Z2233,Z2233⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6806,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4637 u124 124),Z7638,(R u68 Z587 68)⟩,⟨Z1471,(R (R (R Z5446 u38 38) u91 91) u102 102),Z1471,Z1471⟩,⟨Z2407,Z6018,Z2407,Z2407⟩,⟨Z3488,Z6973,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z845 65),Z5114,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5560 u114 114),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u52 Z2681 52),Z6294,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3738,Z7119,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4250,Z7280,(R u68 Z163 68)⟩,⟨Z1121,(R (R Z5257 u38 38) u102 102),Z1121,Z1121⟩,⟨Z2138,(R (R Z5725 u103 103) u112 112),Z2138,Z2138⟩,⟨(R u121 Z2931 121),Z6642,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4493 u38 38) u102 102),Z7468,(R u1 Z395 1)⟩,⟨(R Z1282 u91 91),(R (R Z5354 u38 38) u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2259,(R Z5824 u114 114),Z2259,Z2259⟩,⟨(R Z3232 u64 64),Z6884,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4665 u112 112),(R Z7694 u94 94),(R u78 Z680 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5469 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6086,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3548,Z7004,Z3548,Z3548⟩⟩,⟨⟨(R Z915 u114 114),Z5148,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u4 Z1822 4),(R (R (R Z5653 u38 38) u102 102) u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z6358,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3809,Z7164,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,Z7196,(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R Z5184 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1891 53),(R (R (R Z5673 u38 38) u102 102) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2758 53),(R Z6454 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4310,Z7350,(R u65 Z212 65)⟩,⟨Z1163,(R Z5285 u112 112),Z1163,Z1163⟩,⟨Z2177,Z5756,Z2177,Z2177⟩,⟨(R u57 Z2951 57),Z6719,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4540 u103 103),Z7517,(R u78 Z478 78)⟩,⟨(R Z1340 u94 94),(R Z5391 u114 114),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2321,(R Z5856 u114 114),Z2321,Z2321⟩,⟨Z3331,Z6914,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z711 15),(R Z5058 u91 91),(R Z7759 u94 94),(R u15 Z711 15)⟩,⟨(R u96 Z1637 96),(R (R Z5506 u91 91) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6178,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3602,Z7050,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4144 u38 38) u102 102),Z7224,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1036 53),(R (R (R Z5210 u38 38) u91 91) u102 102),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2050,(R (R (R Z5689 u38 38) u102 102) u112 112),Z2050,Z2050⟩,⟨(R u117 Z2833 117),Z6514,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4361 u91 91),Z7405,(R Z328 u79 79)⟩,⟨Z1198,Z5305,Z1198,Z1198⟩,⟨Z2212,(R Z5780 u124 124),Z2212,Z2212⟩,⟨(R u57 Z3011 57),Z6779,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4604,Z7601,(R u4 Z557 4)⟩,⟨(R Z1415 u32 32),(R Z5415 u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2360,Z5970,Z2360,Z2360⟩,⟨Z3413,(R Z6936 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z729 15),(R Z5088 u91 91),Z7809,(R u15 Z729 15)⟩,⟨(R u65 Z1700 65),(R (R Z5535 u103 103) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2667 52),Z6242,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3696,Z7090,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4196 u91 91),(R Z7254 u94 94),(R u4 Z145 4)⟩,⟨Z1087,Z5233,Z1087,Z1087⟩,⟨(R u57 Z2100 57),(R (R (R Z5705 u38 38) u102 102) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2914 57),Z6585,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4474 u38 38) u102 102),Z7441,(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R Z5326 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2238,(R Z5805 u114 114),Z2238,Z2238⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6820,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z595,Z4646,(R Z7648 u94 94),Z595⟩,⟨Z1485,(R (R (R Z5450 u38 38) u91 91) u102 102),Z1485,Z1485⟩,⟨(R u15 Z2411 15),Z6038,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3495,Z6978,Z3495,Z3495⟩⟩,⟨⟨Z859,(R (R Z5130 u38 38) u102 102),Z859,Z859⟩,⟨Z1787,(R (R Z5566 u112 112) u114 114),Z1787,Z1787⟩,⟨(R u52 Z2692 52),(R Z6310 u94 94),(R u52 Z2692 52),(R u52 Z2692 52)⟩,⟨Z3758,Z7124,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4257,Z7295,(R u68 Z167 68)⟩,⟨(R Z1126 u94 94),(R (R Z5262 u103 103) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2149,(R Z5730 u103 103),Z2149,Z2149⟩,⟨(R u121 Z2935 121),Z6658,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4500 u38 38) u102 102),Z7474,(R u65 Z422 65)⟩,⟨Z1300,(R (R Z5359 u38 38) u102 102),Z1300,Z1300⟩,⟨Z2270,(R Z5835 u124 124),Z2270,Z2270⟩,⟨Z3237,Z6892,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z687 78),(R Z4680 u114 114),Z7707,(R u78 Z687 78)⟩,⟨Z1553,(R (R Z5481 u91 91) u112 112),Z1553,Z1553⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6114,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3574,Z7010,Z3574,Z3574⟩⟩,⟨⟨Z938,(R Z5154 u124 124),Z938,Z938⟩,⟨(R u4 Z1831 4),(R (R (R (R Z5657 u38 38) u102 102) u103 103) u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z6378,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3829,Z7177,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3840,Z7182,(R u1 Z8 1)⟩,⟨Z956,(R Z5165 u112 112),Z956,Z956⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R (R Z5662 u38 38) u102 102) u103 103),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u117 Z2745 117),Z6406,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4270 u103 103),Z7301,(R u68 Z172 68)⟩,⟨Z1135,(R Z5267 u103 103),Z1135,Z1135⟩,⟨Z2159,(R (R Z5738 u103 103) u114 114),Z2159,Z2159⟩,⟨(R u121 Z2940 121),Z6674,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4505 u38 38) u102 102),Z7483,(R u65 Z431 65)⟩,⟨Z1313,(R Z5365 u103 103),Z1313,Z1313⟩,⟨(R Z2292 u124 124),(R (R Z5841 u112 112) u114 114),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u128 Z3246 128),Z6903,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4698 u124 124),Z7723,(R (R u78 Z699 78) u94 94)⟩,⟨Z1568,(R (R Z5489 u91 91) u112 112),Z1568,Z1568⟩,⟨Z2461,Z6134,Z2461,Z2461⟩,⟨Z3583,Z7019,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R Z7205 u94 94),(R u65 Z26 65)⟩,⟨(R u52 (R u4 Z990 4) 52),(R Z5193 u91 91),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1984,(R (R Z5678 u38 38) u102 102),Z1984,Z1984⟩,⟨(R (R Z2805 u102 102) u114 114),Z6474,(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩⟩,⟨⟨Z225,(R (R (R Z4324 u38 38) u91 91) u102 102),Z7365,Z225⟩,⟨Z1174,Z5290,Z1174,Z1174⟩,⟨Z2184,(R Z5765 u124 124),Z2184,Z2184⟩,⟨(R u57 Z2956 57),Z6734,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4556,(R Z7527 u94 94),(R u15 Z512 15)⟩,⟨Z1349,(R Z5401 u112 112),Z1349,Z1349⟩,⟨Z2334,Z5864,Z2334,Z2334⟩,⟨Z3352,(R Z6922 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5076 u38 38) u102 102),Z7779,(R u15 Z716 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5524 u38 38) u102 102),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u52 Z2576 52),Z6202,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3635,Z7070,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4164 u112 112),Z7233,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5217 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z5694 u38 38) u102 102) u114 114),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2847 117),(R Z6542 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4382,Z7417,(R u4 Z335 4)⟩,⟨(R u96 Z1210 96),(R Z5311 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2221,(R Z5787 u124 124),Z2221,Z2221⟩,⟨(R u121 Z3036 121),Z6787,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4622 u112 112),Z7623,(R u4 Z566 4)⟩,⟨(R u96 Z1432 96),(R (R Z5424 u91 91) u112 112),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5990 u94 94),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3422,Z6943,Z3422,Z3422⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5099 u91 91) u124 124),Z7827,(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1734 u38 38),(R Z5541 u103 103),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2673 52),Z6266,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3722,Z7107,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4223,Z7262,(R u4 Z155 4)⟩,⟨Z1101,(R (R Z5250 u38 38) u102 102),Z1101,Z1101⟩,⟨(R u121 Z2119 121),(R (R Z5714 u103 103) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2921 57),Z6610,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4484 u38 38) u102 102),(R Z7450 u94 94),(R u68 Z373 68)⟩,⟨(R u57 Z1250 57),(R Z5333 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2243,(R (R Z5817 u112 112) u114 114),Z2243,Z2243⟩,⟨(R Z3179 u64 64),(R Z6839 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4653 u112 112),Z7674,(R u78 Z633 78)⟩,⟨(R Z1497 u94 94),(R (R (R Z5457 u91 91) u103 103) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u15 Z2416 15),Z6058,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3531,Z6989,Z3531,Z3531⟩⟩,⟨⟨Z890,(R (R Z5136 u38 38) u102 102),Z890,Z890⟩,⟨Z1799,(R (R Z5574 u114 114) u124 124),Z1799,Z1799⟩,⟨(R u53 Z2726 53),Z6330,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3780,Z7139,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,Z7188,(R u1 Z12 1)⟩,⟨(R Z968 u91 91),(R Z5173 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1857 68),(R (R (R Z5666 u38 38) u102 102) u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),Z6422,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4289 u114 114),Z7323,(R u1 Z176 1)⟩,⟨Z1153,(R Z5271 u114 114),Z1153,Z1153⟩,⟨Z2164,(R Z5745 u103 103),Z2164,Z2164⟩,⟨(R u121 Z2944 121),Z6680,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4510 u38 38) u102 102),(R Z7502 u94 94),(R Z462 u14 14)⟩,⟨Z1329,Z5378,Z1329,Z1329⟩,⟨Z2299,(R (R Z5847 u112 112) u124 124),Z2299,Z2299⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6907 u94 94),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4718,(R Z7737 u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u15 Z1572 15),(R (R Z5494 u91 91) u114 114),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2469,Z6148,Z2469,Z2469⟩,⟨Z3591,Z7028,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R Z7217 u94 94),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z5200,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2002,(R (R Z5682 u38 38) u102 102),Z2002,Z2002⟩,⟨(R u53 Z2809 53),(R Z6494 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R Z4344 u91 91) u112 112),Z7385,(R (R Z254 u14 14) u38 38)⟩,⟨Z1179,(R Z5297 u112 112),Z1179,Z1179⟩,⟨Z2188,(R Z5770 u112 112),Z2188,Z2188⟩,⟨(R (R Z2998 u114 114) u124 124),Z6749,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4578 u124 124),Z7558,(R (R Z544 u79 79) u91 91)⟩,⟨Z1367,(R (R Z5405 u114 114) u124 124),Z1367,Z1367⟩,⟨Z2345,Z5868,Z2345,Z2345⟩,⟨Z3359,Z6926,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z720 15),Z5080,Z7787,(R u15 Z720 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5528 u38 38) u102 102),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2639,Z6213,Z2639,Z2639⟩,⟨Z3642,Z7074,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4174,Z7239,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5223 u38 38) u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z5698 u38 38) u102 102),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R Z2883 u64 64),(R Z6558 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4398 u114 114),Z7426,(R u4 Z345 4)⟩,⟨(R u96 Z1219 96),(R (R Z5316 u91 91) u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2225,(R Z5793 u124 124),Z2225,Z2225⟩,⟨(R u52 Z3072 52),Z6798,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u68 Z581 68),Z4632,Z7634,(R u68 Z581 68)⟩,⟨Z1464,(R (R (R (R Z5443 u38 38) u91 91) u102 102) u103 103),Z1464,Z1464⟩,⟨Z2404,Z6006,Z2404,Z2404⟩,⟨Z3470,Z6966,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z814 1),(R Z5108 u112 112),Z7843,(R u1 Z814 1)⟩,⟨Z1740,(R Z5552 u112 112),Z1740,Z1740⟩,⟨(R u52 Z2678 52),Z6278,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3733,Z7113,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4234,Z7274,(R u68 Z160 68)⟩,⟨Z1114,(R (R Z5254 u38 38) u102 102),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R (R Z5719 u103 103) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),Z6630,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z387,(R (R (R Z4490 u38 38) u102 102) u114 114),Z7458,Z387⟩,⟨(R u121 Z1271 121),Z5339,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R Z5821 u112 112),Z2254,Z2254⟩,⟨Z3183,Z6869,Z3183,Z3183⟩⟩,⟨⟨Z645,(R Z4659 u112 112),(R Z7688 u94 94),Z645⟩,⟨Z1507,(R (R Z5462 u91 91) u103 103),Z1507,Z1507⟩,⟨(R u15 Z2420 15),Z6074,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3543,(R Z6998 u94 94),Z3543,Z3543⟩⟩,⟨⟨Z911,(R (R Z5142 u103 103) u114 114),Z911,Z911⟩,⟨Z1815,(R Z5584 u124 124),Z1815,Z1815⟩,⟨(R u53 Z2731 53),Z6340,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3801,Z7155,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R Z7192 u94 94),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),(R Z5179 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,(R (R Z5670 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u53 Z2754 53),Z6434,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4299,Z7338,(R u65 Z206 65)⟩,⟨Z1158,Z5281,Z1158,Z1158⟩,⟨Z2174,Z5753,Z2174,Z2174⟩,⟨(R u57 Z2948 57),Z6714,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4531 u103 103) u114 114),Z7513,(R u78 Z472 78)⟩,⟨(R Z1337 u94 94),Z5382,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2318,(R Z5852 u112 112),Z2318,Z2318⟩,⟨Z3321,Z6911,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z708 15),(R Z4726 u124 124),(R Z7754 u94 94),(R u15 Z708 15)⟩,⟨(R u96 Z1588 96),(R (R Z5500 u91 91) u124 124),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2478 u64 64),Z6160,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3596,Z7042,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4132 u91 91),Z7221,(R u65 Z34 65)⟩,⟨Z1023,Z5206,Z1023,Z1023⟩,⟨Z2038,(R (R Z5686 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u53 Z2820 53),Z6506,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z281,(R Z4354 u91 91),Z7400,Z281⟩,⟨Z1186,(R Z5301 u114 114),Z1186,Z1186⟩,⟨Z2198,(R Z5775 u114 114),Z2198,Z2198⟩,⟨(R u57 Z3002 57),Z6758,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4590,Z7584,(R u4 Z551 4)⟩,⟨Z1403,Z5410,Z1403,Z1403⟩,⟨Z2349,Z5958,Z2349,Z2349⟩,⟨Z3378,Z6933,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z724 15),Z5084,Z7800,(R u15 Z724 15)⟩,⟨(R u65 Z1689 65),(R Z5532 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2662 u116 116),Z6224,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3686,Z7083,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4186,Z7245,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5229 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2091 57),(R (R (R Z5702 u38 38) u102 102) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u128 Z2900 128),Z6580,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4418,Z7435,(R u4 Z352 4)⟩,⟨(R u96 Z1228 96),(R Z5323 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2234,(R Z5800 u112 112),Z2234,Z2234⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6809,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4638 u124 124),Z7640,(R u68 Z589 68)⟩,⟨Z1472,(R (R (R (R Z5447 u38 38) u91 91) u102 102) u112 112),Z1472,Z1472⟩,⟨(R u15 Z2408 15),Z6020,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3489,Z6974,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5127 u38 38) u102 102) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1764 u102 102) u114 114),Z5562,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u52 Z2683 52),Z6298,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3739,Z7120,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4252,Z7283,(R u68 Z164 68)⟩,⟨(R Z1123 u94 94),(R Z5258 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2140,(R (R Z5726 u103 103) u114 114),Z2140,Z2140⟩,⟨(R u121 Z2932 121),Z6644,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4496 u38 38) u102 102),Z7469,(R u1 Z396 1)⟩,⟨Z1288,(R (R Z5355 u38 38) u102 102),Z1288,Z1288⟩,⟨Z2264,(R (R Z5825 u114 114) u124 124),Z2264,Z2264⟩,⟨(R Z3233 u64 64),Z6886,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4668 u112 112),Z7699,(R u78 Z682 78)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5476 u91 91),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6092,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3550,Z7005,Z3550,Z3550⟩⟩,⟨⟨(R Z916 u114 114),Z5149,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u4 Z1825 4),(R (R (R Z5654 u38 38) u102 102) u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R Z6362 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3823,Z7167,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,Z7197,(R u65 Z22 65)⟩,⟨(R u4 Z984 4),Z5185,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),(R (R (R Z5674 u38 38) u102 102) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),Z6458,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4311,(R Z7353 u94 94),(R u65 Z213 65)⟩,⟨Z1165,(R Z5286 u114 114),Z1165,Z1165⟩,⟨Z2178,Z5757,Z2178,Z2178⟩,⟨(R u57 Z2952 57),Z6720,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4542 u103 103) u124 124),Z7518,(R u78 Z479 78)⟩,⟨Z1342,Z5392,Z1342,Z1342⟩,⟨Z2322,(R Z5858 u114 114),Z2322,Z2322⟩,⟨Z3337,Z6917,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z5061 u38 38) u102 102),(R Z7760 u94 94),(R u15 Z712 15)⟩,⟨(R u96 Z1638 96),(R (R Z5507 u91 91) u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6182,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3603,Z7056,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4146 u103 103),Z7227,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5211 u91 91) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2052 u38 38),(R (R (R (R Z5690 u38 38) u102 102) u112 112) u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2834 117),Z6518,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4366 u91 91),Z7411,(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1203 u32 32),Z5306,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2213,Z5781,Z2213,Z2213⟩,⟨(R u57 Z3012 57),Z6780,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4608,Z7602,(R u4 Z560 4)⟩,⟨Z1418,(R Z5416 u124 124),Z1418,Z1418⟩,⟨Z2380,Z5974,Z2380,Z2380⟩,⟨Z3415,Z6937,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5090 u38 38) u91 91) u102 102),Z7812,(R u15 Z731 15)⟩,⟨(R u65 Z1703 65),(R (R Z5536 u103 103) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2668 52),Z6250,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3707,Z7091,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4198,Z7257,(R u4 Z146 4)⟩,⟨Z1088,Z5234,Z1088,Z1088⟩,⟨(R u57 Z2102 57),(R (R (R Z5706 u38 38) u102 102) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2916 57),Z6590,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4475 u38 38) u102 102),(R Z7444 u94 94),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R (R Z5328 u38 38) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,Z5807,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6823,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z599,(R (R Z4649 u112 112) u114 114),(R Z7649 u94 94),Z599⟩,⟨Z1487,(R (R (R (R Z5451 u38 38) u91 91) u102 102) u124 124),Z1487,Z1487⟩,⟨Z2412,Z6042,Z2412,Z2412⟩,⟨Z3498,Z6979,Z3498,Z3498⟩⟩,⟨⟨Z864,(R (R (R Z5131 u38 38) u102 102) u112 112),Z864,Z864⟩,⟨Z1788,(R Z5568 u112 112),Z1788,Z1788⟩,⟨(R u53 Z2721 53),Z6314,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3759,(R Z7128 u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4258,Z7296,(R u68 Z168 68)⟩,⟨(R Z1127 u94 94),(R Z5263 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,(R Z5731 u103 103),Z2151,Z2151⟩,⟨(R u121 Z2936 121),Z6660,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4501 u38 38) u102 102) u124 124),Z7475,(R u65 Z424 65)⟩,⟨Z1302,(R (R (R Z5360 u38 38) u102 102) u124 124),Z1302,Z1302⟩,⟨Z2272,(R Z5836 u124 124),Z2272,Z2272⟩,⟨(R u128 Z3242 128),Z6895,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4682 u114 114) u124 124),Z7708,(R u78 Z689 78)⟩,⟨Z1564,(R (R Z5482 u91 91) u114 114),Z1564,Z1564⟩,⟨Z2455,Z6118,Z2455,Z2455⟩,⟨Z3575,Z7013,Z3575,Z3575⟩⟩,⟨⟨Z940,Z5155,Z940,Z940⟩,⟨(R u4 Z1833 4),(R (R (R Z5658 u38 38) u102 102) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),Z6382,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3830,(R Z7178 u94 94),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,Z7183,(R u1 Z9 1)⟩,⟨(R Z964 u91 91),(R Z5169 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1848 68),(R (R Z5663 u38 38) u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R Z6410 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4274,Z7303,(R u68 Z173 68)⟩,⟨Z1137,Z5268,Z1137,Z1137⟩,⟨Z2161,(R (R (R Z5740 u103 103) u114 114) u124 124),Z2161,Z2161⟩,⟨(R u121 Z2941 121),Z6676,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z436,(R (R Z4506 u38 38) u102 102),(R Z7491 u94 94),Z436⟩,⟨Z1316,(R Z5371 u103 103),Z1316,Z1316⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z5842 u112 112) u114 114),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u128 Z3247 128),Z6904,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u78 Z700 78),Z4704,Z7724,(R u78 Z700 78)⟩,⟨(R u15 Z1569 15),(R (R Z5490 u91 91) u112 112),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2463,Z6138,Z2463,Z2463⟩,⟨Z3585,Z7022,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,Z7209,(R u65 Z27 65)⟩,⟨(R u68 Z999 68),Z5194,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1986,(R (R Z5679 u38 38) u102 102),Z1986,Z1986⟩,⟨Z2806,Z6478,Z2806,Z2806⟩⟩,⟨⟨Z228,(R (R Z4326 u91 91) u103 103),Z7367,Z228⟩,⟨Z1176,Z5291,Z1176,Z1176⟩,⟨Z2185,Z5767,Z2185,Z2185⟩,⟨(R u121 Z2978 121),Z6736,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z517,(R Z4562 u112 112),(R Z7528 u94 94),Z517⟩,⟨Z1358,(R Z5402 u112 112),Z1358,Z1358⟩,⟨Z2336,Z5865,Z2336,Z2336⟩,⟨Z3353,Z6923,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z717 15),(R Z5077 u103 103),Z7782,(R u15 Z717 15)⟩,⟨(R u96 Z1649 96),(R (R (R Z5525 u38 38) u102 102) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2585,Z6206,Z2585,Z2585⟩,⟨Z3637,Z7071,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,(R Z4165 u114 114),Z7234,Z88⟩,⟨(R u117 Z1056 117),(R (R Z5219 u91 91) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R (R (R Z5695 u38 38) u102 102) u114 114) u124 124),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2859,(R Z6546 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z339 4),(R Z4393 u112 112),Z7418,(R u4 Z339 4)⟩,⟨Z1212,Z5312,Z1212,Z1212⟩,⟨Z2222,Z5788,Z2222,Z2222⟩,⟨(R u121 Z3037 121),Z6790,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4624 u112 112),Z7624,(R u68 Z574 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5428 u91 91) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2401,Z5994,Z2401,Z2401⟩,⟨Z3430,Z6962,Z3430,Z3430⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5100 u91 91),Z7833,(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1735 u38 38),(R Z5544 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2674 52),Z6270,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3726,Z7109,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4226 u112 112),Z7266,(R u4 Z156 4)⟩,⟨Z1103,(R (R (R Z5251 u38 38) u102 102) u112 112),Z1103,Z1103⟩,⟨(R u121 Z2121 121),(R Z5716 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),Z6614,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4486 u38 38) u102 102) u112 112),Z7455,(R u68 Z378 68)⟩,⟨(R u57 Z1251 57),(R Z5334 u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2245,(R Z5818 u112 112),Z2245,Z2245⟩,⟨(R Z3180 u64 64),(R Z6842 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4655 u112 112),Z7675,(R u78 Z634 78)⟩,⟨(R Z1498 u94 94),(R (R (R Z5458 u91 91) u103 103) u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u15 Z2417 15),(R Z6062 u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3536,(R Z6992 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z891,(R (R Z5137 u38 38) u102 102),Z891,Z891⟩,⟨Z1805,(R Z5576 u114 114),Z1805,Z1805⟩,⟨(R u53 Z2727 53),Z6334,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3789,Z7142,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,Z7189,(R u1 Z13 1)⟩,⟨(R Z969 u91 91),(R Z5174 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1859 68),(R (R Z5667 u38 38) u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z6426,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4290 u114 114),Z7332,(R u1 Z180 1)⟩,⟨Z1154,Z5273,Z1154,Z1154⟩,⟨Z2166,(R Z5748 u103 103),Z2166,Z2166⟩,⟨(R u121 Z2945 121),Z6690,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z464,(R (R Z4512 u38 38) u102 102),Z7503,Z464⟩,⟨Z1330,(R Z5379 u124 124),Z1330,Z1330⟩,⟨Z2300,(R Z5848 u112 112),Z2300,Z2300⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6908,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4719,(R Z7738 u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u15 Z1573 15),(R (R Z5495 u91 91) u114 114),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2472,Z6150,Z2472,Z2472⟩,⟨Z3593,Z7031,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,Z7218,(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z5202 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2003,(R (R Z5683 u38 38) u102 102),Z2003,Z2003⟩,⟨(R u53 Z2810 53),Z6498,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4345 u91 91) u114 114),Z7392,(R u78 Z262 78)⟩,⟨Z1180,(R Z5298 u114 114),Z1180,Z1180⟩,⟨Z2189,(R Z5772 u112 112),Z2189,Z2189⟩,⟨Z2999,Z6751,Z2999,Z2999⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4580 u124 124),Z7567,(R (R Z545 u79 79) u91 91)⟩,⟨Z1394,(R Z5407 u114 114),Z1394,Z1394⟩,⟨Z2346,(R Z5869 u124 124),Z2346,Z2346⟩,⟨Z3373,Z6927,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z721 15),(R Z5081 u112 112),Z7788,(R u15 Z721 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5529 u38 38) u102 102) u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2658,Z6214,Z2658,Z2658⟩,⟨Z3649,Z7076,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4175,Z7242,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5224 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2083,(R (R (R Z5699 u38 38) u102 102) u124 124),Z2083,Z2083⟩,⟨(R u128 Z2893 128),(R Z6560 u94 94),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4399 u114 114),Z7428,(R u4 Z346 4)⟩,⟨(R u96 Z1222 96),(R Z5317 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2226,Z5795,Z2226,Z2226⟩,⟨(R Z3075 u64 64),Z6800,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4634,Z7635,(R u68 Z583 68)⟩,⟨Z1469,(R (R (R Z5444 u38 38) u91 91) u102 102),Z1469,Z1469⟩,⟨(R u15 Z2405 15),Z6010,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3471,Z6967,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z840 65),Z5111,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1761 u102 102) u114 114),Z5555,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u52 Z2679 52),Z6282,(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3735,Z7114,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4242 u124 124),Z7275,(R u68 Z161 68)⟩,⟨Z1115,(R (R (R Z5255 u38 38) u102 102) u124 124),Z1115,Z1115⟩,⟨(R u121 Z2128 121),(R Z5721 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),Z6634,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4491 u38 38) u102 102) u114 114),Z7461,(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5352 u38 38) u102 102) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,(R Z5822 u112 112),Z2255,Z2255⟩,⟨(R Z3209 u94 94),Z6875,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4660 u112 112),(R Z7691 u94 94),(R Z651 u79 79)⟩,⟨Z1509,(R (R Z5463 u91 91) u103 103),Z1509,Z1509⟩,⟨(R u15 Z2421 15),Z6078,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3546,Z7002,Z3546,Z3546⟩⟩,⟨⟨(R Z913 u114 114),(R Z5144 u103 103),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1817 u103 103),(R Z5585 u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2732 53),Z6350,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3803,Z7158,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7193,(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R (R Z5180 u114 114) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),(R (R Z5671 u38 38) u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2755 53),Z6440,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4302 u124 124),Z7344,(R u65 Z207 65)⟩,⟨Z1160,(R Z5282 u124 124),Z1160,Z1160⟩,⟨Z2175,(R Z5754 u112 112),Z2175,Z2175⟩,⟨(R u57 Z2949 57),Z6716,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4532 u103 103) u114 114),Z7514,(R u78 Z473 78)⟩,⟨Z1338,(R Z5383 u112 112),Z1338,Z1338⟩,⟨Z2319,(R (R Z5854 u114 114) u124 124),Z2319,Z2319⟩,⟨Z3325,Z6912,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z709 15),(R Z4728 u124 124),(R Z7755 u94 94),(R u15 Z709 15)⟩,⟨Z1594,(R Z5502 u91 91),Z1594,Z1594⟩,⟨(R Z2479 u64 64),Z6170,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3599,Z7044,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4134,Z7222,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),Z5207,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2040,(R (R (R (R Z5687 u38 38) u102 102) u112 112) u114 114),Z2040,Z2040⟩,⟨(R u53 Z2821 53),Z6510,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4358 u91 91) u124 124),(R Z7401 u94 94),(R u15 Z301 15)⟩,⟨Z1189,(R Z5302 u114 114),Z1189,Z1189⟩,⟨Z2207,(R (R Z5776 u114 114) u124 124),Z2207,Z2207⟩,⟨(R u57 Z3003 57),Z6761,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4596 u112 112),(R Z7593 u94 94),(R u4 Z554 4)⟩,⟨Z1404,Z5411,Z1404,Z1404⟩,⟨Z2351,Z5962,Z2351,Z2351⟩,⟨Z3380,Z6934,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z725 15),(R Z5085 u124 124),Z7803,(R u15 Z725 15)⟩,⟨(R u65 Z1692 65),(R Z5533 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),Z6234,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3691,Z7086,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4188,(R Z7248 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,Z5231,Z1070,Z1070⟩,⟨(R u57 Z2093 57),(R (R Z5703 u38 38) u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 Z2905 128),Z6581,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4472 u38 38) u102 102) u103 103),Z7438,(R u4 Z353 4)⟩,⟨Z1231,(R (R Z5324 u91 91) u124 124),Z1231,Z1231⟩,⟨Z2236,(R Z5801 u112 112),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6815,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4639 u124 124),(R Z7643 u94 94),(R u68 Z590 68)⟩,⟨Z1473,(R (R (R (R Z5448 u38 38) u91 91) u102 102) u114 114),Z1473,Z1473⟩,⟨Z2409,Z6030,Z2409,Z2409⟩,⟨Z3491,Z6976,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5128 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5563 u124 124),Z1765,Z1765⟩,⟨(R u52 Z2684 52),Z6302,(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z3741,Z7122,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4253 u91 91),Z7284,(R u68 Z165 68)⟩,⟨(R Z1124 u94 94),(R Z5260 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2141,(R Z5728 u103 103),Z2141,Z2141⟩,⟨(R u121 Z2933 121),Z6654,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4498 u38 38) u102 102),Z7470,(R u65 Z415 65)⟩,⟨Z1291,(R (R (R Z5356 u38 38) u102 102) u112 112),Z1291,Z1291⟩,⟨Z2266,(R Z5829 u124 124),Z2266,Z2266⟩,⟨(R Z3234 u64 64),Z6889,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4674 u114 114),Z7701,(R u78 Z683 78)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5477 u91 91),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6102,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3566,Z7006,Z3566,Z3566⟩⟩,⟨⟨Z917,(R Z5150 u112 112),Z917,Z917⟩,⟨(R u4 Z1827 4),(R (R (R Z5655 u38 38) u102 102) u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z6370,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3827,Z7173,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,Z7198,(R u65 Z23 65)⟩,⟨(R u52 (R u4 Z986 4) 52),Z5186,(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u117 Z1917 117),(R (R Z5675 u38 38) u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),Z6462,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4312,(R Z7356 u94 94),(R u65 Z214 65)⟩,⟨Z1167,Z5287,Z1167,Z1167⟩,⟨Z2179,Z5759,Z2179,Z2179⟩,⟨(R u57 Z2953 57),Z6722,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4544 u103 103) u124 124),(R Z7522 u94 94),(R u78 Z485 78)⟩,⟨Z1344,(R (R Z5397 u112 112) u114 114),Z1344,Z1344⟩,⟨Z2323,(R Z5859 u114 114),Z2323,Z2323⟩,⟨Z3339,Z6919,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z713 15),Z5069,(R Z7763 u94 94),(R u15 Z713 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5521 u38 38) u102 102) u103 103),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6186,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3613,Z7062,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4150,(R Z7228 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1039 53),(R Z5214 u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2053 u38 38),(R (R (R Z5691 u38 38) u102 102) u112 112),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2836 117),Z6524,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4368 u91 91),Z7412,(R (R Z332 u79 79) u103 103)⟩,⟨Z1205,Z5308,Z1205,Z1205⟩,⟨Z2215,(R Z5783 u124 124),Z2215,Z2215⟩,⟨(R u57 Z3013 57),Z6781,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4610 u124 124),Z7606,(R u4 Z561 4)⟩,⟨(R Z1419 u32 32),Z5417,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u78 Z2381 78),Z5978,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3417,Z6938,Z3417,Z3417⟩⟩,⟨⟨Z758,(R (R Z5095 u91 91) u112 112),Z7818,Z758⟩,⟨Z1706,(R Z5538 u103 103),Z1706,Z1706⟩,⟨(R u52 Z2669 52),(R Z6254 u94 94),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3710,Z7095,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4206 u38 38) u102 102),Z7259,(R u4 Z152 4)⟩,⟨Z1090,(R (R (R Z5247 u38 38) u102 102) u103 103),Z1090,Z1090⟩,⟨(R u121 Z2112 121),(R (R Z5707 u38 38) u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2917 57),Z6592,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4476 u38 38) u102 102),(R Z7447 u94 94),(R u68 Z367 68)⟩,⟨(R u57 Z1244 57),(R Z5329 u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2240,(R Z5811 u124 124),Z2240,Z2240⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6826,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4650 u112 112) u114 114),Z7654,(R u15 Z615 15)⟩,⟨Z1490,(R (R (R Z5452 u38 38) u91 91) u102 102),Z1490,Z1490⟩,⟨Z2413,Z6046,Z2413,Z2413⟩,⟨Z3501,(R Z6982 u94 94),Z3501,Z3501⟩⟩,⟨⟨Z882,(R (R (R Z5132 u38 38) u102 102) u114 114),Z882,Z882⟩,⟨Z1789,(R Z5570 u112 112),Z1789,Z1789⟩,⟨(R u53 Z2722 53),Z6318,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3761,(R Z7131 u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4259,(R Z7297 u94 94),(R u68 Z169 68)⟩,⟨(R Z1128 u94 94),(R Z5264 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2154,(R (R Z5734 u103 103) u112 112),Z2154,Z2154⟩,⟨(R u121 Z2937 121),Z6662,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4502 u38 38) u102 102) u124 124),Z7476,(R u65 Z427 65)⟩,⟨Z1305,(R (R Z5361 u38 38) u102 102),Z1305,Z1305⟩,⟨(R (R Z2289 u112 112) u124 124),Z5837,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R u128 Z3243 128),Z6898,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4690 u114 114),Z7712,(R u78 Z691 78)⟩,⟨(R u15 Z1565 15),(R Z5484 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2456,Z6122,Z2456,Z2456⟩,⟨Z3577,Z7016,Z3577,Z3577⟩⟩,⟨⟨Z941,(R Z5158 u112 112),Z941,Z941⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R (R Z5659 u38 38) u102 102) u103 103),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u117 Z2742 117),Z6386,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3833,Z7179,Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33759 ok33759)
