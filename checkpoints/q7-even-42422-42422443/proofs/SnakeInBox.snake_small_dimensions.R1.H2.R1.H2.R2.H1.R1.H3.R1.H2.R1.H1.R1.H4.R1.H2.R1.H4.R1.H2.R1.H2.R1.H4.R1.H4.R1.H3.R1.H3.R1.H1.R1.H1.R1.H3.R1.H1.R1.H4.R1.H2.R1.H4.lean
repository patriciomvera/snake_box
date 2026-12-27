import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s39969 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 855785093800116238) (lf 90117)) (node (lf 18144022470673) (lf 810743599364210734) (lf 18144022470673) (lf 18144022470673)) (node (lf 140200551866543) (lf 9371909846634584522782) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248788689) (lf 1022425976460066828) (lf 17248788689) (lf 17248788689))) (node (node (lf 1138699) (lf 3522881) (lf 828747003898052630) (lf 1138699)) (node (lf 15637881001) (lf 963886877416013908) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 9371756733043346669614) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 101165807984672) (lf 909387) (lf 909387))) (node (node (lf 11879456909) (lf 3441003) (lf 990899680496353306) (lf 11879456909)) (node (lf 131404458762415) (lf 1135001672419213340) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893197967) (lf 1135006070466101300) (lf 13893197967) (lf 13893197967)) (node (lf 17248886961) (lf 1044959920871243838) (lf 17248886961) (lf 17248886961))) (node (node (lf 12416458905) (lf 117656804573212) (lf 855785096081817648) (lf 12416458905)) (node (lf 4228276247) (lf 1144040757645852700) (lf 4228276247) (lf 4228276247)) (node (lf 9003002017000365523092) (lf 9372081008709192351820) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056379) (lf 7010555458514021908492) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597575) (lf 3522847) (lf 7969669061156398088212) (lf 1597575)) (node (lf 1351717) (lf 954862085975212084) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 9371729710346070769708) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971941) (lf 124809334865934) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 42333143932939) (lf 3178833) (lf 7969714098252183502870) (lf 42333143932939)) (node (lf 11745452171) (lf 126452897726554) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 9298086850338686091310) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 1022431475628900388) (lf 1859755) (lf 1859755))) (node (node (lf 12013707411) (lf 3473785) (lf 120958628397088) (lf 12013707411)) (node (lf 3288702993) (lf 954862082686615580) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 8412643141396086767674) (lf 14027448465) (lf 14027448465)) (node (lf 2023669) (lf 140751984681048) (lf 2023669) (lf 2023669))) (node (node (lf 102815008776331) (lf 783713205641134110) (lf 14765490360) (lf 102815008776331)) (node (lf 11585104751532957909018) (lf 7527055295275178770462) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16577650839) (lf 9371972923417646891086) (lf 16577650839) (lf 16577650839)) (node (lf 9445872513899808129212) (lf 990899679556829196) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1613957) (lf 3457325) (lf 990879888884105236) (lf 1613957)) (node (lf 8412526040113556504708) (lf 963872583764852794) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 918828888023990316) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 140752723279892) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1171471) (lf 3473751) (lf 990900779739562006) (lf 1171471)) (node (lf 95119232770189) (lf 1135033558861054054) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 9298185929530488422446) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 1022435874480783408) (lf 15906676941) (lf 15906676941))) (node (node (lf 83418980840614172431630340) (lf 3473791) (lf 7969885240535582031904) (lf 83418980840614172431630340)) (node (lf 3959840787) (lf 927853678659469340) (lf 3959840787) (lf 3959840787)) (node (lf 6107586579) (lf 1035930175722438714) (lf 6107586579) (lf 6107586579)) (node (lf 1024117) (lf 846758103201513484) (lf 1024117) (lf 1024117))) (node (node (lf 18144022454295) (lf 963857190602063902) (lf 17181671608) (lf 18144022454295)) (node (lf 9224218816401005428890) (lf 9297969747952281223198) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1558312547386998810) (lf 9372081013107238862932) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 17249067261) (lf 5903633721598635327502) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1106053) (lf 3408183) (lf 140749837598740) (lf 1106053)) (node (lf 1384489) (lf 1026932871938015237) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 8412679162496524402732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274537) (lf 101165405331482) (lf 7047274537) (lf 7047274537))) (node (node (lf 1187857) (lf 3375461) (lf 990888685379911706) (lf 1187857)) (node (lf 26941189349391) (lf 963857187447488540) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 9371864822732938641460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 15235514552) (lf 17114718439) (lf 17114718439))) (node (node (lf 963853893275631750) (lf 98965106622492) (lf 140749837729828) (lf 963853893275631750)) (node (lf 103915996995733) (lf 1035944469373550620) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544308436063486623764) (lf 8412670172889455689804) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1135041811574325428) (lf 7010456379322219577356) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10805829787) (lf 837764097616855084) (lf 140752253911108) (lf 10805829787)) (node (lf 516143) (lf 7822347315643144585246) (lf 516143) (lf 516143)) (node (lf 17114521759) (lf 9371981942711529554020) (lf 17114521759) (lf 17114521759)) (node (lf 3293449) (lf 990876589946519566) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548871) (lf 3293463) (lf 855787292823371790) (lf 548871)) (node (lf 2214830097) (lf 954858787440328750) (lf 2214830097) (lf 2214830097)) (node (lf 139650796044462) (lf 1144001175227154462) (lf 139650796044462) (lf 139650796044462)) (node (lf 14564335777) (lf 1044959917515800588) (lf 14564335777) (lf 14564335777))) (node (node (lf 1812062219) (lf 3342661) (lf 7305604289999667413014) (lf 1812062219)) (node (lf 3959791659) (lf 1035944471454072916) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 7896044228741662457902) (lf 14564270279) (lf 14564270279)) (node (lf 1007659) (lf 1022421579755667488) (lf 1007659) (lf 1007659))) (node (node (lf 14027202705) (lf 3482023) (lf 990910675612794906) (lf 14027202705)) (node (lf 131404458745999) (lf 918829986595848220) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 9372080995515052818484) (lf 1712209) (lf 1712209)) (node (lf 1153052362330144944) (lf 1022431477910601798) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1269787) (lf 125353251864604) (lf 140750106263600) (lf 1269787)) (node (lf 170427658059798) (lf 6862963501421172195358) (lf 170427658059798) (lf 170427658059798)) (node (lf 48934106488855) (lf 8486457150283939741774) (lf 48934106488855) (lf 48934106488855)) (node (lf 208915598884980) (lf 855785093665898508) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 1335443) (lf 3277089) (lf 846761402273316884) (lf 1335443)) (node (lf 55528894341157) (lf 1026919680013271092) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 7896017206044386557996) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 1022401787740766228) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 80999653353768227677749252) (lf 3293521) (lf 990888685111476246) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 138547525812314) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 8412670156396781273134) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1022413883576811558) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3219847) (lf 936852087324147744) (lf 14161207443)) (node (lf 11879702673) (lf 1035926877187244060) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 7896161328929044070458) (lf 14027432081) (lf 14027432081)) (node (lf 2007219) (lf 17181728988) (lf 2007219) (lf 2007219))) (node (node (lf 102265185853578) (lf 837756396002066439) (lf 120959031246910) (lf 102265185853578)) (node (lf 105016045559987) (lf 783713202621235230) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973401673) (lf 963886874530332756) (lf 5973401673) (lf 5973401673)) (node (lf 1720444884832075838) (lf 990906276626694156) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 319495) (lf 3408175) (lf 1153011674492731412) (lf 319495)) (node (lf 56628003282983) (lf 1026922978548154426) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412634141899923931268) (lf 7896134299634698403884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777095) (lf 1022408384944848918) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 43433863667727) (lf 3227993) (lf 6051252716781923729434) (lf 43433863667727)) (node (lf 103915728511117) (lf 1144040758250029158) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849485) (lf 7527109350565335220276) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 1044959919931719728) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136316053) (lf 102263507337223) (lf 990906277968871456) (lf 117110136316053)) (node (lf 12550824099) (lf 1026932871938015260) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 9298185936127558189114) (lf 14295916691) (lf 14295916691)) (node (lf 8389566565) (lf 7969660049559096819724) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121431) (lf 1026907585385365534) (lf 120959433932868) (lf 34636831121431)) (node (lf 139100906021037) (lf 7896044219945569435678) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353237) (lf 8486529212276024311894) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 7231799294908138962958) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1646727) (lf 3359035) (lf 990896381558767636) (lf 1646727)) (node (lf 3288670245) (lf 1144026464464650316) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 1135001672419590188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257893) (lf 1130507970409906202) (lf 15638257893) (lf 15638257893))) (node (node (lf 5435957263) (lf 3506533) (lf 972878684917268506) (lf 5435957263)) (node (lf 34637770711055) (lf 1134993975837704220) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 8412643138097551884340) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 17181376611) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214797335) (lf 102263641554972) (lf 1153049058962374692) (lf 2214797335)) (node (lf 134702859493557) (lf 1026938369496236060) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510330785941) (lf 963882476483821644) (lf 121510330785941) (lf 121510330785941)) (node (lf 139654554501334) (lf 1153006176397639692) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 12819112095) (lf 954857687928700972) (lf 990910678565584966) (lf 12819112095)) (node (lf 8523341871) (lf 8486430102297896402974) (lf 8523341871) (lf 8523341871)) (node (lf 1810641) (lf 1022398488668962828) (lf 1810641) (lf 1810641)) (node (lf 3260685) (lf 846764700405596174) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 1153025967741452302) (lf 77978150488493595035746308)) (node (lf 88521290481808) (lf 1026916381478387758) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228259873) (lf 9298194927933650157598) (lf 4228259873) (lf 4228259873)) (node (lf 827491) (lf 1022401787338113038) (lf 827491) (lf 827491))) (node (node (lf 13624254603) (lf 3342663) (lf 1153006177068728342) (lf 13624254603)) (node (lf 3959775243) (lf 1144030862041055239) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 9371783754641110941742) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 1022435873407041568) (lf 1941731) (lf 1941731))) (node (node (lf 1812111379) (lf 3473779) (lf 1153012774809681952) (lf 1812111379)) (node (lf 8781505959783715651726) (lf 95663551791132) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396576851988690042896) (lf 918836584605384762) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153051262549885104) (lf 140752723689542) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 32437539397643) (lf 138547391594524) (lf 1153030368069730352) (lf 32437539397643)) (node (lf 12416614568) (lf 7895981169550786134046) (lf 12416614568) (lf 12416614568)) (node (lf 14564384979) (lf 8412679181188222074958) (lf 14564384979) (lf 14564384979)) (node (lf 141304224719037) (lf 140749837533196) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1089541) (lf 3227941) (lf 990876590349172756) (lf 1089541)) (node (lf 99517413499043) (lf 1144013269854748677) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530505150531) (lf 7822257251347178405932) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108474179749) (lf 1022425976996937748) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000834017453136398098436) (lf 3391829) (lf 120958628315158) (lf 81000834017453136398098436)) (node (lf 11068262641749675245580) (lf 139647037456474) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1679437) (lf 8412679163596036030510) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 1022425978204897318) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 3441021) (lf 7674701306558673305632) (lf 1220629)) (node (lf 1466419) (lf 927843783054671900) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 9298113878533520130106) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 5534662810227242549260) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236557) (lf 927828389891653637) (lf 140750643200068) (lf 18143888236557)) (node (lf 103916399648923) (lf 9371729702649489375262) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691760790363645214744) (lf 1026937269984641108) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249067255) (lf 140752253452300) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 1368199) (lf 3260721) (lf 990888684977258516) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 1144016568994218042) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 9371873825534146887724) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1022435872735952918) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723245044590043142) (lf 3359067) (lf 7010483408616565243930) (lf 81605370723245044590043142)) (node (lf 130304812884109) (lf 1144052852877934716) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301325) (lf 8412553066105004310580) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927727) (lf 12617973859) (lf 7449927727) (lf 7449927727))) (node (node (lf 954862087250813060) (lf 94566925828124) (lf 1044956070567280672) (lf 954862087250813060)) (node (lf 29140480991253) (lf 954876376337989660) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 9372080998813587701818) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 5682272791614206427148) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696870927) (lf 1134993975837704199) (lf 120960776110168) (lf 34636696870927)) (node (lf 138551150198964) (lf 9297996769550045495326) (lf 138551150198964) (lf 138551150198964)) (node (lf 1761487) (lf 9371981935014948159574) (lf 1761487) (lf 1761487)) (node (lf 3449251) (lf 1153003977508569102) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646725) (lf 3506491) (lf 990900779605344276) (lf 1646725)) (node (lf 11879653543) (lf 963883578881130574) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 9371972904725949218860) (lf 4899528773) (lf 4899528773)) (node (lf 15638241449) (lf 124809334964250) (lf 15638241449) (lf 15638241449))) (node (node (lf 3288604689) (lf 3424615) (lf 882808891392950298) (lf 3288604689)) (node (lf 91277957943850287122137102) (lf 837764092583575580) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920480632667160590) (lf 954862083089530932) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17248936113) (lf 124809066807384) (lf 17248936113) (lf 17248936113))) (node (node (lf 5972959257) (lf 112159246352412) (lf 882806693175001126) (lf 5972959257)) (node (lf 134702859460773) (lf 125351037190172) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206597) (lf 9371909871923351961676) (lf 134705007206597) (lf 134705007206597)) (node (lf 206715971502168) (lf 7010483400919983849484) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 12819095707) (lf 94567060422700) (lf 990910679236673616) (lf 12819095707)) (node (lf 8523341883) (lf 954849988461625374) (lf 8523341883) (lf 8523341883)) (node (lf 2105561) (lf 1022407284762116108) (lf 2105561) (lf 2105561)) (node (lf 3260687) (lf 7674566188674247294990) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 140752253468686) (lf 1597573)) (node (lf 12013838499) (lf 837768495663366196) (lf 12013838499) (lf 12013838499)) (node (lf 175926021586976) (lf 7895990184446622285868) (lf 175926021586976) (lf 175926021586976)) (node (lf 1892579) (lf 124806918946830) (lf 1892579) (lf 1892579))) (node (node (lf 11476885643) (lf 3490125) (lf 7010483406417541988374) (lf 11476885643)) (node (lf 12550774955) (lf 1035945571099918422) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 7822347324439237607470) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 140752723378208) (lf 1958115) (lf 1958115))) (node (node (lf 3422773267) (lf 3375481) (lf 103366442352672) (lf 3422773267)) (node (lf 3288719405) (lf 1144009971319816220) (lf 3288719405) (lf 3288719405)) (node (lf 1513254010118275088) (lf 9371864826031473524794) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 811091) (lf 140752723771472) (lf 811091) (lf 811091))) (node (node (lf 50031738707979) (lf 139646903238684) (lf 140752253747248) (lf 50031738707979)) (node (lf 101716906541208) (lf 9297933719155262193694) (lf 101716906541208) (lf 101716906541208)) (node (lf 14430134471) (lf 1035941170838716494) (lf 14430134471) (lf 14430134471)) (node (lf 139104127525053) (lf 120958896668684) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 565253) (lf 3309863) (lf 846764700808249364) (lf 565253)) (node (lf 125906229502117) (lf 927843786745823290) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 9297996777246626889772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8707908163813707907236) (lf 124809334915092) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 918813498284261508) (lf 3539285) (lf 140750106050582) (lf 918813498284261508)) (node (lf 11068532859376786243596) (lf 1144039658134208517) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124497688531386436) (lf 1035923578652672046) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2072813) (lf 1044959919260631078) (lf 2072813) (lf 2072813))) (node (node (lf 46732801155093) (lf 3359103) (lf 7969876233336327274528) (lf 46732801155093)) (node (lf 483379) (lf 1026922976333217820) (lf 483379) (lf 483379)) (node (lf 6107619411) (lf 8486466146488078221370) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 990869992742436876) (lf 1859763) (lf 1859763))) (node (node (lf 1279039888305635340) (lf 954849988058529797) (lf 140751448506448) (lf 1279039888305635340)) (node (lf 105015911211163) (lf 7822230222052832739358) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 9298185950421209350228) (lf 14564368537) (lf 14564368537)) (node (lf 17114783935) (lf 5903624714399380570126) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 335889) (lf 3424565) (lf 882806691967041556) (lf 335889)) (node (lf 8486285992611741450374) (lf 963882479503720524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 8486457131592242069548) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 140752723296278) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600770206283894702214) (lf 3490139) (lf 7969714100451206758426) (lf 7600770206283894702214)) (node (lf 8707709976289488486540) (lf 837756396002066460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 7822338320538517733428) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958119) (lf 124807321944126) (lf 1958119) (lf 1958119))) (node (node (lf 84023517438318590189256710) (lf 95666437472284) (lf 828759099465662500) (lf 84023517438318590189256710)) (node (lf 1387172460461588500) (lf 1144027563506122780) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 64327403610181) (lf 9298086866831360507980) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549813) (lf 990874390789013516) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551816850933027094542) (lf 1144001175226662919) (lf 990910678028714046) (lf 10551816850933027094542)) (node (lf 516155) (lf 7896125284738862252062) (lf 516155) (lf 516155)) (node (lf 1695903) (lf 1144039658134208602) (lf 1695903) (lf 1695903)) (node (lf 3178761) (lf 7010456380421731205134) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384601) (lf 3408193) (lf 990910675210141716) (lf 1384601)) (node (lf 12416524453) (lf 113258758094926) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 7527082325669036064814) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 1022407286104293408) (lf 893003) (lf 893003))) (node (node (lf 10805715087) (lf 3309929) (lf 140750106083354) (lf 10805715087)) (node (lf 97318524510351) (lf 963864884028997660) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448519) (lf 963869282344288308) (lf 14027448519) (lf 14027448519)) (node (lf 17248919761) (lf 17181728956) (lf 17248919761) (lf 17248919761))) (node (node (lf 14563877015) (lf 116553869918215) (lf 990896382766727206) (lf 14563877015)) (node (lf 9002857885867424759956) (lf 1035953265466703900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 1144026463994593356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007707) (lf 1153009474932572172) (lf 1007707) (lf 1007707))) (node (node (lf 12819095695) (lf 1035922481221517356) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 963857187716382750) (lf 8523341871) (lf 8523341871)) (node (lf 2105505) (lf 124806918930444) (lf 2105505) (lf 2105505)) (node (lf 3195157) (lf 1153012773601722382) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 936849887092932622) (lf 155653)) (node (lf 2214846493) (lf 837765197128482862) (lf 2214846493) (lf 2214846493)) (node (lf 140200551866527) (lf 1026907583170691102) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832771233) (lf 1022431474018287628) (lf 14832771233) (lf 14832771233))) (node (node (lf 1006739467) (lf 3547567) (lf 846761402407534614) (lf 1006739467)) (node (lf 1400875) (lf 116557158760532) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 7527109347266800336942) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 124806919094304) (lf 909355) (lf 909355))) (node (node (lf 14026940557) (lf 3457387) (lf 990900780007997466) (lf 14026940557)) (node (lf 131403519221903) (lf 1144008871808172060) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893165199) (lf 1144013269855060020) (lf 13893165199) (lf 13893165199)) (node (lf 15638077617) (lf 124809335308356) (lf 15638077617) (lf 15638077617))) (node (node (lf 14563942553) (lf 8926216220) (lf 120958628528176) (lf 14563942553)) (node (lf 4228177943) (lf 1144052852273938460) (lf 4228177943) (lf 4228177943)) (node (lf 9003002018649834291348) (lf 7896161339924160348238) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2072701) (lf 990888684440387596) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3178785) (lf 990874391325884436) (lf 1204363)) (node (lf 55528894275619) (lf 954862082686615559) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 7527082324569524437036) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 1044959917650018318) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42333143965709) (lf 3211601) (lf 990879889018322966) (lf 42333143965709)) (node (lf 12550758563) (lf 138546787336197) (lf 12550758563) (lf 12550758563)) (node (lf 6107521035) (lf 9371873826633658515502) (lf 6107521035) (lf 6107521035)) (node (lf 2056363) (lf 124809335046180) (lf 2056363) (lf 2056363))) (node (node (lf 14161191059) (lf 3506553) (lf 140749837697056) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 963869282075574300) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432137) (lf 8486430117691059191866) (lf 14027432137) (lf 14027432137)) (node (lf 2056437) (lf 140752723837016) (lf 2056437) (lf 2056437))) (node (node (lf 837756402512576650) (lf 810734803405406238) (lf 127555966795880) (lf 837756402512576650)) (node (lf 11585104751532957843482) (lf 7600842271570151194654) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076770979996205891734) (lf 9298194954321929224270) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9335178535360133824700) (lf 1153029266142167052) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1105927) (lf 3506477) (lf 1153009475469443092) (lf 1105927)) (node (lf 8412526040113757855876) (lf 963872583899070522) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840344261) (lf 8412634126500250615852) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208364209916567371846) (lf 1022401787874983958) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 43432789811215) (lf 3490135) (lf 990906277297782806) (lf 43432789811215)) (node (lf 103915460059277) (lf 1144040757645852677) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301387) (lf 9371972905825460846638) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676909) (lf 120958091026480) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980840616371656237060) (lf 3506559) (lf 990900780410650656) (lf 83418980840616371656237060)) (node (lf 12550840499) (lf 954875276826345500) (lf 12550840499) (lf 12550840499)) (node (lf 102157552558725185994768402) (lf 1135009369000984634) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 958565) (lf 7010429357724455305228) (lf 958565) (lf 958565))) (node (node (lf 18144022454287) (lf 963857190736281630) (lf 140753059119208) (lf 18144022454287)) (node (lf 9224227823600260169882) (lf 9371756724247253647390) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388194831515674) (lf 1026938369496268886) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2105599) (lf 828744804337893390) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1187975) (lf 3424567) (lf 855787293226024980) (lf 1187975)) (node (lf 2751782949) (lf 1026932874152804428) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 9298122878036193493036) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258185) (lf 124806919045146) (lf 7047258185) (lf 7047258185))) (node (node (lf 1140973581) (lf 3391845) (lf 1153018271965249562) (lf 1140973581)) (node (lf 34637904994343) (lf 86867458637852) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 7822347327737772490804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 14765457531) (lf 16040911055) (lf 16040911055))) (node (node (lf 963857191877664902) (lf 102258473926661) (lf 990896382632509476) (lf 963857191877664902)) (node (lf 99517816152213) (lf 1135023662652096540) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308434414017740820) (lf 8486457149184428113996) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783975) (lf 7674539165976971395084) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282391) (lf 918828890909671468) (lf 1153049061109858372) (lf 105014166282391)) (node (lf 516127) (lf 7896134291938117009438) (lf 516127) (lf 516127)) (node (lf 17114456223) (lf 9372081021903331885156) (lf 17114456223) (lf 17114456223)) (node (lf 3326217) (lf 1153006176531857422) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3326231) (lf 120958896685070) (lf 155659)) (node (lf 10625473221738958618640) (lf 963865986695086126) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139650796044446) (lf 8486529181489698734110) (lf 139650796044446) (lf 139650796044446)) (node (lf 17248755873) (lf 140752723214348) (lf 17248755873) (lf 17248755873))) (node (node (lf 9597722763) (lf 3162439) (lf 7674539171474529533974) (lf 9597722763)) (node (lf 3020251147) (lf 1135023663256404052) (lf 3020251147) (lf 3020251147)) (node (lf 15638012103) (lf 837765194242801710) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 1130507970812559392) (lf 614443) (lf 614443))) (node (node (lf 7674638256168252850316) (lf 3359091) (lf 1153040262198132762) (lf 7674638256168252850316)) (node (lf 7010555477762724118670) (lf 927837185984806940) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523156041) (lf 7600977394952135344186) (lf 44535523156041) (lf 44535523156041)) (node (lf 1071986469257216176) (lf 1022435875957178438) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 32437673631771) (lf 125353386082332) (lf 990896383437815856) (lf 32437673631771)) (node (lf 170428463366166) (lf 7527046288075924013086) (lf 170428463366166) (lf 170428463366166)) (node (lf 1540279456911474758) (lf 9298113889528636407886) (lf 1540279456911474758) (lf 1540279456911474758)) (node (lf 208915598884972) (lf 882806691430170636) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 1597587) (lf 3326241) (lf 7010456383720266088468) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 1035926879268028468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 810742496966901804) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 1022405086275698708) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81000833945388945089052676) (lf 3342673) (lf 1153018271696814102) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 139646433181701) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198019) (lf 9298113871936450363438) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 124806919143462) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013756563) (lf 3375485) (lf 972880884343177248) (lf 12013756563)) (node (lf 11879686313) (lf 1135006070465789980) (lf 11879686313) (lf 11879686313)) (node (lf 1712329) (lf 954865381624414266) (lf 1712329) (lf 1712329)) (node (lf 2023651) (lf 17181671547) (lf 2023651) (lf 2023651))) (node (node (lf 102264984453258) (lf 837756401169678366) (lf 140750240546878) (lf 102264984453258)) (node (lf 105016045559979) (lf 8412499010814847860766) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973401625) (lf 8412679184486756958292) (lf 5973401625) (lf 5973401625)) (node (lf 210015244730430) (lf 1153035863212032012) (lf 210015244730430) (lf 210015244730430)))) (node (node (node (lf 581639) (lf 3457327) (lf 1153012774004375572) (lf 581639)) (node (lf 6912548903) (lf 1135009369605242938) (lf 6912548903) (lf 6912548903)) (node (lf 8412670170696942895236) (lf 927836087278747692) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805324288199) (lf 124806919012374) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81604190059559036492267526) (lf 3277145) (lf 6125039693076896153626) (lf 81604190059559036492267526)) (node (lf 130304812916909) (lf 1144052852273938437) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301381) (lf 7600896326860307644468) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 140749300326448) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 138547391594503) (lf 1153035864554209312) (lf 810731505810817156)) (node (lf 12550824083) (lf 1035940071326973980) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 9371972912422530613306) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 990873291277369356) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636831121423) (lf 1035914784774340638) (lf 140750643232836) (lf 34636831121423)) (node (lf 139100905971885) (lf 837756398149779486) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353229) (lf 9298185951520720978006) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 7305586271203111387150) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1187973) (lf 3391803) (lf 1153025968144105492) (lf 1187973)) (node (lf 7046766629) (lf 1144026463994478599) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 1144008871808548908) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257865) (lf 1022425977399590938) (lf 15638257865) (lf 15638257865))) (node (node (lf 2214731789) (lf 3539301) (lf 120958628347930) (lf 2214731789)) (node (lf 91276186993368266130636814) (lf 1144001175226662940) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 43435743043599) (lf 9298086853637220974644) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248936169) (lf 17181728952) (lf 17248936169) (lf 17248936169))) (node (node (lf 5972893719) (lf 112155286536197) (lf 990888686185218086) (lf 5972893719)) (node (lf 101716973625493) (lf 1035945568885194780) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237829) (lf 8412679180088710447180) (lf 121510599237829) (lf 121510599237829)) (node (lf 206715971502168) (lf 6493974566855176880140) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10671579287) (lf 954857684640038919) (lf 1153040265150922822) (lf 10671579287)) (node (lf 8523341855) (lf 9298086841542593069086) (lf 8523341855) (lf 8523341855)) (node (lf 2105565) (lf 1022399588180606988) (lf 2105565) (lf 2105565)) (node (lf 3293453) (lf 7010483402019495477262) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 1153030365788028942) (lf 1138821)) (node (lf 2617548835) (lf 1135002772535476270) (lf 2617548835) (lf 2617548835)) (node (lf 175926021586976) (lf 9371981904228622581790) (lf 175926021586976) (lf 175926021586976)) (node (lf 843875) (lf 1022405085873045518) (lf 843875) (lf 843875))) (node (node (lf 10403045515) (lf 3375437) (lf 6125039690877872898070) (lf 10403045515)) (node (lf 90067113590792198824411146) (lf 117656670388310) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564335817) (lf 7822338317239982850094) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 124809335013408) (lf 2056429) (lf 2056429))) (node (node (lf 3422724115) (lf 3506547) (lf 7010555469509138186272) (lf 3422724115)) (node (lf 8781505959783715618958) (lf 1026916379263352860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396576851988690042896) (lf 8412634134196832010298) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958563) (lf 1022435876628267088) (lf 958563) (lf 958563))) (node (node (lf 50031738724379) (lf 138546786828295) (lf 1153035865627951152) (lf 50031738724379)) (node (lf 12416614552) (lf 774706003366477854) (lf 12416614552) (lf 12416614552)) (node (lf 14564384967) (lf 9298122896727891165262) (lf 14564384967) (lf 14564384967)) (node (lf 141304224522429) (lf 855787292689154060) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 106501) (lf 3309861) (lf 1153006176934510612) (lf 106501)) (node (lf 125905692565667) (lf 1144013270325116980) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412161093) (lf 7896044227642150830124) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497435301) (lf 1022431474555158548) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552835723) (lf 3424597) (lf 140749837615126) (lf 112711552835723)) (node (lf 11068532859376786292772) (lf 1035953267547095140) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921869) (lf 9298122879135705120814) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389500973) (lf 1022431475763118118) (lf 8389500973) (lf 8389500973))) (node (node (lf 29139004465171) (lf 3473789) (lf 990896382364074016) (lf 29139004465171)) (node (lf 434227) (lf 954865381221548060) (lf 434227) (lf 434227)) (node (lf 6107603027) (lf 9371900854828492554298) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 5682236762817187397644) (lf 2056403) (lf 2056403))) (node (node (lf 15944730714125) (lf 927828393583034398) (lf 120959568117830) (lf 15944730714125)) (node (lf 103916399583387) (lf 6862999530218191224862) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384981) (lf 1135023662652145748) (lf 14564384981) (lf 14564384981)) (node (lf 141304358953151) (lf 1153049057351761932) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1630343) (lf 3309873) (lf 1153018271562596372) (lf 1630343)) (node (lf 127005338443943) (lf 927853682350473292) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834058006599) (lf 7896161321232462676012) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394310) (lf 124809334931478) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 96217938911371) (lf 3391835) (lf 7231844337501482516506) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 774706000279355420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 8486340042399976734772) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 15235252408) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237015) (lf 94560953008135) (lf 140752253616160) (lf 1237015)) (node (lf 1387172460461703204) (lf 963883575726948380) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48933972369477) (lf 7822347340931912024140) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852433461) (lf 5903633720499123699724) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636696838159) (lf 1134993976576671774) (lf 17181671612) (lf 34636696838159)) (node (lf 138551150198956) (lf 9371783745845017919518) (lf 138551150198956) (lf 138551150198956)) (node (lf 2089175) (lf 9372081014206750490710) (lf 2089175) (lf 2089175)) (node (lf 3514795) (lf 5903651735997144842254) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253521) (lf 3522875) (lf 1153030366190682132) (lf 1253521)) (node (lf 12416524455) (lf 963883575726948359) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 9371981911925203976236) (lf 5436416071) (lf 5436416071)) (node (lf 1049465172316979368) (lf 138003474497562) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5436088337) (lf 3457383) (lf 936852086921494554) (lf 5436088337)) (node (lf 91277957943849737030778894) (lf 918828887084204060) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300615) (lf 8412670159695316156468) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040730801) (lf 15235514556) (lf 16040730801) (lf 16040730801))) (node (node (lf 10268893333) (lf 113258757996572) (lf 1044936279760633894) (lf 10268893333)) (node (lf 134702859460757) (lf 126450683035676) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 1026932871938129996) (lf 121510330671253) (lf 121510330671253)) (node (lf 25233784920) (lf 7674566187574735667212) (lf 25233784920) (lf 25233784920))) (node (node (lf 105014031999119) (lf 1026915279751708677) (lf 1044956073788506192) (lf 105014031999119)) (node (lf 69823216705583) (lf 8412670147600688250910) (lf 69823216705583) (lf 69823216705583)) (node (lf 1777825) (lf 1022408384273760268) (lf 1777825) (lf 1777825)) (node (lf 3293455) (lf 990879888481452046) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 1153049057485979662) (lf 1138823)) (node (lf 11476983971) (lf 918833288956182580) (lf 11476983971) (lf 11476983971)) (node (lf 175926021586976) (lf 783720899202629676) (lf 175926021586976) (lf 175926021586976)) (node (lf 1859779) (lf 1022425976594284558) (lf 1859779) (lf 1859779))) (node (node (lf 13624369291) (lf 3440975) (lf 7231844335302459260950) (lf 13624369291)) (node (lf 11611234443) (lf 1135024762768031830) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 7896134300734210031662) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 1022408385884373028) (lf 1958091) (lf 1958091))) (node (node (lf 5570256915) (lf 3408249) (lf 855785095008075808) (lf 5570256915)) (node (lf 3288719401) (lf 837768490630152220) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 7822347331036307374138) (lf 14027448525) (lf 14027448525)) (node (lf 811059) (lf 120960775381080) (lf 811059) (lf 811059))) (node (node (lf 85231410240267290920763402) (lf 139646432673799) (lf 104466222612542) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 9371720695450234617886) (lf 1531963) (lf 1531963)) (node (lf 14430134423) (lf 1135020364117262414) (lf 14430134423) (lf 14430134423)) (node (lf 9445872513900345131228) (lf 140750105968652) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1155205) (lf 3244331) (lf 7010483405318030360596) (lf 1155205)) (node (lf 6641602578041397330052) (lf 927843786880041018) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747289283) (lf 7600977387255553949740) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003056068993060733092) (lf 138003474448404) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7527046280383705464964) (lf 3359063) (lf 7674701301061115166742) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 1144039658604183652) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386380) (lf 1135002771931217966) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941709) (lf 140752723427366) (lf 1941709) (lf 1941709))) (node (node (lf 46732801187861) (lf 3383707) (lf 990899680899006496) (lf 46732801187861)) (node (lf 417827) (lf 1035930175722176540) (lf 417827) (lf 417827)) (node (lf 5839151171) (lf 9298122885732774887482) (lf 5839151171) (lf 5839151171)) (node (lf 1728691) (lf 1152999579327774732) (lf 1728691) (lf 1728691))) (node (node (lf 1279038238836817932) (lf 954849991347306526) (lf 120960776077400) (lf 1279038238836817932)) (node (lf 9224227824150620029098) (lf 7896017198347805163550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 977398781112287384) (lf 9371972926716181774420) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17114718399) (lf 990873291411587086) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 598033) (lf 3473717) (lf 936849887495585812) (lf 598033)) (node (lf 1035920284480454790) (lf 112156226453509) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 9298113870836938735660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1022405086678351898) (lf 1908841) (lf 1908841))) (node (node (lf 7600842263877932630150) (lf 3539291) (lf 990879889286758426) (lf 7600842263877932630150)) (node (lf 8707709974640019669132) (lf 918821190502694940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 7896125296833490157620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2089199) (lf 124808529903696) (lf 2089199) (lf 2089199))) (node (node (lf 118208171548823) (lf 95660598853639) (lf 1153018272636338212) (lf 118208171548823)) (node (lf 103916265447603) (lf 963886874261880860) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972254741) (lf 9371873843126332932172) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547861) (lf 5903651734897633214476) (lf 16443547861) (lf 16443547861))) (node (node (lf 10551816850382935736334) (lf 1144001175831429150) (lf 140752253861950) (lf 10551816850382935736334)) (node (lf 4228341807) (lf 918821191442595870) (lf 4228341807) (lf 4228341807)) (node (lf 2089119) (lf 1135033558256894042) (lf 2089119) (lf 2089119)) (node (lf 3211529) (lf 7231817309306648477710) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646745) (lf 3440961) (lf 140752253517844) (lf 1646745)) (node (lf 15637749925) (lf 1026933973664432206) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 7600869301964008489006) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 1022408385615937568) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 3342697) (lf 7674701303260138422298) (lf 11879456911)) (node (lf 105015240155303) (lf 94564040146972) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858267791) (lf 9298122882434240004148) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248919729) (lf 120959030550590) (lf 17248919729) (lf 17248919729))) (node (node (lf 10805780629) (lf 116557292929052) (lf 1153025969352065062) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 1135032458745249820) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 9371972922318135263308) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1007675) (lf 828752500785184780) (lf 1007675) (lf 1007675))) (node (node (lf 7010483411371519295630) (lf 1135001672419213317) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 8412679154799943008286) (lf 8523341855) (lf 8523341855)) (node (lf 14832836817) (lf 124807187365900) (lf 14832836817) (lf 14832836817)) (node (lf 3227925) (lf 990888684574605326) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 548869) (lf 3227927) (lf 120958628249614) (lf 548869)) (node (lf 2214846481) (lf 918829990421299246) (lf 2214846481) (lf 2214846481)) (node (lf 140200551768223) (lf 1035914782559649822) (lf 140200551768223) (lf 140200551768223)) (node (lf 17248788641) (lf 1022435872064864268) (lf 17248788641) (lf 17248788641))) (node (node (lf 1812045835) (lf 3227973) (lf 7010456384819777716246) (lf 1812045835)) (node (lf 3154485291) (lf 1026937269984591877) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 7600896323561772761134) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 124807187529760) (lf 811083) (lf 811083))) (node (node (lf 11879587985) (lf 3539307) (lf 1153030366593335322) (lf 11879587985)) (node (lf 105015105904783) (lf 810743593928343580) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040714383) (lf 9371972909123995729972) (lf 16040714383) (lf 16040714383)) (node (lf 17248690353) (lf 1044959921273897028) (lf 17248690353) (lf 17248690353))) (node (node (lf 14564139161) (lf 6040027143) (lf 140749837828144) (lf 14564139161)) (node (lf 170428463464486) (lf 6420241643651337650206) (lf 170428463464486) (lf 170428463464486)) (node (lf 1761367) (lf 954876376740692046) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756268) (lf 1153018271025725452) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1335435) (lf 3211553) (lf 5903651739295679725588) (lf 1335435)) (node (lf 55528357437477) (lf 963869285229969460) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161584323) (lf 7600869300864496861228) (lf 14161584323) (lf 14161584323)) (node (lf 59930162274341) (lf 140752723230734) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 42334217707533) (lf 3244369) (lf 1153009475603660822) (lf 42334217707533)) (node (lf 12550758539) (lf 138547391594586) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 7896161322331974303790) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 1044959919126413348) (lf 1663147) (lf 1663147))) (node (node (lf 10403111059) (lf 3539321) (lf 855787294031331360) (lf 10403111059)) (node (lf 11879702701) (lf 98962086723612) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 9298086856935755857978) (lf 14027432137) (lf 14027432137)) (node (lf 2007267) (lf 140754334449752) (lf 2007267) (lf 2007267))) (node (node (lf 86871821664394) (lf 837756396002066437) (lf 17181409464) (lf 86871821664394)) (node (lf 11585104749883086422042) (lf 7822203200455068467230) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777753) (lf 9371981930616901648462) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 990900779068473356) (lf 2089087) (lf 2089087)))) (node (node (node (lf 122887) (lf 3522861) (lf 828752501322055700) (lf 122887)) (node (lf 1368103) (lf 102263507599418) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 9371864818334892130348) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208364209916567371814) (lf 1022405086409916438) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 43433863553039) (lf 3539287) (lf 990910675344359446) (lf 43433863553039)) (node (lf 103915728511141) (lf 1144040758115811430) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 9371981913024715604014) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 124809335144496) (lf 16980484301) (lf 16980484301))) (node (node (lf 117108257235091) (lf 3539327) (lf 1153030366995988512) (lf 117108257235091)) (node (lf 12148170915) (lf 963882476215304220) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 1144016568389943354) (lf 14430150867) (lf 14430150867)) (node (lf 958549) (lf 7231790286609372577804) (lf 958549) (lf 958549))) (node (node (lf 34636831121435) (lf 86870344810526) (lf 120959031279678) (lf 34636831121435)) (node (lf 103916399665325) (lf 7527109338470707314718) (lf 103916399665325) (lf 103916399665325)) (node (lf 12765696388194831515674) (lf 1135024762163773526) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2105597) (lf 846759202847375374) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1253511) (lf 3473719) (lf 120958896734228) (lf 1253511)) (node (lf 3288670247) (lf 1135019265209892940) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 9371909854331165917228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047258153) (lf 124807187480602) (lf 7047258153) (lf 7047258153))) (node (node (lf 2214731791) (lf 3424613) (lf 103366442303514) (lf 2214731791)) (node (lf 26941189316623) (lf 1026907583170199580) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 7896134304032744914996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 16846127288) (lf 16040911023) (lf 16040911023))) (node (node (lf 963857191810515078) (lf 102263507337244) (lf 990899681167441956) (lf 963857191810515078)) (node (lf 103916265447589) (lf 1144030862041055260) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530437) (lf 9298113888429124780108) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783959) (lf 7969687071156861091852) (lf 17114783959) (lf 17114783959))) (node (node (lf 105014166282383) (lf 927836090164428844) (lf 990906280519008326) (lf 105014166282383)) (node (lf 1040447) (lf 927828390697353246) (lf 1040447) (lf 1040447)) (node (lf 139652339712158) (lf 9372081023002843512934) (lf 139652339712158) (lf 139652339712158)) (node (lf 3195149) (lf 6125039686479826386958) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548875) (lf 3162395) (lf 140750105985038) (lf 548875)) (node (lf 10805829785) (lf 963865986829303854) (lf 10805829785) (lf 10805829785)) (node (lf 1144019321196232862) (lf 9298185920734395400222) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 17248690337) (lf 1022398488803180558) (lf 17248690337) (lf 17248690337))) (node (node (lf 10403029131) (lf 3227975) (lf 7969687076654419230742) (lf 10403029131)) (node (lf 3959808043) (lf 1144030862041055237) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 8412553062806469427246) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 1022425977802244128) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1204243) (lf 3391859) (lf 140752253567002) (lf 1204243)) (node (lf 8781505959783715651750) (lf 954858784151683100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523155985) (lf 7822338323837052616762) (lf 44535523155985) (lf 44535523155985)) (node (lf 1153052362329948336) (lf 124809335324742) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 50029859676187) (lf 126452897726492) (lf 1153025970023153712) (lf 50029859676187)) (node (lf 1396149972701069334) (lf 7600833264370896437278) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1540279456911474710) (lf 9371900865823608832078) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 1711436586065756268) (lf 972878683977744396) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597603) (lf 3178789) (lf 7674539170375017906196) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1135006070465789957) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 8412526040109193527340) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132933) (lf 101165002678292) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81000834017446539126980612) (lf 3162451) (lf 103366442270742) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 139646903238746) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 9371900848231422787630) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 124807187578918) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161240211) (lf 3391869) (lf 120958896832544) (lf 14161240211)) (node (lf 11879686289) (lf 1144013269854748700) (lf 11879686289) (lf 11879686289)) (node (lf 1712273) (lf 8412670162993851039802) (lf 1712273) (lf 1712273)) (node (lf 2023635) (lf 17181925596) (lf 2023635) (lf 2023635))) (node (node (lf 837756402512576650) (lf 918821194328277022) (lf 972885284000301124) (lf 837756402512576650)) (node (lf 105016045559963) (lf 8486285987109820284958) (lf 105016045559963) (lf 105016045559963)) (node (lf 5973385289) (lf 9298122900026426048596) (lf 5973385289) (lf 5973385289)) (node (lf 1720444884832075838) (lf 990910674673270796) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1171591) (lf 3522863) (lf 828759098391920660) (lf 1171591)) (node (lf 3154436131) (lf 1135009369739460666) (lf 3154436131) (lf 3154436131)) (node (lf 8412670172895966150788) (lf 8412643133699505373228) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805324288167) (lf 1022425977131155478) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81605370651179753903570950) (lf 3293529) (lf 828750302701420570) (lf 81605370651179753903570950)) (node (lf 130304007577741) (lf 1144052852743716988) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 7896044232040197341236) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735143) (lf 140749300523056) (lf 8523735143) (lf 8523735143))) (node (node (lf 954846693886673028) (lf 86870344319004) (lf 990910676015448096) (lf 954846693886673028)) (node (lf 837768498751226002) (lf 1135019264605519900) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134419) (lf 9298194943326812946490) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 8559955859918876213260) (lf 8389566517) (lf 8389566517))) (node (node (lf 17044242358287) (lf 1134993975837704197) (lf 120960239239248) (lf 17044242358287)) (node (lf 103916332548268) (lf 8412553054010376405022) (lf 103916332548268) (lf 103916332548268)) (node (lf 139103053717709) (lf 9371972927815693402198) (lf 139103053717709) (lf 139103053717709)) (node (lf 3326211) (lf 7674521152677973508110) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1253509) (lf 3440955) (lf 7969876226739257507860) (lf 1253509)) (node (lf 7046832169) (lf 954876379626373198) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 8486529189186280128556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257833) (lf 1022431474957811738) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288473613) (lf 3359079) (lf 140749837647898) (lf 3288473613)) (node (lf 91277957943850287122169894) (lf 783720896249823260) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920481182758551622) (lf 9371873829932193398836) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040927409) (lf 17181376635) (lf 16040927409) (lf 16040927409))) (node (node (lf 2214797333) (lf 112159112134684) (lf 1153018272770555942) (lf 2214797333)) (node (lf 134702591025301) (lf 1135024762163740700) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 8486466156383682871372) (lf 134704738771141) (lf 134704738771141)) (node (lf 25233883240) (lf 828750301761896460) (lf 25233883240) (lf 25233883240))) (node (node (lf 105014032031887) (lf 963864887183458348) (lf 140752253927494) (lf 105014032031887)) (node (lf 4228341807) (lf 9371873817837565493278) (lf 4228341807) (lf 4228341807)) (node (lf 1810593) (lf 1022401787203895308) (lf 1810593) (lf 1810593)) (node (lf 3162383) (lf 7231844330904412749838) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 1153035863346249742) (lf 1204357)) (node (lf 2885984291) (lf 1144009971790233646) (lf 2885984291) (lf 2885984291)) (node (lf 21475344432) (lf 9372080983420424912926) (lf 21475344432) (lf 21475344432)) (node (lf 811075) (lf 1022407284896333838) (lf 811075) (lf 811075))) (node (node (lf 11476787339) (lf 3440973) (lf 828750302432985110) (lf 11476787339)) (node (lf 11745468587) (lf 1026938371710943318) (lf 11745468587) (lf 11745468587)) (node (lf 15638077641) (lf 7896125293534955274286) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 138003474546720) (lf 1941707) (lf 1941707))) (node (node (lf 1812127763) (lf 3539315) (lf 990888685782564896) (lf 1812127763)) (node (lf 8781505959233624260750) (lf 1035923578652311580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513254010252525584) (lf 8486421110491804434490) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 958547) (lf 124809335406672) (lf 958547) (lf 958547))) (node (node (lf 50029859659787) (lf 138547525812252) (lf 990910677089189936) (lf 50029859659787)) (node (lf 101716906541208) (lf 8412490003615593103390) (lf 101716906541208) (lf 101716906541208)) (node (lf 16577667287) (lf 9371909873022863589454) (lf 16577667287) (lf 16577667287)) (node (lf 139104664527069) (lf 936852085981970444) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 172037) (lf 3162407) (lf 6051252713483388846100) (lf 172037)) (node (lf 125906229436579) (lf 1144013269854748679) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 837764094731173932) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229124) (lf 1022435872601735188) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112711552868493) (lf 3473749) (lf 855787293360242710) (lf 112711552868493)) (node (lf 11068532859376786292748) (lf 1135032458745249797) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388872717) (lf 9371909855430677545006) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 1022435873809694758) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004497941) (lf 3506557) (lf 1153025968949411872) (lf 29139004497941)) (node (lf 3959857203) (lf 963872580610506780) (lf 3959857203) (lf 3959857203)) (node (lf 5704933443) (lf 963872580879171642) (lf 5704933443) (lf 5704933443)) (node (lf 2056371) (lf 5903597691702104670220) (lf 2056371) (lf 2056371))) (node (node (lf 18143888187405) (lf 927828389891653639) (lf 140750777417798) (lf 18143888187405)) (node (lf 105015911276715) (lf 7527082316872943042590) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384921) (lf 1144030862041104468) (lf 14564384921) (lf 14564384921)) (node (lf 141304358887615) (lf 5534689832924518449166) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 139271) (lf 3375413) (lf 103366442254356) (lf 139271)) (node (lf 127005338427555) (lf 954875280114745420) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630151028807) (lf 954857685043019820) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394278) (lf 1044959918186889238) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113811198828687) (lf 3440987) (lf 7305631313796454940698) (lf 113811198828687)) (node (lf 8707709976289488486564) (lf 783713199668314140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 9371783757939645825076) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 16845865144) (lf 8523735087) (lf 8523735087))) (node (node (lf 2080563219) (lf 94567060045852) (lf 1153049058693939232) (lf 2080563219)) (node (lf 1387172460461703188) (lf 113255738097692) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48933972369429) (lf 7896134317226884448332) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549861) (lf 7010438364923710062604) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551816850933027127318) (lf 1144001175226662917) (lf 1153030369009254462) (lf 10551816850933027127318)) (node (lf 138551150149804) (lf 7600977379558972555294) (lf 138551150149804) (lf 138551150149804)) (node (lf 1761439) (lf 1035953265466703962) (lf 1761439) (lf 1761439)) (node (lf 3547567) (lf 828747003361181710) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384593) (lf 3350935) (lf 990906277163565076) (lf 1384593)) (node (lf 15637749927) (lf 963883579015348302) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 9372080991117006307372) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 1044959918455324698) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 3506535) (lf 972880883940524058) (lf 5436219409)) (node (lf 97318524510375) (lf 927836086473162780) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448523) (lf 8486457135990288580660) (lf 14027448523) (lf 14027448523)) (node (lf 17248919785) (lf 16846127292) (lf 17248919785) (lf 17248919785))) (node (node (lf 10805780631) (lf 116553869918213) (lf 140749837746214) (lf 10805780631)) (node (lf 6936804533563976614036) (lf 138546787336220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206549) (lf 1035940071327088716) (lf 134705007206549) (lf 134705007206549)) (node (lf 1024123) (lf 7969714092754625363980) (lf 1024123) (lf 1024123))) (node (node (lf 10671546511) (lf 1026915281966759980) (lf 140752254009424) (lf 10671546511)) (node (lf 69823216705567) (lf 9298113863140357341214) (lf 69823216705567) (lf 69823216705567)) (node (lf 2105553) (lf 1022413881831981068) (lf 2105553) (lf 2105553)) (node (lf 3326223) (lf 1153009475066789902) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 5682272796012252938260) (lf 1204359)) (node (lf 12013854883) (lf 927840488210939956) (lf 12013854883) (lf 12013854883)) (node (lf 21475229728) (lf 8412499018511429255212) (lf 21475229728) (lf 21475229728)) (node (lf 1859747) (lf 1022431474152505358) (lf 1859747) (lf 1859747))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7305631311597431685142) (lf 7453250302387237781643)) (node (lf 11745452195) (lf 1135024762902249558) (lf 11745452195) (lf 11745452195)) (node (lf 5167996995) (lf 927837186790375470) (lf 5167996995) (lf 5167996995)) (node (lf 1958059) (lf 124806919127076) (lf 1958059) (lf 1958059))) (node (node (lf 10134659219) (lf 3424633) (lf 936849888300892192) (lf 10134659219)) (node (lf 3288719377) (lf 918833285130780700) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 7896134307331279798330) (lf 14027448525) (lf 14027448525)) (node (lf 679987) (lf 124809335472216) (lf 679987) (lf 679987))) (node (node (lf 85232590831888008332066826) (lf 139647037456412) (lf 107764757495876) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 6641611579735509680158) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577650887) (lf 1144027563506221134) (lf 16577650887) (lf 16577650887)) (node (lf 9445872513900345131196) (lf 990896381021896716) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1220741) (lf 3375405) (lf 7674566191972782178324) (lf 1220741)) (node (lf 8412490009117514285188) (lf 954865384510095418) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311491) (lf 7822338316140471222316) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 1044959918052671508) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891447050372) (lf 3408215) (lf 990896381692985366) (lf 918828891447050372)) (node (lf 103915728511147) (lf 1144039658134208519) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124496039062568972) (lf 1144009971320176686) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941677) (lf 124806919225392) (lf 1941677) (lf 1941677))) (node (node (lf 83417800140907063963435012) (lf 3408255) (lf 1153029267484344352) (lf 83417800140907063963435012)) (node (lf 417811) (lf 1135009369000722460) (lf 417811) (lf 417811)) (node (lf 5839151123) (lf 9371909862027747311674) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056518695862450) (lf 6051198665889813790732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1279039888305586188) (lf 954849988058529799) (lf 140751985377368) (lf 1279039888305586188)) (node (lf 9224227824150620029082) (lf 810734800385507358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558312547387064394) (lf 9298194957620464107604) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 9445881521099734106302) (lf 1153002877996924942) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 598041) (lf 3522869) (lf 972878684514615316) (lf 598041)) (node (lf 1035923583082487942) (lf 112159112249420) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217785703672605851654) (lf 9371900847131911159852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274597) (lf 1022407285701640218) (lf 7047274597) (lf 7047274597))) (node (node (lf 7600842271574581174406) (lf 3318163) (lf 1153009475872096282) (lf 7600842271574581174406)) (node (lf 8707709976289488437388) (lf 927828389891653660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 918833286070501428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958095) (lf 124809066774616) (lf 1958095) (lf 1958095))) (node (node (lf 711652314142883974) (lf 95666571690012) (lf 103366442385444) (lf 711652314142883974)) (node (lf 101716973740181) (lf 116554273030172) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610133) (lf 7896161338824648720460) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443547829) (lf 828747003226963980) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357615255) (lf 783720902088310828) (lf 990906280384790596) (lf 88521357615255)) (node (lf 4228341791) (lf 9298077834343338311710) (lf 4228341791) (lf 4228341791)) (node (lf 17114521807) (lf 1144040757645852762) (lf 17114521807) (lf 17114521807)) (node (lf 3227913) (lf 7305604285601620901902) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646761) (lf 3473729) (lf 1153049057888632852) (lf 1646761)) (node (lf 12416589993) (lf 1135020364721520718) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 7822230230848925761582) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 1022413883174158368) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 3359083) (lf 990896381961420826) (lf 14026940559)) (node (lf 97318524477583) (lf 1026915279751708700) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448463) (lf 9371909858729212428340) (lf 14027448463) (lf 14027448463)) (node (lf 15906513073) (lf 124809335259198) (lf 15906513073) (lf 15906513073))) (node (node (lf 12416393365) (lf 117653515763717) (lf 1153049059096592422) (lf 12416393365)) (node (lf 9002857884217955877012) (lf 1144039658134208540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 9298194953222417596492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2072827) (lf 846766899294666764) (lf 2072827) (lf 2072827))) (node (node (lf 1318945) (lf 1135001673023848492) (lf 1318945) (lf 1318945)) (node (lf 69823216607263) (lf 8486466131094915432478) (lf 69823216607263) (lf 69823216607263)) (node (lf 17248788697) (lf 138001326899212) (lf 17248788697) (lf 17248788697)) (node (lf 3277077) (lf 1153018271159943182) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3277079) (lf 140749837549582) (lf 90119)) (node (lf 2214830105) (lf 927837189676056622) (lf 2214830105) (lf 2214830105)) (node (lf 105015844126878) (lf 1134993975838195742) (lf 105015844126878) (lf 105015844126878)) (node (lf 17248755921) (lf 124809334849548) (lf 17248755921) (lf 17248755921))) (node (node (lf 2885787659) (lf 3260741) (lf 7231817313704694988822) (lf 2885787659)) (node (lf 3020251171) (lf 1026937272199315540) (lf 3020251171) (lf 3020251171)) (node (lf 14027399367) (lf 7822257252446690033710) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 138001327063072) (lf 811051) (lf 811051))) (node (node (lf 14027071633) (lf 3285391) (lf 990906277566218266) (lf 14027071633)) (node (lf 105015105872015) (lf 837765192095219740) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781587041621250719886) (lf 9371981916323250487348) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153052362330144976) (lf 140752723673156) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7969822190145161576596) (lf 9060433948) (lf 120958896963632) (lf 7969822190145161576596)) (node (lf 170428463464470) (lf 6641602572536254922782) (lf 170428463464470) (lf 170428463464470)) (node (lf 48934106587159) (lf 8412670173988967317582) (lf 48934106587159) (lf 48934106587159)) (node (lf 1711436586065756268) (lf 103366442188812) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597579) (lf 3244321) (lf 828747003763834900) (lf 1597579)) (node (lf 55528894308389) (lf 98964972716084) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 7822230229749414133804) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 1022399588717477908) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 42334217805837) (lf 3260753) (lf 990882088041611286) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 138546787336199) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980291) (lf 954858784554647598) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 140752723410980) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013723795) (lf 3187075) (lf 882808891795603488) (lf 12013723795)) (node (lf 11879702697) (lf 1026919677798285340) (lf 11879702697) (lf 11879702697)) (node (lf 1712333) (lf 9371873833230728282170) (lf 1712333) (lf 1712333)) (node (lf 2007251) (lf 127558584336488) (lf 2007251) (lf 2007251))) (node (node (lf 102265185853586) (lf 837756401035460638) (lf 891817192172601406) (lf 102265185853586)) (node (lf 94905178124557991190806554) (lf 7895990176750040891422) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 5973401685) (lf 9372081009808703979598) (lf 5973401685) (lf 5973401685)) (node (lf 210015244730478) (lf 1153030365653811212) (lf 210015244730478) (lf 210015244730478)))) (node (node (node (lf 188423) (lf 3359023) (lf 990882087907393556) (lf 188423)) (node (lf 3154452519) (lf 102263641817146) (lf 3154452519) (lf 3154452519)) (node (lf 7822338331541218279556) (lf 7822347323339725979692) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208364209366475784230) (lf 1022407285433204758) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 43433863536651) (lf 3178841) (lf 140752253534230) (lf 43433863536651)) (node (lf 97318390243469) (lf 1144040757645852679) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 9372080992216517935150) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484269) (lf 138003474677808) (lf 16980484269) (lf 16980484269))) (node (node (lf 117110136283283) (lf 95666437472263) (lf 7969930276531855818784) (lf 117110136283283)) (node (lf 12148170899) (lf 112156226453532) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 8486529196882861523002) (lf 14295916739) (lf 14295916739)) (node (lf 958517) (lf 7674512144379207122956) (lf 958517) (lf 958517))) (node (node (lf 18144022421519) (lf 86870479028254) (lf 140750240579646) (lf 18144022421519)) (node (lf 139100906021045) (lf 7822257243650597011486) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832804045) (lf 1144031961552732246) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 7010438366023221690382) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384583) (lf 3522871) (lf 140750106034196) (lf 1384583)) (node (lf 7046766631) (lf 1144026463994478597) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 1026915279752085548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 138001327013914) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3288473615) (lf 3457381) (lf 855785094605422618) (lf 3288473615)) (node (lf 34637904994319) (lf 1035914782559158300) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 927840485325258804) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 127558584041576) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677910037) (lf 102258473926663) (lf 140752253648932) (lf 1677910037)) (node (lf 103916265447573) (lf 117653784674332) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330785989) (lf 9371900864724097204300) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 990876589812301836) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805829775) (lf 954857684640038917) (lf 1153035867104346182) (lf 10805829775)) (node (lf 4228243487) (lf 8412643126002923978782) (lf 4228243487) (lf 4228243487)) (node (lf 1810649) (lf 1022395190134030348) (lf 1810649) (lf 1810649)) (node (lf 3244301) (lf 828750301896114190) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548883) (lf 3244315) (lf 990896381156114446) (lf 548883)) (node (lf 10805829777) (lf 95666437832750) (lf 10805829777) (lf 10805829777)) (node (lf 139650795946142) (lf 9371972897029367824414) (lf 139650795946142) (lf 139650795946142)) (node (lf 1153042465383121056) (lf 1022399588314824718) (lf 1153042465383121056) (lf 1153042465383121056))) (node (node (lf 11476770955) (lf 3260743) (lf 990876590483390486) (lf 11476770955)) (node (lf 3959775267) (lf 1144030862511161428) (lf 3959775267) (lf 3959775267)) (node (lf 14564270277) (lf 9297996778346138517550) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 1022431475360464928) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 3424627) (lf 990882088712699936) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 963865983540641820) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1513254010252525640) (lf 7896125300132025040954) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1153052362061512880) (lf 1044959921408114758) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 32437539397651) (lf 138546786828293) (lf 1153029268558086192) (lf 32437539397651)) (node (lf 101716906541208) (lf 7822194193255813709854) (lf 101716906541208) (lf 101716906541208)) (node (lf 1540278906820018198) (lf 963883575995449422) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 208915598835820) (lf 120958628233228) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7969687075554907602964) (lf 7158066364012550996100)) (node (lf 88255274414894044227608580) (lf 1135006071070359604) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 9371756731943835041836) (lf 1613893) (lf 1613893)) (node (lf 134705812644005) (lf 124806918995988) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81000834017453136196747268) (lf 3375445) (lf 855785094336987158) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 139646433181703) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 963865983809404974) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693613) (lf 1022421580158320678) (lf 7315693613) (lf 7315693613))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 140750106132512) (lf 7748434236364146507923)) (node (lf 797232803100295312) (lf 918836583665713180) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 8486457139288823463994) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 140753059471464) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236565) (lf 918821194462494750) (lf 120959433900100) (lf 18143888236565)) (node (lf 103916399648939) (lf 9297942726354516951070) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385241) (lf 9371909876321398472788) (lf 5973385241) (lf 5973385241)) (node (lf 1720444884832075838) (lf 1153040261258608652) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1237127) (lf 3244337) (lf 7010555462912068419604) (lf 1237127)) (node (lf 6912598055) (lf 1144016568860000314) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172896167501956) (lf 9298086849239174463532) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108608413863) (lf 1022431474689376278) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723237347941498886) (lf 3342681) (lf 846764701210902554) (lf 81605370723237347941498886)) (node (lf 103915460010125) (lf 1144052852273938439) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 837768492777685044) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 140754334122032) (lf 7449927759) (lf 7449927759))) (node (node (lf 954862087049461892) (lf 86870478536732) (lf 1153040262600785952) (lf 954862087049461892)) (node (lf 1482805) (lf 1144026463994478620) (lf 1482805) (lf 1482805)) (node (lf 963886882651390098) (lf 9371981919621785370682) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7852564565) (lf 1153002877862707212) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636696870935) (lf 1134993976442454046) (lf 140751448539216) (lf 34636696870935)) (node (lf 1135011022429913260) (lf 8486340030305348829214) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 138553297895628) (lf 9298194958719975735382) (lf 138553297895628) (lf 138553297895628)) (node (lf 3416479) (lf 990874390923231246) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384581) (lf 3473723) (lf 990899680093700116) (lf 1384581)) (node (lf 11342766245) (lf 963883575726948357) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 9298185928430976794668) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 1022435873004388378) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957261) (lf 3408231) (lf 855787293628678170) (lf 5435957261)) (node (lf 91277957943850287122169870) (lf 810742494416699420) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920481182758551566) (lf 7896161325630509187124) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17248936145) (lf 124808529936464) (lf 17248936145) (lf 17248936145))) (node (node (lf 5972893717) (lf 112155286536199) (lf 855785095410728998) (lf 5972893717)) (node (lf 103915996881045) (lf 1144031961552699420) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 9298122895628379537484) (lf 119311307415701) (lf 119311307415701)) (node (lf 25233883224) (lf 846764700271378444) (lf 25233883224) (lf 25233883224))) (node (node (lf 10671579279) (lf 94566926204972) (lf 1153049061244076102) (lf 10671579279)) (node (lf 4228341791) (lf 7896161313535881281566) (lf 4228341791) (lf 4228341791)) (node (lf 1777873) (lf 1022405085738827788) (lf 1777873) (lf 1777873)) (node (lf 3244303) (lf 7305631307199385174030) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 990910674807488526) (lf 1335429)) (node (lf 11208532131) (lf 1144009971924451374) (lf 11208532131) (lf 11208532131)) (node (lf 21475344416) (lf 6862972516317008347180) (lf 21475344416) (lf 21475344416)) (node (lf 1876195) (lf 1022413881966198798) (lf 1876195) (lf 1876195))) (node (node (lf 13624270987) (lf 3457357) (lf 846764700942467094) (lf 13624270987)) (node (lf 11611234467) (lf 1035945570965700694) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 9371864819434403758126) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 1044959918857977888) (lf 1941675) (lf 1941675))) (node (node (lf 5570224147) (lf 3252619) (lf 1153018272367902752) (lf 5570224147)) (node (lf 1450033) (lf 1135002771930857500) (lf 1450033) (lf 1450033)) (node (lf 1513254010252492816) (lf 9298077849736501100602) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 958515) (lf 1044959922079203408) (lf 958515) (lf 958515))) (node (node (lf 50031738740763) (lf 139646432673797) (lf 1153040263674527792) (lf 50031738740763)) (node (lf 12416516248) (lf 8486276979910565527582) (lf 12416516248) (lf 12416516248)) (node (lf 14564384919) (lf 1026933971449757774) (lf 14564384919) (lf 14564384919)) (node (lf 139104664395965) (lf 972880883000999948) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 303109) (lf 3211559) (lf 828750302298767380) (lf 303109)) (node (lf 99517413531813) (lf 918836587491065914) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042086981) (lf 8412553061706957799468) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 120956211978260) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 774698310208405636) (lf 3490133) (lf 120958896750614) (lf 774698310208405636)) (node (lf 11068532857727317475340) (lf 1135032459349426276) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162573) (lf 1026916379263713326) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941733) (lf 124809335062566) (lf 1941733) (lf 1941733))) (node (node (lf 46731190542357) (lf 3539325) (lf 7674728328156437577760) (lf 46731190542357)) (node (lf 3557187603) (lf 102260621656092) (lf 3557187603) (lf 3557187603)) (node (lf 5704933395) (lf 8412679170193105797178) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 7674485122781442850828) (lf 1859795) (lf 1859795))) (node (node (lf 1279039888305635348) (lf 927828393717252126) (lf 120960239206480) (lf 1279039888305635348)) (node (lf 105015911276699) (lf 7600869293167915466782) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 8486529211176512684116) (lf 14564368585) (lf 14564368585)) (node (lf 17249067199) (lf 5682263785514463297550) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 204817) (lf 3391797) (lf 855785094202769428) (lf 204817)) (node (lf 783718705347707014) (lf 963882479369502796) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 47834057990211) (lf 8412670155297269645356) (lf 47834057990211) (lf 47834057990211)) (node (lf 8781695141208057757862) (lf 140747555495958) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 6420178585566483398790) (lf 3473755) (lf 7674566195271317061658) (lf 6420178585566483398790)) (node (lf 8707655931444491223180) (lf 810734797835190300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 7600977391653600460852) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 104465953480766) (lf 7449731119) (lf 7449731119))) (node (node (lf 5838725143) (lf 95660598853637) (lf 828753601907441700) (lf 5838725143)) (node (lf 11363716796102272647188) (lf 1135020364117164060) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 46734814781461) (lf 927853679464792140) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549845) (lf 7969669056758351577100) (lf 16980549845) (lf 16980549845))) (node (node (lf 10551816850933027127310) (lf 1144001175697211422) (lf 1153035866567475262) (lf 10551816850933027127310)) (node (lf 1564735) (lf 7822338308443889827870) (lf 1564735) (lf 1564735)) (node (lf 2089167) (lf 1135032458745249882) (lf 2089167) (lf 2089167)) (node (lf 3383707) (lf 846761401870663694) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646737) (lf 3375425) (lf 1153035863748902932) (lf 1646737)) (node (lf 11879653541) (lf 113258623877198) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 6862999539014284247086) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 140752723329050) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 3539303) (lf 120958896783386) (lf 9731956877)) (node (lf 105015240155307) (lf 954857684640038940) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858300559) (lf 9371900851529957670964) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906709681) (lf 127558584074344) (lf 15906709681) (lf 15906709681))) (node (node (lf 12416393367) (lf 116557158711324) (lf 120958896881702) (lf 12416393367)) (node (lf 9002857885867424759972) (lf 139646433181724) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 1135019264605634636) (lf 134704470204565) (lf 134704470204565)) (node (lf 1040507) (lf 990879888347234316) (lf 1040507) (lf 1040507))) (node (node (lf 12819095703) (lf 1026915279751708679) (lf 140752254074968) (lf 12819095703)) (node (lf 4228243487) (lf 9371900839435329765406) (lf 4228243487) (lf 4228243487)) (node (lf 1712289) (lf 101164465807372) (lf 1712289) (lf 1712289)) (node (lf 3178773) (lf 990883187016384526) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 5903633724897170210836) (lf 1335431)) (node (lf 8338730055520019054755) (lf 954862082686615557) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 9297942734051098345516) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1022435872199081998) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3490127) (lf 7674566193072293806102) (lf 1155085)) (node (lf 12550791339) (lf 1144031962157006934) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 8412643134799017001006) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 1022425978070679588) (lf 1859787) (lf 1859787))) (node (node (lf 10403094675) (lf 3449251) (lf 972878685319921696) (lf 10403094675)) (node (lf 3288703017) (lf 927840484519739420) (lf 3288703017) (lf 3288703017)) (node (lf 1712335) (lf 927843783860142138) (lf 1712335) (lf 1712335)) (node (lf 13651140117477859147826) (lf 1044959922616074328) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 102815008776339) (lf 774706006386376734) (lf 114361827262544) (lf 102815008776339)) (node (lf 11585104751532957909034) (lf 6862972508620426952734) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14430036119) (lf 9298185947122674466894) (lf 14430036119) (lf 14430036119)) (node (lf 9445872513900345000124) (lf 1153025967607234572) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1351813) (lf 3440941) (lf 7969714097152671875092) (lf 1351813)) (node (lf 8412526037914533249156) (lf 954865384644313146) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377182403) (lf 7896125292435443646508) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 140747421278228) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401540) (lf 3424599) (lf 1153025968278323222) (lf 918828891648401540)) (node (lf 97318390292621) (lf 1144039658738401380) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531337228) (lf 8486529190285791756334) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980484325) (lf 1022431476434206768) (lf 16980484325) (lf 16980484325))) (node (node (lf 83418980732527781374738436) (lf 3441023) (lf 7674737335355692335136) (lf 83418980732527781374738436)) (node (lf 3959840803) (lf 1144016568389681180) (lf 3959840803) (lf 3959840803)) (node (lf 6107586627) (lf 1026922976333479994) (lf 6107586627) (lf 6107586627)) (node (lf 2007157) (lf 828743704692031500) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 954849991481524254) (lf 127558114279528) (lf 1302559)) (node (lf 9224227824150619963546) (lf 8412526032412612132894) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558312547387064346) (lf 9371981933915436531796) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 17249067261) (lf 5682272792713718054926) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 79791760605869320014184452) (lf 3359031) (lf 120958628298772) (lf 79791760605869320014184452)) (node (lf 1035923583015338118) (lf 112156226453511) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 963864884297777196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 1022413882771505178) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7600842271574514024582) (lf 3514795) (lf 7010555466210603302938) (lf 7600842271574514024582)) (node (lf 1433647) (lf 954849988058529820) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 8412634130898297126964) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958063) (lf 14765457507) (lf 1958063) (lf 1958063))) (node (node (lf 7895918115861830975622) (lf 98964972404764) (lf 120958628429860) (lf 7895918115861830975622)) (node (lf 103915996995749) (lf 1026937269984591900) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308436063486623812) (lf 954875277229064268) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443416757) (lf 846761401736445964) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357615247) (lf 810742499852582956) (lf 990910678431367236) (lf 88521357615247)) (node (lf 8523341883) (lf 9371864810638310735902) (lf 8523341883) (lf 8523341883)) (node (lf 14430101663) (lf 1144052852273938522) (lf 14430101663) (lf 14430101663)) (node (lf 3260681) (lf 7674539167076483022862) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7379454317793767374980) (lf 3506497) (lf 5903651740395191353366) (lf 7379454317793767374980)) (node (lf 15637815465) (lf 1144027563976278094) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 810743596478529582) (lf 5973352521) (lf 5973352521)) (node (lf 1007727) (lf 792721503602212896) (lf 1007727) (lf 1007727))) (node (node (lf 10805715085) (lf 3391851) (lf 1153025968546758682) (lf 10805715085)) (node (lf 105015240155279) (lf 1035922479140667420) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893198023) (lf 1026919677798596660) (lf 13893198023) (lf 13893198023)) (node (lf 17248886993) (lf 138003474792510) (lf 17248886993) (lf 17248886993))) (node (node (lf 14563877013) (lf 117656670355484) (lf 103366442483760) (lf 14563877013)) (node (lf 9002857885867424645268) (lf 1135033558256893980) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 9371981929517390020684) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089211) (lf 1153012773467504652) (lf 2089211) (lf 2089211))) (node (node (lf 18144022470681) (lf 1144008872278605868) (lf 18144022470681) (lf 18144022470681)) (node (lf 105015911243935) (lf 9298122870339612098590) (lf 105015911243935) (lf 105015911243935)) (node (lf 14832836769) (lf 1022421578413490188) (lf 14832836769) (lf 14832836769)) (node (lf 3326229) (lf 103366442205198) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p39969 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x162c9528642a697228c9a4c9290fc94d1e0c1810500fd4d1645785608fbf017c3ef88caa6834d043ee534391924d0648b88a4a67f013418a4831922e20c255fcabb157e01fa99ed201082923660c2807e835314e42df88d911be21c44a183a30d061eba0d3c1a90046069a99dc2c907a54ce619292598dbe0c422e2d2070e9649622c1c3a3266617122bdc57b0e4e160a99bc6b30f154cd61a5834925914b763bf86e725b94cce439888311b54cc63bf87630dc21ef23d5c77b07e21eaa94ec77d25394bf697e87bc917f247c45f532f91be227a92bc77b0326495a996c88310e54cae43288f3921223ca94fc77b07e24a7a994c31905dd4c9e3bd833907de0e7a49cc93925614c96922892aa6470c5c18653218ef60f6494f52558ef60f740cb932107421a2c92a532187ba481298fc7810f3a1ca41dd52a78c264a9a98ec6cd0f4d4c6e07d80d8a633055c1c6531788b2190a978d25b25e14c5613e8398a627029c988c43709794c3e28e8506a61b0c6420c530b894a136a984c49100fd2036493880ca60f20a4982c7df00bd4c0e29c858c8faf1f5c41e53018d761c1a97fc1b105694bf639783baa5f71b7c386490392061a3297cc6df06190766101815701920762496c7750f551f3e3e7892ca5431de449c893d0fae1f3c49588d3254219e43c552b38ef2127c35892b2a5ef0a7c35352f5888a136a979c7290e7615f2468c93b11a14bc63bc85c125df1a043d347ad8da61eb2976c92d125e21e292dc775127224f43eb87cf1256234c92d52eb824a0592907c3e9241d151e2a38549005d4ba613f832ea5cf1af41ea47a98daa1ddc1fc87a8895b1b7435344ab895a12ac01747858eee1e1442692e58eee1b343d446478c26191a971c6190dc6118c3b38658a5c3129495a478f8d621d2c3c752df8f7e1ef296ec4010f794b6e13a826f0c6d4b6630c861d04b123f63eb88fd0d194b5e346892b127623f296ac527095d1f4e3e988d8a5a71ac4968c777259a1e14967c92b0fae24e491d52cd89421b4c3bb87150f4e490c2de52cb925e234a964c4a9094e00ba963c7a72487490c46952c580560692961c73d2583026c215812d005d4afe1e486c705a94af6478893ea577186c30e802e912f242444b52b98b961b143d05299a53212f295bc19f034200ba95ac6c924fd4ace49e87cf11a624e43eb892b0f0a1c542de52b18eee1ea2957c6170eaa1afc31b52ada26a41ac0da8f9ea557035414f83ff06214aa614f8310909b4a5449c47d58faa2132949c777050a4a4a478c91f11e14a9e22c8646a54b23cc48488c0a5270fa418c87af25260bb2951c68d11ae242448152a18ef216f438a8788a53f0ce41cf42e185c213ba3d3c7770f4d4a762e487570f354a6e2de84bb2533234449d8892a52f234494ac93b1255212e484884aa527212c4848940a523037c06e802300e6057a3efc9070fbd4a3e210846686ff00fc1378217047d0dd61ba872906fd4a36028827105f6095a05bc03b059202da945c7f9251324a441241238246048439e528786860eea8a0c6df017e02dc35d809105421a9a2cac5f90bee1c322c8c5910b2a1cf289fd13f228211cc8a3513f88ea11fc89f5275807a05f403f464f8c9e122c93a46518c3219443535285842e08f411d875d06f14a0e10b823ca503014c21384a508c913fe27f842708c911b6236928108d611a427c842109b54a06242848709b511b627f846ca4ff1e0414c86a6a4fb1b8c93dc4a50d4d000600680010ab610e293ac05124e949e608f814aa4ef047c0be814aa4eb096c01684688b3316742cc873ca4e70604108527180a6122c03f526f8f02102a936c6190efe1d8c39e526b859e4992934c6c905a9499e1d681a2a4cb00ec05b482f925220ba930c05124c1498e1378051042e096a930c25b002e01fa445c00d000e000402f845b0fb221ae493888a903b21ac497881ca4bf1dd492e85c10742234438b878d8fae24ac3c6525d8eea21a443887d70fa624ac46c925b8b7e170438a92598cf21e3292bc3a524ab1c742e1525385320b6c16a83c1011a040405c525184521f42927c77d0d7e1d543ce524d8eee0fec3d7524b892a01fa924d2490f1a24ac3eb886912160e7c343871ea49319dc33d871f073e2256487891f10d91f4621b874f014e184431588e50fa220fc44a9247a43a1a2c25e5245927621a2921c7cf1279487635a921ca43318443a886af243149061a1837c8c6b185c31a523f84420c5c159523d862e0ad291dc7770da61e9a91cc77707ea062c91bc289074548d64a29233883222063ea8880a463065c1d3522f82ae0752916c78b0cf60e7a915c2392453185c222863ca44f1d343598786a44b1ddc3d5521f8eee487a90bc3a10e2e485a90fd21f0fae24ac3c487170f560e84911c93d244324bc435521f8eee24e43d5521d814e0ada90dc335073d4866114862aa42f0e8c33d8786a42b1ddc46888d30fae1f3c495893d0f0a19d43d352138cb61db2908c7ed124e2282907c7770f5624f43e788d3093e1ad490787190b79483e3bb86d5050a23fe3d483938d1a24f449788fe87230e4c03c8390a41b1d043588786a4170d2412d52098e8e1dba903c7790a6616f2902c779032e0e8a901c3190daa0fa420a87a9240321dc8ffc93b127147f63ab87a2a3f71f4c4a151f9814e06e2236c42708d9) (ReplayFast.packedGroup 6 0x116a230c04b08c119163098644902724bc40948b1925e22c246fc92f11c51f8e49d87e2917724ec47648a7927622ea42fc93b10bd1f2e48387ca910f241c44347e9920e1fa2428c90710a11fc648387f0911f241c453488d920e223a442c9171109201648b88048ff7245c3fd4883922e2232433c88310cd2176441885c908b220c42248219106208240dc8831035230e46f88c2916f237c45b489991be226240fc8df103d206646f881891f7242448148e5923e247242cc91f10b122ce48f88b29113247c472487590ea222247cc87511f5233e43a88ce915721d4455489190ea224246ec8dd11f1214e46e88529073237441c483391ba20ca3e4c9290f91150e49385428f8f249c3e34835924e20d238fc9150e3d22b6489871e9077244438f47e392161c7a346c9050d191f86480868c8a8722b42a1429390760a4a02fc7e300bd1f6e3f0805e8fb31f6c02f47cd8fb2017a008c7cd00211f2e3e580108f931f2400853dd886e1ab43a784bd013e0b6c110862a90e721cc441894525614f6e1fa819707421c743bb83a30d161a0c95888d3927a24bc46985c28f5b1ddc3d6439f8ef60e7a1d3c77b074d0e863bd83a0874b1dec1d2478b8eea1e2a906c775241917063bc85c08b7b1de42de45bf8ef216fa2e1c7790b8518a630886288c57184431552518d6a4942279c05309e54f2e02693ca8a431af429053bb8c364eea944c04f251145c63bf9170a637013498d53718c324dc29dac6bb27694e9e35d93a6a6730a5499c40b7820202da8fec77d23f94b6e30b92daa51f014c94752bf85324afa955c6e925554bae02792eaa5731df495c52878f024a1a27fc05309fd4a0e1379282a4ef00f493b464f84ea193a93cc03d24f1095e028825684b3014412c425b80a2096a12fc05104bd11a6029846888cf014c233446580a61192235c05308d51ef63bf87bc84bb014412e423d807e08f2905c05124150f0e3c083c28f3f1df43cf40bd807602f205cc03b0171087e30e821e885b186c216414f807a053a0a6c03d0299052e01e814a81b7013406d40df809a037a32cc6190cb1057e027815e82c3013c0b04165809e05920b1c04f02c5037602680dc81af013406b40d9809a036205dc03b017502fe01d80be82bb013c0ae4151807a054231bc6170c6d18ee30b863a8caf186432b46558c321952329c6190ca508ee01f823a848700fc121423f807e08fa120c03f048111260208448888f0104223444d80821132225c0410895113e020844e87771e041dd43bd8f020ef21dfc781077d0f063c083c0a44f1dd491346398c2e18e231ec6170c791e8e3be87a28f431df43d0479d8efa1e723cdc77d0f3513de02684f6a78b1dd49e253818d7a4e0296cc05125b11f1e3e38010a23b03c407a911ca7b311cc9b153d781ae02549eac0970d4d4f4e02f813d0ff21f6a214c4690c3610a439e53cf8e7a04bc9e753d18d420a94151873d0a97152c2a6802ea79f1a8434f809d25754f360158023095d47ee21584af0046153a44fc6cd0c891ebe3bb86d309de1ebc8fd889e89ef03f427b93ca89e713cc2138466a797025c06c53c9809a014418753c78d5e08a415953c58ef21ddc6ef4521865a14828bdd01105ca45ea9e1d061035e43b29e0d13b0c46443a9dfc5450afd4ef67ce9069036a44ca9ddc489091e10b27b3c1af036a3d9a84dc1e10c1d3fb67f6909b039a434a880c43722014ee686d90a3039a3fca9dbc01b003a0692880d06f220206cc7d053b58dba147438645218dba1484386478d8eea1e329d8c6130da24ec29d9c65b0e114ec6127864492731b54434c77512711f5e3eb8868a75f1d249d6c6ab0f0f1dd43c353ab85320b5a9d4c85b1083242442053a78076010429384e4a74b218c49853a38942481a9d0ce2b1bde4e7e0d98e5aa73b480420b515787c20ccc30886d1049e455c1c2865b10ce191444188f6a7370a3499047898eea1e2290dc28d24354e6615e86a6a72f410c7bc81b321b94e5636e851f0e194e4e36c8708a52b14e42df49398f0e4a5449c489d921222729c8c3e907be280a9c7d38f1ede06cc867538f835e06d47af478d8f1a21a29c6c937110210529c3c229270d4dfe114937ea7170cd41a95389a6564dea9c3c6af0c221d441998629270b0d4c473c8e71212216a9c1c28926414e0601d803f064a0a5416b537f8ea218443578319050a18a4159937d91ca247c41f536b86324daa9bdc33307094de634e870c912b225438f48479276211a9bbc2631d714d6e9ad805ea6eb0be417f83c28163017c9ad80b0a6e71b7428f8706a2e704ec4c851718db61ef27a6c03b007e1c2434e82d69e8b00f401d80411e9a188c7a25157807e01048ab91730c4645c29b8c6d90ca94dbe8e191610c4646c29b6d24510ed4dae14282eca6d3242447347ed808a249c3f680cca6cf1dfc3c082ff08194d9636686428fbb245c3ee805e905722ac105887510554d8e28b9341a682017a9b0c8e5123e24c29afc8c71003249c400535d91e6235a486c92f121a1c7a9a7c20b269e20123fcc9290ff14d6e9a487da8fe7214c46e87f2a6b3043c0ac526f8efe49ba944c17902b91f9694487e4a6af14b403f4863923e218a9aac751121f247c487871e90af24bc42b535390464d4649387ec919323249a7c917104d4d36366850708a21ebc95e8642a54b)) (q (ReplayFast.packedGroup 6 0x1fa43fe556b866a0e82ab4c29f0785559e24f84bcaacb04ec2b1556391a22042ab0c12d0a9e009c0d2555f82ae556aa6ac40129a9527e1c88ed6a6971b1c1e4879c815b03bc28c934b0159481e2e2949f127a1f4c9588681240d5576092815e88c71ba4231555b86660e1aaacc3e7050a0bbaaabc19707ba247aaaac1a721b9554e1108358aaa31b1c3ce554f8ebe1cf2aa1c7d31286550aaa6c0a70979552e37184638ece118c329554984521d4431455478666243aaa2c68b074d550e1fa9224aa830ff4a9fc6d5256154f63a58788aa771d643ce55398cf61e1aa9bc29505b154d614a86a6aa6708a41a955318a6616faa97c4370c5554b611c837caa57128436b84f0aa530ec439e5527a26a0eb486e552589561a9aa91c8670e3d1f563ea868ca8171d74a0555218f0e547e4269224aa3b22c449e525d83264972454c8531151546e9e883c0aa331d7431a55178d0a16f2a8ac08b005d544e3a68786aa23055ca87c5a70b1954362d3855eaa171acc159550982ae11642c755078e9a4854978550582e60572a81c3430781540611c8636a9ff093c17654fd8ece1952a7dc24f27624cae9958384a9f3184c48754f786860ef2a7ac34904ad53ce92d9224a52b1b5c94a54f1854a0efaa77c65b0ca948ae3ad922aa9db1d343c4532785124c9a177c0c90dae0bbaa75c7e312555166a2c858ca9d3091432c54e7a6661702a72c6a505b1538e0ab9302a9c3128406486d709dd537e19c83a0a4bb49741d054dd82f2058aa6dc82111b5536642e871e84bb09cc12e54d78e421ca43de869d07755356373829f122d4b0e03b84488f6b1ed43d992c324fd534e33e87a6a9a31d6c2428448a99f1d6c22454cd8d16170aa65c319082953262a2857ca98f4a5c2e054c583020e5aa61c18b074153061a18378a97f0eb40d354bd82ea0572a1fc531287d52ee3fc87d8a97308e4a5bc6c30c7952d63a593f529674a5c92b54b18cf21e1aa57c6e90d4d52b6472886ca95714c42af54a9875a102aa53c299077552961a1873ca9470a7c207534191ca1dba289d3410a2552863e9949f92864892a4ec7cf0f0d526e3a48786a933025406f549785324a1aa4ac2a329270a942a35491811e4992a47c23105a94bbe29992eea91b24d4a45c819037152261f587ac884b109422354878e82521690a85bd0cf21a04a41c787290321343d352ef8e96171490a85bd127a4bbaa3fd223244951f61f59224a8f719d43d35479a3fe4bbc2de5477a6d2189aa3ac4370d5a1d3c298855f116a22bc9b488a70c4e162ca39c65b08a2194aa38c5a70edd51be8da8589216551b62d2876aa8d71f6c46e8666a8d321343c35467916e24d2a32c24508a21962a31c42108c951860e0858ca8bf1e1ca2ed3250741516e0649006a8b3230c45654578e82506c2d3920708a22354a1b8652a8ab1d0c29c85a726994fee2e593faa8a7243c46a85bca8a3070485f544fa6664f6aa26c4490af1512e8a5914509d23fd2a24c27504ad511e96585bca88b10e443a805ea88724f4a20d2cb274550fe2d3858aa87b1afc3aa879aa8771d0c3135439a65e4c5a45dc8bb123150de47294358cb61daaa19d14f228a162485244438d82110c31a5431853e0c52a17c7d311594ffe35f93fea69b10dc9a6542d8126035aa15c7cf123550a613c8396a84f0494a12c17702b9508e28484eca8431d0ca0fc65d0ed9507647288d4a65f128429c88ef11ea4b2c99788c30b8613c40e6858ea83714e42d392072833162ca0bc8bf11a950560be814aa8270a7c1dd5411a7ce1702a07c09301bd5036091814aa5bf1ab496f534da69a495aa05c23906ed502649e92cb24ad501e2e3860ea80b1acc3c35403886e47822e2d2cb0f9e1712a00c75b0c694ffe3aa8634a7fb171c22285450b661d6c2bc52f58a36129436085c725e94fee362879aa7f3024c98d53f7812603629fac6b10f0d4fce360875b088a18d29f8d2970f114fbe101914ea7db1afc94e53eb8e824fa635893df27cf4a5c3c353e581fa03729ebc4a127ae481a9f1c89d11ad4f8636285cd0f354f7e29c93d9893e16f29ebc8d7113a13ba9bacff503923f429b2c27704854d6625085bca69b157c99bc8b311a94bf6092815ca5bf10dc31352d58c2e18d431c87230eba09dc35382bb04754a9645f858aa53703ec06e5295850a23ea949c42108d14a463e387cca50b169c3b55257893e481a929c777269948de0f881a4a463012c9ec40b1806602c20ecc3e303b1160e3bd8582a45b1de494d521b8f02494a90bc7752459480e02693d6a28313d496a493b8c264a92497c49f24ad06a63bd81a88b8b1dd42e2492980764502493c03f2509247e3ba9216923b1ddc90149178efe4bf248ac6d5252511b6029846c8fa31ad43e849138ef648c244fc613113d24463c0937492171dec90d4909808e4d62483c61326c924163bb929492071dec91b49018eea4cda1c7c177071d23b6027929091c71dfc96f400188f600021d1c77b0745189e3088626827b00d409e46438c26190a116c037045908ae01b822a887300e421c40ad806602b2057c033015d02a601980a8815700cc0554159808e05620a0c0350281032e02280ca819f011406740cd808a0332068c04501a109460248250828700d40a1422f806e08ba09fc035027d1176025845c88bf012c22f445b8096) (q (ReplayFast.packedGroup 6 0x24f447287cf0f222c5c58893e925de2c2458693af12af2c4c90993f28e2311c456a86750e22255c58c86d30bb22c2a4adc2292c81255eb1985e30f7e2c445858b1710eb14e4b33471188e22b543888b190806178c9988b0b0d9e2c52388cb110a721a04b13470f8e221a3c38744718f222c5cb198b110a7211c4a428b1888e358cc3c88b1727d22c2435d84712cd6196c3ba85850f021b6c2eb8b0b0942055c1f19439162a18643b186690cd62c4c355876d12422464b10885f09fe53a41c54471acd6196c3c88b170eea58cc4ad89570cea1a0433e86cb162214e49f496710bae2c2c3678157162a1d8c3348b1328ae1db4490891b12324da4965890d114e189c2e1833b067a163c238841f0872065443a8010ace358cc33a8b192cdf0faca90566b8f222c5cb19966b1616175c5888b192cdb14e4a42566b8f222c5c0df85852c66139c58885e527d21f0c36d8b092cd31aec2938706ac4323cc32d9317162a1b64353828311f619a4b1053178c264c5ab33c787252e4d62a1cc6130bae176c5858ad508b250e2b32d42b0ed5598e0bb8162acc350ac3b7565f80e60572b2dd2ef162147f62e691fcacab02341df527d8c3249f2b25c197212158c62178626a4531d6c914521b8f7e1e72795c277065d2c163c88b1695db1dac45dc8bb0c851e5642b891a8f231f143c8885b1e562c1cb25875516261d5c586879125722c2421b86ad0c221d6458287292c661e5458887790a662bb4315963511c12bb64ac82210452486c5764f2b9e56592c3ac8b05066a1dec3aa8b130eae2c343c892b9161210dc35686112c661e545888533093e1f8c47096550c4d3cae3c8885b8d721e823c8d64b0f221e5c3aa8b130eb22c143ab8b0d0e4258c458383c916262bb411486af2c660ccc308835310b6215442e9369124a18ac3b785531e561f8ab18c3352cb621b449f963116320f7cb2ed2b10d060e7ab18d1710bb60f5c588963115a9596e19a877b0c2258ccb2cc85911ca243c1aa96578aaa1dbab25c7c52c9559463b38652873b1a1c1ce890cac971ae4b28865b27f62c243cd8b11093e4a7458685332c95595632d96330c221ab421b865d10762c5444b86d92ca712e42848706ac9717a42de87070fa61b6436d89432c962c52b28d3fb16121ae4588849f253a2c3429996330b7a2354b27c8e50ed959362ed8b18ac974c7458c56498cd2591e36c8706ac8b23f441e5643ab4e4ac2b20d5d306665362b1fd36911ad58f625e889911d158ee248844eac6b0ccc3f15633ac6a58cab1cc491089158de3e293faac6b1d0458b86bf0f8a4a743a28b0cac671d0c5895631832e55aab17c459127558b63df879aac570f649c1936da6da1052b14c289073d589e2de96258fa6250cb11c3e5244958863088b12a9271cecb0794930781587e28d930aa4571b24915561d888a1b0431e836f0b0148d610183eb246a4ac2b0dc3432c35542645f9508ac3749041bb817d0299586611c86c305a9585e3b688df91be246aa3bd4771241562e8ff87a6aa031b0ca80412988d21194940958a824f04a4093873cac2b022c07b92650172577c06b9613894a1ba4afa400f801e002c27480cd08b622443fa561184aa1b9418644e581f2077c10844dd821e050226cc4e50d2a1372264c4d909921a9a415c0f310561442b07c34905460f02b06c64104a1582e3618636a4f7112c22386c124f5582601980ef0f99581e0758033008e043c3ec87f92c05581634b86a509c1000600080aaac0706d409f5601822206bc09f462d89221aec31655ff8d6e19caafec5fd0bf61c32afdc75d0c79202e448880a90a71f6c4298322abf31c84396857cabef1a3c34d84e0abeb1b24a9a55f3a48a57c643b8416abdf06141cb47ed81121fb2af6c4770fb957ae34a86a505a915b636387590f45134e26284d30d4d15962b2856d0e7918b63168448825704ac39e55e9821e04fa317c62f047d579e1378256abcb15bc0a655e3823e05323f5c8330fd5578604680b8901f02640d24805822a06740ac8805101d577e04580f701b1577643b95dba3fe4ac247fc77b11fe576638d95d7a562488e911839eabab09e411e55d386660d4aae8c1c702d2145408a87ef100a0562984c0412611573e23f80f326c557364618922ab9714e42988db2ab931d7c2a3857eab8f19d495855c5a6c2189aae1c17d06ce0e6228ac0890199143e287805b0a29570623f8f16ab7f05f41be536781f60bfc9b39202ab7b20cc3ed55bb80f601f41cb55ad80ea56b2adcc07500e60e62adbc5390a6236d2adac7410eda248448d88f30f9e190c33a8786ab671d143a38cf6ab6350ac3c455af825e00baad6c073072d56ae03d8396a527121494955a9a5ca5084ad3c8e5127d5696109822aab470b1c11e55a185fe03ec197559b86860f04a5183bca6970a64acd934aab3f05fc0a8559d85320efaacdc72907815666426878aab2f029c0de559586960f02ac9c84d0f11564607f80beab1f05d40b1558d81f20372401c7f91005562e37186a6ab1302340d2558790be2152ac2c0930349560e0e68feaab0321641aa557f8eb20f1c1a1879d0d2e0f02abec7532af70cccabcc13b06a9557e1f1955eaaef0f0c1a58164aaeb100414f92dd0e5e0f0aab9c7410f1154462989510aae31d2ca02556f877a0efc397869d0f7955b6356952e8fd3) (ReplayFast.packedGroup 6 0x2362bd2c6e50cad5e8e13b823aaf432434430838486db05f40a8836d2e4d5e7e08180be8c771d6c31d4493892616eabcec6c50f455d262489748af3707d49f25799808e05ac3ee57978476546411e579580fa01dc36f832eae0303ec06d970127a95e4e13a864d0ce55e4607e84fd2f1f07bc9fb578d8c6208fa21cc6bd0e15002601c88850fba002421c578b82025d7abc4c0fb285948469088510af0f040c26895e0af0b070cb7d57838d1e1a7416a524b84fe492abc0c09b01321a9abbfc75b2ead5df604d84aea5b74b6c12d55e7842e579abbdc6dd094a1aec3535779866a5c2cb5a8354a9a357e42be857b29a2168abbbc6b1093e12e2443c887087152963c094a4aeeb4ebcbb9d42b28415dc6181976f81f6480abb6c49b097153aea89833329d55dae2438466aed305ec10843138d724a72185c3130d3a0c2abb3c5db0ba6175c5f156898d7e5a22bb2c6970f455d6ebad84daaec7186c30b844aaec303e49fb575f811a4992baec74129055d6e364926509b15d6636c86529277116432e893aabd3059caf4527ba8c6108493d57578d6e18dabaac6b70c7104ae096812aaea7020cba952298d8248a2ba9c0e301555d4603c807504215b9626980b8901b00e423c93048fcb1f94055419d81125c6a0cdc1b1010a00cc07981690382011c3e687d9100220349a48159033a066cb7280ab0a724e0c99993d8ad4f07d4b53574f890616c2ba6d3051052082aadfc1032b7d5d2e27e80fd01b10b760d781c104150b4e169869705b95726011801d002a00a4ae457498c6219caba3c6b70c695d160119264910f221c2d85683ad06082aba1c49108955d062458468ae7f135405c573d81fe02e2b9dc0ff24c95ce62108485088d5cde07784b501555cd604280aaa69f05a40e0934f02b15cce140807eaabb0774aae57318106038c066572f824e057ab96c1ef2c295cae04580f701715ca6aef83ff1d5157b608e816093b7276c4eb807e869b012caf6421984320d32b93c12302995c961408672ae470d9ca0a560182da5802b90c36724ed5c7e04780910d4d5c763188448acff09bcb3f571b89d20332b8cc1cd05ca032ab8bc1cd0a295bae01a96eaae2b00d40b7847f2dd55c4e20f864108b95c460f6942cabcb047caf256a58d7a5a92b87c5c90f3f1d5c3cf570d81ee4992b85c3db12155c261f295a5a67a4ac22b6c3cb0ad91fae35b937286070be418186a6898b07acaae42b98206131404880ba815f02bc3f595a485630ac433d82b89193082c46485b0ae0f00b411f47ff8ffe04fab82c07300ee16eab81c88d260a001422d5701812a0be406d56ff84164a2c09f56fd890a140ca31524b8212492ab7dc08901955be63ac8755047d5bde16a82db020202e2b7ac5891ca90e3e13e838eade70ffc0d256f181264aeaae8c0e52ba15bbe0728e1ca6ef38ac0b78e909d373a6c9bb8ea4addb05c40b68e34add74c143fe813eadd303dc04580d69ccb39940d88dfaadcf00fc01d82daadc31a8439c86170c3a1c9416c82d52d165b82b72c0eb2dc7021405456e186f208fab6fc173023a0532ad5c6190c2e0a04ad58672ab7f134405c55bd872256fc1cb4e9b84d6099c74d422fab7a08bab6ed5a725c95b2e36387252d965b6e3e2879cadb303ac0798e02adaf05f41cb56d58ae6135422656d38036018c05c436b86d65a4ab68c27d072d3aa604580da8b27164c76482651d71164e13682671d51122624485929c4f38c42c48e26ad7703ac04296baad9f23ec43783a4ad9301ecb6456cd82d205b472888cf1c695b2e1e583912d715b2603e8398ad8f14343ef56c582f60542b61c3a1036e206443856c19ac619746b0535f82b24d7c2d856b9ad723baab5fc11f029d5af60d896bc919f05cc46756bd81d602140e096bb81521f963f2820aad731e4c77056938c2e1874b4956b78f263c9ab5ad24510a95ace01180b8ad6305a40ac56af8096011c72656ad8e561cdc30c861b0b4613e423356ab8c32187412d54cda99a0e92b54c6170c3a09ec11f4f239e0e156c79156a789fa577ab52c32d0e1915ae30b861b0ad6112a2c9c6190c36164c234538987c24ec4127938892c3257c4b0807ead4725644ae807ead43132cb4fc48d08915a7619582810e115a2e01e968aad3705f40a856998c463762b4bc93d24420e82b4ace07036a38e241ac8350f995a4e13c823ead2305b41339606ad1f1d443118352ad1b0c94384433782660cdc1aa449d8d5a10c424e84bcad17047c04692baad131d543d155018eba54023efc7df0b615a1e3618634919f04740a547ff8ffe233c2d856858842112a443c88711955a0e41287f902795a06139825aacff085c11d53e18eae4f82b3ec10124c959ee11f837f04f61952b3cc34905460eeab3bc17b029559d632c94490ca559ce31e827b0c6959c60bf9278acd7040408484deacb71bf437986a6ac9b14e42e1564187ca4894b10d341127d562eac58918a75b1f3c9d6554f882e2c3643c87cf0f112c2e13c824288e31e4458b8471161a553cb2d8b1896130f044abc1f1081d1c4630c87670e2111c62388b0f2a9e1e4458c9633162e17445888b0b0da64b4c3d39483161224fc35588e512ad553e23885d3161d53a635c9439878e54ea388c5452a9d11c62388ad50e22593258ac5c316271f4c4a1923a8e231c44b1987a7127e)))) (q (q (ReplayFast.packedGroup 6 0xc641f098409f0731d47c18b82816b1f0c3e280b518ea0c648bf40b586862b443c082990d7a502cbe982d9046e5b84889977b016a369c6ef949707ae06245c185330942170c46d882125aa30540cf9866a5ab080c06481d6a227378c0c48d810d5a61546ef504f885e10dc96a8de29f030dd41bc82770eba08f24abc3430f861f146638957292e2e0c88983c3077a1a5c35282a506ce0da41b28f810e021c1413e832f2cfa18dc0828de3209e30546ef85eb0baa13846e994551b01413e1f3820321a240ec0d98f709f030d0c1de836707860a943e187c5292e2e0c63a83192b5a0f84932904f21be06cc7c051138f8a1f0c4ab9497198e444c13e95ad065d3fae8328f99036a44b2744c78107ce080c74491251ee23fac1d980a701921a9c6c084a51b4d444ea4b91129f0736042e78f82a2271544c2f87c30f8a2e0c63a83192b5a0f84baf9113209e06d47c058738b4e374ac38c6b72bf5255e1eb87c30f8a331c4ab8c750632105443d88e50e8a103cc37c76f0b4e17546e9586da5962122c35c6b511f561a613e832e92af1f0c4ab985cb0cf61740c483c50d7a0a645688acd0f025f4cb0c82d90462378caf0977b2592369c93f84a10db2170c6f288d711e65f1ac32c423095d60ae3a9813b3055618e2e791a8b0c3446430291a0b0bf05f4af1585d85320d0c1e283c0a0af415c8d481b50c0a446aa4bc3c5292d616e29998598942170ac2bd27300ea53127c1c0a7017a3e0a26bc4c709ae1a9aab4c4012ad161561108239308f378c3a78437308e614e299984cb05360a41aa5851a1d644840d88f8eb09f0d2c0a7839120a94f769b4889727b9613624f85c2b0975c7c05c5849adee023416d5847ac7e18aac22c4230d4d610e08080bea1c324bc8705841875a462ac1fc68f0d36136a475c8eb10ba574ac1ec42308995d96bb283c0b077246c42b8354b073402c89681c7216d60de11a802e847759cc11d8446a58b009c96258358846111ac19c3ff2fe5444e8898605231560c62e184990d4d43865c185eb182a43846ef582f80ee01ec10850e1831a4382c16c65b044218dac15c20306aa105cc14c85710f1609e8759121035e417ac12d05f21d606cc7c7582380fa16ea45dc8bb0ed96086186830b0dd24fdac0fc10504213b8e7718edf0fc560760489264b03746ec82f855b235d606629985c28a9f10ac2a7531b861a4c6c18a581786925c641e1581587c6604e1f08bb0847759cc03e8491047618dac08c3e107c62ebac07c7790a662432c06c39706f559ce31e96730475191e4798646b0170f8c60a5809864a4aaac03c3eb125924be14f83ff07851a3624f868d11f64cb446b892ea88f1e9c29c9447127960167cd90f93007023405e579d8b965e72aeac3433006047c92095d506f1600e1a1961b047a01e413c814d06f1600604d81a4afff1af438657fd851a0ce412782ed870a0bb4bfdc84b10c9523e14b948eaff30fbc5fb57f782ee057abfac3d907ca34cabf9c29f250d5fc680396631fa10256a0780df012a0f02bf7c11d02bd5fb6b31816302e60de23eac6d706320a143ea57eba3fe4914958868326415fa618b870eafcf1aac3a48628a5ff1abc97f57e5928a220449f8863082e05a41c357e38e8221e443b97e18f9e47fcae3d5c70f0d4bfe18c92ff26195f7e01f806f007a01b41cb8374afbb127ca6393aeafb756f41bb57d98462087abebc52d2bc15f560c692f08fab12843ea82eeafa71af4be8c29905a95f3eb8c960ead9f0a34368877b2d9d5eee11496292d6a5eeabe6c319050a4f1abe5c28d275e4c9499057c9849e4cacbe3c65d27615f163c3892b248a0f7c990868310d15f0636f8295064a1af4186837f05a95efe14a86bd0d4d5e6e2458464909b2134a3e5719804a00a40d25411893e50427bec0a71ef9595605e808f2ca94c7e3638299263d4d5e29593569217544c992890aa9870cd4a615629866a58a2a8dc7812a35494e3099252a9a31514a68488788f6221ab7fc16d2dfd49ee242927a815f098c05756e18d225b82b81c04b2e05573e0b895cea7a31e049e8442980a610a2916c49f245952ae3a594aaa69f04549a7419b822a066ab5dc0892e310b760b482dcac0f06c4b5d400f81d2003aa82c1692c0d1a2608e9504873b1a241ce561d8eba5872aecc67d2bb14d363a7934c924f09bc493578d86725f02b8dc6e12f7d0676074819cae2703a4b8d447d88fa5c4ab66c1712d995af60b496bcad3b1af4b4e560382da580ab06c2672c195d2613d9748ae5313f4bcd55e584f65e32317c27b0c5d57260a395c881ef03dcb94417f82fe5792b8ec4912e394c5e3679316ac931adcb24534b87924d2aad1c2772b4524260b3890891c71b6c4714b0788e22c1a189c7c506255c36045970caf8705ecaf15685890a5a12754c0f71d5115ae247856aa9731d74a5c51fd8d8a47f2a31c48528c513ce24384f2a51f12149475283807e4a0a439c3f110e64a7abe0c28907e20e7abdfc7632ce95ef643887d30b855eee3a3938aaf7357d426382d68fff05bc3ff536d87b64db4b855537864a54dabdbd32d126e1e22221c66f08855ed61018416aa770f2ca9d57b3ae72194abd8c6790b815ebe1ef819310e60e8abd6d33307495eae92192b0af5319d433d95d6af4f032436b83fd25622504425889d05e61a2c27848d984fa) (q (ReplayFast.packedGroup 6 0x414636c843892531f1405a87c30aa224a498898869d870f64bec8414925324a47614efb87b60a3482b4ec38f8602d4c42877b0e8a0ce41ec962b18ea105477d887b064a23948c38ec323061dbc48783670aaa4142494c7c5016a1f0c49498870aa24c461e88b83027661ba494c7c51251415e0c9987b26660e8a494c7c31b022e0c05a98851df6415c63a83d3014e3bd477991a11f3256b449450578f8602d4c428b831df61b7c18b85510d7a0a54c46823920ae4c4416b80271dca56b405c588d8f8636045658acf0e8a15446f184370d5a6234a3b876cb11b0aa436f82df062e196c332866308721834295844f2276081cb2bc20910a53bee1ec83390ef61d142048cc71df647148d4828d06ce4c84834886d11ca595ac45c6cf11f916d62da8186b1132344c2958878f8a3422c42c7c51aa14a163a29284b07704ecc1d987eb107170cc40c68b074561fe3a29470aa1b14c4a8658318e8a60c2a66d4cd10a961f619a9578b0f7064cc2954cd91a24914a66587980460532c3bc12b035561d642082b4b0df4684b4d9064af5b5eb4c29586791a2170ac30d4df074e21b4c2ac5c30d0a243ac27d0eb2d7e417ac23c23920ae009cb7b584583263022c20c5331a8953be0d98562a6470914991841491130914a7747e191121f82c18c613301d5ee61a297b8b0571b843b18654b017169c2b043a78ef6235446d890f265a1a1c1d357d9866a1dec43d88792cb248843439320acb31d14b2c5657acae243a997c459265e4c5abdcc2972fb154b634a86a505b54c4614a93110d920a5430b94b904725ee2988c6170d8652e4c229056853b080caf994de843f0a7412a821e85a700fc01d82d2a40b062c0cb8b74a22714cc0cb849f2f7a4812870c6e10ca9437e12286549dc757ec77186368a47148c2255057a9725404771c491088d3a2628d8899894a1382409c75d2a5902d63e287c3016a204c1ff88991d120c94684855117060f5409d984f28253a266848ddf278a0ffc36f829f0e8a2b4456687810aa24aac188830d1b4e034c2508ee3125e0e44394873906920d2c0178e892f7e2e0c0a793350276173c82f4e899a1214cc36f829f0f0231d4b3f8e890d4e108c31e8de312b718444ad4ee38a661d140c48b830276170c46a885912ad22663e187c515a2204c56680b507fe377c29986df053e1e041a183c3031206840cf92bb11321bec35384990b862354472874530dd226614f83ff06860f0c0d08ddf0312525c29986df0e8a154495583111b4e5c3425085c311aa236c472881b11323b8c2938f83a4261c2a771cb8318ea36042e78f83014e06e42088f9c9133377c29985c311ae225c63a85510d521aec35b88991b023e0c6f182af2621204e3e187c50e8a3054409831720ae34241c883e30666105443d887710b223941aa876f0aaa17ac77150578f8a1f0c05a8813062e305414f834320ae0f0c1eb841510f24b2c6ef8b8321930634a9850578f8a1f0c40983171bbe2e0c60a8203031254c446d88810839413e8db84b51f1d204e3e187c5182a2e0c4098d0907c63e26199982a92af0ccc1aa48138f861f146ef87c30f8a30545c18203031a204c4ab90eb0c0a43324abc7c50f8602d45c18c15031a255c10188130dbe0a7cc3083ad06225c3404981a5023e0f8c82b8f8892af0a7c82748138f861f145c18c15031a0d0c10180b5053e255cc2e90e107860f04ad68c7507ae0d949398417219221e415788130371255e5c18c15031a14cc36f829f0f021544962904f12ae437c1d68311061a5c34139985f2e322e0c60a95ad04b653141f193f70c324ef4bbd85cea1bf2e0c60a818d04060a7c3c0980b2b5a105c93988791d0a4b2cc18495798ea2e0c36f85510d761adc4ab8d810b9e11346f183d7014e10dc188970d1f41413e60a82030d7a0f1416c980b013e105c0dc881310f13a2635486bb0d6e36046f18229086e23ac31549578a661aa435d86b7113236046f1849f086e170c46b88db112e220425e82af0829226635d86b7308e360205ac7c30f8a02d46848cc7170604ec3a283e106660d5442a885d10be24949bd876d0ede0914127865b0b4e37946e9887d8ece4dc2421d5b924e502d63e187c5198e0d0c4ab8b83016a617463a8e890df61bc438087052dc2210c6c0887d1132413c1e148998f861f1463a8319222521f638287010de21bec3e187c5170631d414283190f023054c0f83e70406468c43e884b05de369c44c904f854a59f42f5960491331294353927d0c2e3a5c6f2865d1bc5210e1428319014e1ad449388431082226443e90df07861a941518ddf209e559a8d1c3e704061062744c7c30f8a31d418c917f1d12305488983e12301444e3a290df10f62394c3750df87ae1052744c7c30f8a2e0c63a828506321e041f38203083221f4420884b05de369c36e89271b021aec2528e890d4e0eac86f818d1bbd3a262fc8e7c924f029c35a82b4816b1f0c3e28957198e2b445668781031202d418b86fb0de2444c63a978b2dc2249c1d683b31d1206840cf8ddf257614cc35384990b86236c4408f8187c21052744cb83198e3054bc4981f1d11249e2a887c30f8a331c4ab80b522265b84af187010de20d0c1ba83791f02249c11a87210caa378c6f2865d23455b8603c8073065d444ea4b81f10f86103a05ac5eb0f861f1405a83c518ea) (ReplayFast.packedGroup 6 0x3dbe7b79129096a449ab41c1af2d05543e298950eb0eb12d47cc4f838d66501418c828530ea24ca05ac0b50e963e0cc60878931563e0c05a874b0f1224ac922939ab18302d43a58f830a664922c5ec6130d9e128447d58ab87b262aa91fd23f0c6d52ce2d392853182157a93ec74b0eea18444874f838f8602d4a598f8324fa1d2cc5e98bb8f1262d642e8936a4fb3514293874b24fa31aca028931126e2394440987f1b8e2ddc2ea9814a9970f84a655815b19a5ed460458098dbe103a93ec6bb0e96525c1eb8789126624c449b88f311ca22043b698df0cb61b7c36c9501197a3774be38dd89f073e0c05a87c3167e1d2c3c4892b11a2632a7c1d4b31f0602d43a587c30f1224ac46889310f021dd43c18391302a0a7cc0483d524fa3b449d198ceb01302d43a58789125623449d1829f0f860e4405a874b0f1224c442c87810a6612c43ba98b5318a584cc048ee1317618141018e82b02b0e4405a8783302a0f542f591a0b02b02d43a58789125623449d182990f8602d43a58789126e220449888590f0214cc2588775316a60542ec98c4b02b1d2cc0a97b53175633ec4c8ceca4fb1aec29386dd094a49f42f585d108da3a24b59d70d0a0d3e0e05a874b29661e2449b88811262239435d85270f065accc2e8f830dbe0a7cc6a930787ae637a7c1d85d016a1d2c3e18789126e220449888e50a661aec293878331d64c1cc6a869d31c26344c6986b3319e0c5c7c15307816a1d2c2998789126222ccc4289371102239443186bb0a4e1f0c1eb840f037e1db420b84150cb60c5c983870b035e1a6c2b1842f0bd6136ac75c0b530c71d2c3c4984792562344a9856b3816a1d2c3c4892b11a20624a9847fb8ff62292a97c2850632249aa8cd71f017953be49588d130a614cc49888b31266225ca7754b3816a1f0c3a587750f061544a8c83910b9e3b7c3c4893110b262f429994b32a8e3382a8cd52f016a1f0c3a5878912622394a8c987f07c6611aa8cc0b50e961f0c3c48935103224c447289331082225c2a887830b9e54bc1eb86b12a3235145bb98cd0686525c1f08c6b197a1dbc053892f031206ec0dc855b082212f43458926aa3302d4358874b0f1224ac468893111ca22cc49988970f8614ccc2996b3167e1db432d951929df53bcab356b3816a1d2c3c4892b11a2614c0c485330d6224cc420889707ae1f0c3c18343292e63541de82830d2e0a9414f80bd31a66344c6780a706324874ab38f8f044210bc21b83690c7a330aa8cc42f086e352c35b9518aa5f02d43e1874b0f061544a9783910b9e618c8d0878907a20eb4495893721d6234444084172d662ddc92b8b4ead6706bcb59530781e261fc3b6876f269e120c13685af0716082c0249306b1d35ce431a552f816a1f0c3a5878912562344a978d4531962cfaa97c74b0f1224dc440893111ca54bc5a797b530fe611e5ef85d51ae154be1a1874b0f1224ac468893326d215443c185cf0d6254bcc23874b0f1224dc44094b516ee31acbda841518120c644978cbcb1cf234492b58e58a1212eac23c1893006614c5bb8c6b014e3e641d68f9caa5f154435e829930ba0f14c24984703120884c29952eb1c703c4136974cb1c31a7434b98df8eda105432d83170e1563760c582030371148e270852309c549263ba83d906724922c6dc29907a963660c5986e8e371a1c38d839eb1af065c0c58b76b17b62f45bb58d587860efc1a183d4b19f02d43a58787126222cc499884105061a5c3528927056a633c04f81b30ac610bc26f860109c5634e1f08c20b1a30f8458358bbb1762baac67c3e1192d63361f18c08b1974e8ca988d27031a17645e958c9840648ba3f2c1c10fc9631e0d98f76b16b62d459658c5aaf633b2bb6c4372ed9630e09d8a32aa5f54bc6ec58c18cb610bc31a58bf84063022c5ed57b1a0562eeabd8bc2b173103ca4b58b7853e0ffc1df58b5969e2d6419986c924fa53e45c058b3868624bac58c18930b562be9929404b15b126c47d58ab926e2204495924512622394431874b06720a44c52876d270661bc1c3838530fe1dbc20b8415031e05ac0ac8267041262a61918851100d629e36b88fab14b24ac92a893711021d2cbda8290a4ab49144689254b14701440298658900b1a9416b4291926e2204495924512622394431833930de4c84c3f84170ede0e1c14885af03822012c50c9310f11627e9f893a2b13b0f8cbda4b0d961a5ed2c4dc49f097562661999658b12f1d74a52589587ce0bba0dbc203031a06da41ac38707160cec024883504a14d4e9a9820a8fcb021407581b10fc95a0e088816d2d054a2e945820ab10b00d401c8562b09f064cc3756b38722613c82f81892d8a05440a79851125301ccb59439d832e614c999956a816b1f143e18acb159e02d4c428929073a2e0ac49c6810b854c461ed828d0745110e3ae8442925324a43e180b526226212c48c55b2299623e96484dab11b4e0ca56876ca6230c5c35d85270e8a0ce49888cc70dbe1c2c32d876d123648849908687301e377a494c7c51251621e1448927014e240c20881b8b0df0f64a6f439d8e8a0ce41ec841510f621e443188e524420e1c3b7987f2642537c2d7828f0522062c0c7839d02b214d43e5c7cb100d24a62a885cf12514c461ec8339062e0a3418c932118ea21b443188e5070a1db4127865b1bca))) (q (ReplayFast.packedGroup 6 0x1f5a419d6b101e262a2116c83910660944a10822c8faf65641f8833932362394bd48a2d0d72279c144978d10e6491434086cb0da621dc9d987590f8a4fecb2b87d713d62d42b2bc9eb1aa54ece4f3978d248a21dc14488730d960aa435c83f10672646c4728a2d333a27ae28f98de93cf0fc419c991b11ca218caeb8a2d27660f2c57b89e713d65fac3b7876d070e0e1443b848304ce05ac20a9657082d4ece35c8a2d0722309c3e293b28faf5e3443788970fae029c18b84bb0a121c32cacc3f106721c7cc8d88e510c62164aeb8a2d0eda0d541a9876f070e0e14133810f02ce120c2c382130b621ffc46688c71072200412881590d9a6562ccecce3333a309aaa6c49f0d6a553255ac193309928b61f8833907361d14ccf97eb0e3e646cc8e88e110ee24644318417082a1dbc3b6838702d203c42d685530cb60f4c315c33907e2646c4318387008e0e1413297a92bae665c1548853006e28b431595011569667eccf83cb0d721d141f883390f8a5fac38f95d710ee246429984150eda0c5c32d87090d961b7c43982891835667e1c886b90e8a1f14ccf93b387e21e941cd97eb23562464204876d0dbe0c949d9599f87360f32ccec2890da621caccdc3f129be5e340c98c68b3332db4a888ae88faf0a243eb978cb31f1b54cc75997867264961f89924b32b0a5418759938d2a1a6c384548ba91621c2cc8d72b061d1b963b386e50ca91f5e3eb8926b31f1b4c65046578db2195acc6c6d92cd1586614183172c31662e5d1954b175952ce3a294b2b3130324a95598785320cbacb0c5330b4e6582771c6b70eba3b8a8d6c5a72359571e29995c6afd31294bf45985831a4432b28c6e52ca1660e36c87670cd2194acc0c5a729c565fe35e8708a64f1e3499359578db2655aae3d5c70cee19f4434597d8d360c3a870c65b048a438286fc6e10ec6437acbdc85906a565e636c9472b08f55c40c69846a24f1d14893597783de5612b0dc34306fa047cb0d5975ad3638dacb9c04f009a07eac74c6b70cd263a2ac0d581126165c60c985be91c71c84471596f851221cabc1c2792f065a72cb6c24f10da218c1c258e9b1d2195a1a0c6b90eaa0d02a0dc4a1283565ae09381648c8f191c4605969a59e4fd2cb3d72b05ad659691087cf2a720e7acabc6b732ad658e14a9618af430914bd056359dd258d2cb0c157031a4c0ca0b85beb0d71dec1448913893661aa1f7c3ef06721dec2998197074e170c3458685112a244aae3c775121a243c49e89312b8d0e9e1f78339032e0e9acafc6d5258f4b1c48259298ef21e9c49f9929127952ce29894b2ae7b0234b9e57e98dba1474b59968509b55ad619a828904520e94b5a8356897f029c21b86af26d2225c42092df097e249c32d85092fd1575e1f986d5051a575acaec3f528fe48e2cadd781034565660c583f52d2f5a5c95853458e8a14c42d387e326894cde2b093370b79655e3348708b14f1284c5352a5a54a24facaac50909dd654e35e82d6b2a31accbae443d887a10b2b2ed1ff248a5972ca7c6bd05b1622e309988aa96352c4c0c594d926a53b29f3d3e7274551ce2d38531117e23942c594732509506e22c941ab29760dc03f594987be487a988c18b2621651e3aa8636b28b1c3424d98e4b2875e7cc21870cb2831d9439e562d8d7258b2c9fc20321b53b8ec1b8ee2a9ff0a1418c94feb27b47fc41e4f93814e3e4a47fc6d3093623fabf7d2ed299505ce0b997eeb27750249125939a81251f2c9bc391238164d6c4c8930aab30c64aac43418db20d023d1c6b90f455ece9639256905b19a4aa543418cd25ecc31a433f86820cfc3e3882d045564ce35c879caa87065caa185be873b0f741ce56538d5a10dc24f86db0d72495c46b9369112e594c96f563bac76113c2468706aca7196cb2954ef886e53bac98c44f325f41ec8fb855b23c164b61ff91ab0f2646a2c95d10d035e41eac94c90f2a2f4b2ca8b59278dba1474385471f8eee1c7ac92d7a92f89648e2989922b1ff1d1429998fe853b0f640c5829cb2476434c7cc77b244263e2c90d4a112095ace28e96b331e54126101912ea08f41243c99046b23f490c9ac591d87be1ddc19a95d92cb2646e436991a8e3f576438f890f265a646e49f965cabb31a1caec5919a8fa06349219530b22f1b541f4959325614bde36f92f6b22b1acc43457bf8dbe5efac89c271065d64462d3905cb21f1dfc37392f6b21b246cc3f590b8b4e4fbac84c13b320f4704b4d907ab20b080c0c690dcb207454c83d81b51f616406b2c8930b1ff064cc3058fd8406062c86e554f84060f8caa758dbb1b60f0a491c5310b4e248ac7dc3b30d4d63e638d890cb1ef19a438558f587c6637ac79c6bb1d1161b6999953085df61b417758f1a01e42f40e39132b1df147425284de8b0712840cb83dd0b0563b6246844eb1d759843c458e1832e614a491c7450276158445b89230edd61f60c994cd8a661d1419a94cd30f947668ec84112329602e1e3980ab0c31dec1ec833930c152b6a56986eb0ef5e04c3b58d389920b62c68c3332af75364abd54ada95a1dba422c84511b5633e3b79635123163362009412b1971b8432955358d8e5b2ca9a58c5891e113a3e5c7cb02b163063aa86bf0c79444e14483dd222560de020803f0c793b8ec1b8ee2b0171004bf9534d8a664d32893c5313015) (q (ReplayFast.packedGroup 6 0xa8cc0b56bb81ce5aea007c473001d608e35b98a8afcb185cc4b556d8e9e55b2becc6bb31dd54d63be9534a5bf1d3c96f55498d5e552298fc3c9263d1ed63c087b4a6831d1c9a054eb8e9a53aabc6c65b0cba194c6f253858d5e55241149384ad1319a49f948df8d5e1974aa488df2841586619c996d2735581e3b18340abef1d8cc65556b8a4e138426c95f7094e5d0cb34553b8a4e1c32a6fc8d511b6243c996868707494c9e35993269e43169c29887450aa261fc48d890d1dd23c840c2982307293b5636d96689d871d649fd480991662394a5947a38a6614c46e345378d7e60da29ac0a71f350a463348638849b1ae436f877d2d9615b419282950796634a0c8ced506720f6440487a31d863b5419c83d910121d1408d8ddf155e2aac924878932ca316c29b8535314a0a44c558861123606441264ec38d723b5408d80b50e8a3b0c18b94df0632623465e865b32b1537e76183170d721df476a811b016a0f643bd839b106631ac1a797d92d960e4420b8ee923566264204886d16ee1b7ca6f81b10e1a47047c8971f2b7d3b0e76a811b016a58ac7618832a8bb0a341cf47a38ba6176c3d18b669dab14ccc7f83d90e8a0ce440498f910c221e41c38417082a03c49a7986098b751743c44a2396061154596483398d6115468148098e8a648a3d1c29d17f118ae1c891a48a87120c9af411b82361eaa147c2211445063e192843882370a3c1f88339127e24f443188e52442150c4049383070a091408d818f0c56493c2f59688831f24fc43183f106720e14472811b0e8a1db4133987f070e24f49109383128a220414e95d729be105420b818f106518ae3a2876d0cb661fc57e8af90c22197443e980f16e5046e49e9221270620242a183f10236172457b89e718a9046e2a1828f0f4624f491093831012150c39f87570eb2046c3158c26823724fc43183f106720e141c3893d24424e0c4048543071a251444088e510b21cfc3ab87590eda1dbc613848304ce05ac08d49fb8d721f143d048098a861b1c76a87c52a7518ae49f88e510c60fc419c8808823755ac20a84170e3e0d5408d80f12dd5150e4f5833907e224fc431838d128a220449e922111ca4e0c1c296070a8627ec62d95d7082a5f9420b874504ca03c43b6876f0906214a2a1d6072c32150c3a187451b71150e49f88e510c60fc419c8385048a581cb0c978d128a220420b841501e209941c3893d2442537c08a97e52bb2279c76a834f071a25049b4877b0eda1dbc487865b0906161c2a185530c555e365bd8b630e865084c3f876d16fe2db432d887cac0f24f491093832c0e666c5805607927e218c1f88339070a091449e92212c0e58644f38b7b0e8623943b6865b06721dec5bd86112842243cc7b853916d9581eb0387431bae586676a828f128a220449e922107e24a7cb0c8414ac0f24fc43183f106720e141228ed50aa20e1c472877b0eda1dbc32d84832a02375c3089421121e045c2c3978d2c0e2db2bc6c58531ee581e14e935e9dab2514440893d244224fc431828f07e21e9419c839b07225e341c38385048a4a7c76a94df23363b4c20a97e5082e0a0c204831703821b7cb03830f1f0e5cac26491a090131db41c3838504ce2022210c4210891551691092cb2a895a1e3ad9686b33b36b40ab8bf4ad1b1af436f968cb2b31b7c384591f8dba141ac7bc87d16fd5e9622897a492271b4c48958ad8cd2368ac54c6d931ed601635886ab169158c638584db0cb658c2bf0c91b2fc22462a36c75b27e6111432d946d0af1549636e9524a6bf05ac9af438d8092011c1c653238ebe15e42be84412645202649f88e50ede24f491088592986575c1a9871f06aa08b42c3880912115516aa285c2afd71ac4c5647cb8e8e1db2126c385070e1dbc126816b0f955ea6472991aacaf0624c025409a8124ac2a5dd91f0f5951fe0ab8c62a767301c0ab8dc4a647052403f4a238cb621463a186ad0c51115e32d937288ab1b1ca9d422d842608b2147c3f10672646c43189eb2bae11543d2839b051e115c428840b14464a445cc8baf2fd61ba414a838510ee4c8a948d47f27b5288e603829d16e921462ec828e88af11541cd82a907a50a3e1f889eb08aa288c3d5893d2442537c147920507e2251444083393236218caeb97e5070a105420b80f110a10a3e22a89eb07e20ce4c8d88630f5624f4910929f051e1a2c341828329be25144408941113a575c0c881930316063c65d8c072fca0e1420a8417048a0c5c13282090baa115c0608a2c88af366c5518aa71b8a13c422b845325212146428820a99eb0a5436f8325061931f6996894510e21f4c29c9893256128b636f830e94470fc4a3f978c943f52ec0a049eb8e82665a428c2651052214419149e78326537a22ac31307e21154bf58d8910ee1f5e18b841489e70c946c4445593ce1f5c3a38a2d07e227ac36992b1127a4884a6f845507962bdc0c98c5488ab0fc451687d70e8e279c4f586d32562251444086b90e860ce4c8d88632bae1df41c88a23143e31f4cce8cf3082a105cbf286df0f8a5b2cbdf8325070a03c4386995709e609944298cf508aa46d24f5cc470796338a4f3ca2d0fae1d0cb158317051221cc36986cd0d960c4c4f389eb1b131ae43e2939493d736243348d8693cf1ae441cc7c50e11150e2d887df118e00142a147d78626) (ReplayFast.packedGroup 6 0x28c41c88b2d23721804302963507c232049f48cfd0c6e44743ef820702d605bc84a88cf206d4476104911d083918de32d86650cc23414683875b0d6e18dc43e9823064a59fab1ac4830d621e1c49b88812c6946e66848b2d0906196c3588787126e220451a8a3123420f548dc9635882e1054103820904da4fa43ef51b98d7a0f8464086df064a460c38584110c1a44828dac17b24f13c862658e2d19c204a41c68cd507223c847c891b5185e029c59651b599c23424358874105321e2c8d28931125624dc47288d111022cb43b6876f090646d487681b30362418489184172cee0f5c1a583c2a36b33845968189075a46ac1f18bc31a06613429c854126be42cc46781dd20c206d48914f2189963424716838d19aa04a41c88f21234a027c67086b10e8228d45188cf705920b44167878b165a5cac8c29161126224d480380e704d2239440c91c10eda1dbc24191b920c246d487681b9075a49ee20891aaa373196c8b085750ae618dc8d886231a0946d60b78111143d3c861ea91a49ddb196c3d14e2d896228d4518812919ee0e4459684cb1a121d043c48931126e2394440876d0ede196c24193f31a0a50843328d070db21e8c18b841d040e082402f85c70a4e22ac28c91b68f471aec293870a899704a41898cf682530e441c6874532b2132c3d18cd5079204a432d876d12424da471680b50b964702716cb2d185e154467080a725be341435f87551c5a02f40138025047538b67c887931f1d04a63d184cb32b20e3466a83910252470c3c991be82532cb41e48e2d1cc204a43aa86bf0c6a59fc3be85511dda341c7909739016a45d432091b49e431d5405a93fa9ddb185cb3f86d910fa195cc74927b28c60a8c28e97a3304504a6b3f8c2f0efa341432e87d11a0e338435c86190486090403e887d0cae00b415181289cc345843c9915e9c5b08849578d050cba188c68386b90db2154405a91b12cd258ea3d1c4cb32b21d141c8838d066638b432d8e6107921e8cabc95d31606088411492af16f91e8e19987450aa2215442e89250ede02d47768ee90fc614cc2aa90612d8a2ddc3d185d5317e448a730c3330e8a2cfcabc8855016a3bb477498410fc538b63a2876d1236215cae98221066655e41c68b3f07922c0c9c38b7d0d7e1d5431b8669170260c45bb45138aa21de42998e2d0fc65b140a8814f2d7e39847408073004606c405c8df689971d1405a84cb0a260ccc790983b17053c862c287751e41144e3a28d092b6261fa265c0b50e8a15441c896351a1228c451a8cfd165a1e248e08931125624d449b88e511a22064440876d0ede16b42d78d030b9e132c0db85d51785132e258855b236213542658f91237206d40d980ef083a616c1368512ac6b65b419980b50e8a0e443bc853332ce2e0cabc963510a9659e3bc874532cd38b62998779027655e471694d8b2db02d41c887451bbe4f14cb3c7891dd264d2cacc391016a4692ca2c3430f020a7cc1983c12f020692c91c0bd30060a941e058ff804601cc0a558f98de25c7ac7bc40f250d63be2f49648b1a71aec4978739266a4bdac57d227045265ec498588f8a3a1b7498054af853e52ba923c0a70d6e1d7433486350c6e10bc1109246b0ab14e49ac57cbafce4d849d7579988f611fcbbb523d813e48f2b0ec6b90b9a47f49f093f324521114b0e86ff046a1524c47562b8dbe0a5419298eea95b1b7c14a832533220b62427c0a71f0d0e361ec811b073658ac1c897cb07a2466c204838d0e8e1d04684438d8236213c1c694ad1bbd213e16f83d902360ce44cb8b8330aa60dca9c98a5064a218443c891b22fe0e1c1c284170eda03c4132832309065e6442757cb862662bab15d8af02361d7c18997cb2c5663dc08d9855071a377ab15c11b07b20ce40c898d30e2a1d0c3a08de317062b3c63a86b7053a279c0c982892c560c7c437886d10e24914190884111e6218c47287d310ee0e1c20b816931f2196c33487731bca648c001847531fd648e2c498ff8b861a0432158f98c6e4fcc110921d1b01634e08d94ad30ab2c0cc528b82af97046cc5783132f9661546ef8741071b0a741ec8339032260dca9c886110f2246c1c68387070a105c20a876d02d20994104848331a6000abe5c2a902360f6419c899713362e0c3a098372a72218443c891b070e0e1420b84150eda05a413280f10cb6120c42995012f962df2c7bc7411bbd61561ec811b13ce064ca5688710e2a1d0c3a087d31bc648acc268d80a95b0a741ec833903221dec4f3819310da21c492294ad10c623943e98877071a0e1c1c2876d082e05a424182670412000c29c985480074d7c00187deb1df659c18758af8322046c5b298ef1b8262bc67b9861ab6636d4c7b81930a726182c7bc29d07b20ce40c889e7032621b4a56885910c6239419b83870a861f2ac77c11b03222a4454683d906721d04a9c983710c221e448d8387070a105c20a876d02d2099410484830fbe634e2c39248b197064c6da58af8eb2046c0c88b6531563174b1593830d721f1418b831910de4fec9ca8cad112e359c6c686df014e1ad4ca258ab8f8a115291fc6b732ae19a491f553b8d7654eac54c10f2dd56296c579382b133127c47d58978a724922c46d2af2cfe1952c1bc7410ede246ca9cd2210f9e54e4990529187ea4a42bc1c32b2f054bde3c092f6b02f))))) (q (q (q (ReplayFast.packedGroup 6 0x55b41568c69078a58f2cc5c73f32c31aecc75c52731bd63a6bd3811b0eb2350ac36cca10ba232ca776c3251dd9461e36c887d0ca609148c3585b8da61b546425819a75e24ac8ff87aaac7b10dc35686bd0e4a1c8cbdf8325052a1264af582d90442027cb1e956cafdf0c5ca9d57ab8ebe1d64bd38bf528fa24fc49e886311ca4b2c3af875917ea0fac2d6873f0e421db4a10865b1b7a4dc4122838507161c74cce954b1b164d646d957a78b5a1cfc35583e52a4151ae08092e8a30f1144bd35177b3162e9a805d18720160b948bb5465834e578414c82d8855b225c24d82ad1225516634582ac9f43029c7d054578d7a617493f818909326062a0dc28d314d4a7eb708162a1c31c843e192dc9f471f0c8b845638a6610dc2b14e3fb0da4f6a6dbc7d32a61191e323858e912b1ddc19c8895253d35060538fa29a5b51942c74d15b1626172654c77b0672055ca2c4bcf8eea1844c538933275d2c3629986ab2ccd16b668a875d0ebe1cfc39085ad161a32a41f08bcf1b76350469683392a725864430891b1b6e0e14870876c9a831d742d6875f0e7e34545868ca91b22350462b4d91afde50126a0c75f0b5a1d745e78dbb1a2a1cfca4b840317e6553c5af4bcf8ebe16b43ae8b0d1b2232a2586c75f0eba16b46d8875d0b5a1d7c5868bf3179e36eca3e8945110262745af4bcf8e521d7c3ae85ad161a2fcc6a08bcf1256234471f4bcf8eba16b43af8b0d17e6345439f87250e464fd4a028d61179e315cb098d869c7f16fc2e08539094236ac2ee8d869a8306240cb95691a592f3e2508b5f031a1704a0d88da961b16b468a875d0ebe2c342ed8dba961b046c6969833078a0f94bf18c57082a1acc18b92d12556361a2d6cd410b5a2ae649591ff2c4516b62d685d30e422c343708d150eba1cfc55c8dc3157b51ccc504ab98b5a176c2e98b0d0dc234543ae85c510f218fc5fd989d16d118fe39f872128ae51cc33c85af92621e1a2d6c75d179e38fc1eb8ab9157a2c3431f8d150e7e5eac1ff8cc30f1224c449b88e511021db43b784150b5a16bc18e831b28d55eae68a875d0e7e5eaac20d853252e1e3a71fcd150eba1cfc71f97ab981e553c5be541b9102627271fc75d179e34543ae873f0e521c94391949718e2501449588d1016a506c1b98e3f125e0a7c0c48dd930a6616c6bd977b1b4138fe63894051256234449986b30eea330c7c18b7d18e2330c1428dd90bb23684c2d98a7036638faa0dc3bd031254c46ec46f78dee1a9a177c2ef27452de623c9362961b2c345bc8d919a2a1cfcc8b4b7996f21d745868d150e7e1e2449b88811b22169c6e685d5181e2df41f397b49b231cfcc758d149a9f50ac3c74b799a9e34543ae873f1b22553c5bc4d91961a1b446a783e70bae34543ae873f0ba6093caa78b710a66171442488bd2a22364406496670cf60bca6a7c5d70eba506c2ed8be70ba6353c5fd541b8bb6302a6a7d41b18052c363ae8d4f161a330c3ae8d150e7e06442ed8bab2a9e2c1aa6bd2ed31390da6a6b83692355353635d92f6961b2c346a78d150eba1d643af873f0e5235345e79497282631c41b480b52ae224c48e088e50dbe1db432d96690b9d35366a787210dce02d43de4b0d8e7e1d7468a8d4f161a2f3c2028d4f0eba350449888bf1a9a2f3c2e981912a2234da586c3d708020ffc6078b0d16f936e6bf184169a9f34543ae873f07ca353c3c4892b23fe36e296ac93d0f9e54f26dcd2e51ba9353e9778d149a9b06445e64d478d761af46214d419a2a1cfc3c44d3987ca46aa697d7ab120934563ae87591a2a378c6978c0d0bb217546eb8d9f32b2372a697c75d0eb234546f18b7b1a47080ccd44d158eb21d745bd875f1b72176c60685d31b9665846eb4cd387ce4b525e7c1911a950ab615684bc967763a45e78d231a9a1f14669943d167635040d3818d0bda080c86e4cd3b33634bc6a3874f1a46353435c87c51a72353cc748bcf07d6489449f894511ca220468a879b0eb2334c904876d335210542d2865b03fa0c5c30787090a4e1b2cc204d159a72353c6918d4d333634bcc748bcf0b963454c9c8d40b357495cb1f956c9a73348c6a68d410f82174c69c999b1a5e63a45e78b3b034e063488685e70b4e442a691cd41333634bc6918d390b8a22f4ccd8d2f31d266045e74d239a82666c69785c5127a348acd4c3eb334f4e7491259a58eb638b2ccdd99b31d22f3c18987c31a9a353c6a0947d127a4b2cbea8b3ab3373504ccd98e9179e664459d4d23b1d22f3c2e885d31a4652246a759a38a4e1362cd0c1a72219666eccd8d4d31d22f3c2e38d41167634540c6999f8d62127c2e087d3126a1e2ab99c4952e65666e2e48b3b31d22f3c6a09991834e6612cbdc49f288d63a66a085d931d2128469158e98baa34e42ed85d91a9e63a4691596d8d6a029c91659678a72521acacc4a131d31b4ca2358bf8d721e6ac20cd152f663502c1dc93d30631f3cab9582d86661d4c48642f5a3fe1ea210dc27104360bd412b57a3913a13c2bb7c3eb167d59de04180caac6b0b24bc5547781f65dbc36e80dca373123c020804d01f6236288ed19720a6156c8c74f21a8421974a3b4e2d8e8e216447295d3305a1f2a31bc49f0d6a029c25d84792acd132e68184cb1a121d047168ce10d621e1c49888e50ede1db42418937110204a467b8f21146a) (q (ReplayFast.packedGroup 6 0x43245ac4ac38b5a35049d78ac3126135063ac82ad0e4a1c8cbbd8da71a822354561c8e5158535fe18b867b0d5e31d41929895198d35069d18dde979f1cfc2d68119158f4ebc418d64f12611f5ec7492de8c7f064408c82ad0b5a1d643948ac31242246c492936911e64b2c3e7888125be18fc563941f016a377c4188cc72f8e0f846f286d90fae54ea563d3af1aa12b0e08c97aa9063176449798b11b4d18fe9d78d8082330ab43af873f0b5a20c431f8bcf02320dc4a5a849f275e24ac4688da517ee18fc5e7873f0ebe16b4156883102320dc435593af126652d456187750c221ca46a081892fb92b0e2d68bcf0e7e1d7c15688310c7e04641b894b50cb63634aa593e91b5d1f363e380a30f990466332865d0cc60d3c6bf8ac7158636fc21b85330d561e3cc208933126253bc44b88b324fa5ddcab385630abe0464077816f27a518fe2d6865d055a3774a398bcf06e220c432d82ad0b5a18fcaa594ab1b8d18fea398831179e0dc4156863f1b3951ce156875f1b692f3e2d6865d0cb60ab43af8bcf1b6a377436c9472979f1aec2d6865d0cb60ab43ae875f0e422f3c6df86d90ca65a14293870b28ea36342529416a8eb12842d682ad0ebe2f3c41893af12562344c2a8daf0baa2fdc6d2c5c1031a2d9268ac6a509b52f3e2d688310cba0ab4a3a86dd0db21b7c6d28cc50d564ebc5e7892b050a0a344688c731a2a2ceaa3ac65b055a51ce05a9668a82f59ac9dd515ba31e188c8ad53bb8e4a1c8c35384df2e3e0afc9324d41894235048f6c38d1a653506c2e892f18ba4a546564c979fe617cc80b4831855a1d642d6865d1bca1b6432d875f1b8202d4b348d810e4235048f68da70eba20c4b428c96a3db552c6e985a728e9458e07d82fd322535062d682ad0eb21d743af872110625a142d6875f055a1d646e085271b0210dc2f491e0992f16b432e865b086e12c415687590c7e2e0c6f2870f0db21c1c35e8c7530863502418c65d1bca1b64bc641df83be5d8231fc5ad0d564ebc49988972eda142421b82ad0eb202d4258875d0ebe1c9c2e791e12d0a60f4226844f23da01dc03d93bb09d2183c80c81e783ce08421b8c2ad06e61d7c6b38371032234621b9c5ad0ebe1cfc1b986ab106218fc5eb85e10bc635746a988751abd18fe41883710c7e06445e2463f86e6325c2d686ab0dc21cfc2f085e327ce18fc6aa4f9d855a02d264bc3711f3920c61b88831192e3e760c88d10992f20c41b983710b5a4ebc49588d1274649542eb8d0a90631d7c6af875f06e234340cb883112562344ccd48318b5a4ebc1b945dd8b861c74a2f437386e21d643af8d650322345a1b8c2ad0eb21d7c1b88d811aca35dc2e98d6f0bb6175c5ee8d593302505c9d143718bba0ab41b88bdf0e7e553c5a7437186e20ab42ee875f1ace16b439f872507fe325c9d78d9112561b6462288d128ae35e21b8c75f055a17746b394730eb2525c62288311ae2543c5a785cf06e655c4c018931126e47147ce88b311020dc48939163036a0abc20c550f8bba0ab45ef82ad0bba525c6228b4f0ebe0ab42ee8d6729ae55c2418c2ad0bba1d7c4188d5b1af20ab43af8d670b5a1aac39f93e69063525c6228d670bbe35e45ef9847169d17762d686ab0e7e1b84cd6950f10624ebc31f93e712562344a98818d168217745a2550fb35a16b49d7893111ca61fca8759ad8b5a1d7ccd659af8bb62f5aa39c2ad0b5a1d7ca398d67335b4ebc49588d1335a2f5c2f185e11aa63574c2a8d5eb35b357cccd818d1685666e2df85c10a7212846ae85dd1aa551ce1f19472aa1f174c6b45473855a20c46bc947317bd0dce39485ad055a525c62293af1266210435587590ebe24bc1e183bd192e0a0c1b985cf169e0c6405a907b221a06cc15a54738a660ab41eb9497188a16b4355873f28e635c4a8789312ae1543e3ba85ad0c221cfc45f950f0702243aa39c5df27ce356a418c5ad0d561cfc39086e1275e24c4a3985db17b22f6c2ee93e717a90a4e44b93690d56184421b849b2fd64b7cab684bd042a51643328087045620c414949078cba241acc5c3f3175d52ae2d39467886e1e3ca3394aa95db197457656dd87ca5b743b658e9a6c21e3abd3c6cb31bd507e9d785ac9b7b0adc07682b2855b5e9c15685ad0eb21cfc6de83e52c8248942d3893f11ca5084a0f85d51b9d507e1f29225127e23944a28881283e1b64cc55443a88648ea6ded623283e16b43ac875f128a2204c74865b0cba36f436c87a333330c5ccbcc3e5082963a649f88e52f571cfc3b6563d8236350aa3cc8d128f1507ebd3941f0b5a1d643af873f0e420f94912893f127a218c47292cb0eda508432d8dbd26e209141c2871d1aca4f646d9541faf4e0ab43ac873f07ca59042d3941f327617546b7541f8baa371297fc6af25290ab6bd397ab0b5a1d6439282ad0a66507cb118941127a251442092cb110254c492b85bd03121a2c24c985d2c7a2e645ee86bb25ee2ba45d783e925fd58f615697ab2c4624f49659531127e4e8c45f97a70eb206345ab85d13331507e15697a702365eac3ac8bd128fa24f49659531031a2cf2156d7a70b5a1d6439f9623127e2394156941f1bb50ab63ac97a731d2588c60383eb128a220449f88e512824da4bd587770b5a184439f87210db265e46e285d11b361db432d91871976662c6bb86ad086e) (ReplayFast.packedGroup 6 0x651a243c48708d14b5e32d931698fb0f7c29c81930b8631f4c4052a78c221aac96b93ae8f1b1e341d2528d8c32185c33952698d62626a1b1c3630b01488e3a497c4a2c721a495887172445456e1ee94c2a1c31ab4a4d47ab8fa6250c3d550b98cb21954213979aa01b0254af3825704e60dda7ffc27b04793e761a482a307853b56b8f80b69aff24f43e789009113127c4444d7da91a489a6bac4a71a99108e35b967925ee504c21187292ce532a604a837d06f209e4a624b0da172071c8064abd9ffe071c856493b91a247fc2e08681256122262e0956323f1207e8ff88d10a72624c3d348138d9e4a9a3afc4a10b811d760a796bf2b291d6635895128b5f0f14c2e83431026502c915985e8b5b0234017458ba94217021b9c3f525610dc638e871532490db604a803f007a0dea10dc09500de00fc01e806d3019046604a837706da0df204ac73f0b5a086c04a85a7023259849d7411982321f0c08c8373012a086c2d385310b5a1d64a2a85d70b16356449283708b17046439f821b0ebe02541b986db0b4e14c43ae96690cb61dac48d89192596229c2c584510b5e194624c85bc8b5f1b6cb34953b04fe149c35d872122e21c9439186a7282e0bdcba18491005a59d4339437382320dcc3ac881f0e4204642d786e1012a086c39f8abc8b5f0dcc08c87590b5e194440fc5d71b35194610d873f012a169c2d6865d0ed64eb448d45af8bae36621b9c0950436169c08c85ad0e7e194440f94670b5e23943b5865b06e61f0c76a45af8e7e16b432886ab0b5d194608c86db0e7e16b404a821b0b4e139c29886110ca21d643908fa3180e32a46a1840111110dc63ac83711af92496367893a911319443ac9811012a086c29885a70b0a16b439f8721180e366c65d93b32a221b5c46288a71276219c48c8ddb071622243b8437382320dcc6ba421b8232174c10d436985320f14934421b86d2194410d85ad275e24dc4408bf9313a2d9a1b4c21b0b5a4ebc49588d102320da436d8d7f012a1cfc39294570bae2c346c88c488ca3176c08c43698e4204646bf82df0bb6101c7d1421b9f3a1d6404a8da51afe0b7c08c85ad0eba1d7c39083e106d2100c36d8bff124a196c32e8dcf2bee4dc4b4295e721c2456c138821b251a00b4012802902ca1944b70832f22c65b4408292ffa00e42cc0e391228ca31c849b881192bee1b6c39287230d7a0f1416d87070ca213e426984aea1c30c5c18c87090d7a318a492c759023202546d28d7f07c20da42018bff0e7e16b436d876d124224949b4888125be35bcbf7841b04062db26bfc095023216b43ac873f0e423e7497f930121c2175c6bf8c9aa603174c08c52ff8232174c3908759023202547ce90e125ba16b439f81910bae34746bfcb0d1afd3e767ce8094a4fb06445e550e199664b746d2c1911a7535fe65792dd032234d2698c6db260132962ee986e90ff197498b45dd87ba0ce46554095812a1d7c2ee8d2b0bba21fc2d686ab02321d7c3c5893110c6176c6524cab870e070420b4ca597e2174c1ee8da9179f0ce40ab83868bbb1cfc43f85ad0d562f3c3af8119012a32942ed8cab0f1624ac46885dd1262218c3ba86110ba60f6419c983717de0e1c2c387e28bbb12841ee81970bb932ae37385d30f8634a49f58d0d2cd254ec32d83250eda35fc6184ca5812a1d7c2d6811910fe2f3c65286ab0e7e174c43a8d28994b128435587750c221e2c499892b283623442e985db194a2e9464cc539032e170a5e7cbcf02321d7c2eb8d84979f2f3c08c875f0bae176c5f04bcf90fe1cfc64c853924922f3a64cc09502321d7c64c85d31a5132662d6887f0d561cfc0cb83dd0672517a5e7c09502321d7c2eb8d1a83b7076c2e1487f8eb21d7c08c80950bb634c443f8bf495db1c742e1487f853a2d8a40fc4590d9e2bb23eac0c902ae5fc2156d40525da4c3204ac2ad012a16b435581190ebe1cfc39085d30f864b742eb8ca7194a21d464c41db91b620840ed41d98f6e454a04ac2ad023216b43af87290e42176c2e987c322e2175c04a8b5d17e236a46c2989d03b2207c43f409587ae0b7c35587750c222f3c56f8b5b16a21f540ab80c915ee0254bf84bcfa75e24ac49b88d1110262745f0985517dd0ab63ac875f179e0ab46554bcfa1c20462156c1190ebe1d641f08b631b66176c2e98bf51b5a66742eb8203031a572c0ea8d8b29b64d6208cc1190ebe0ab43ac8bcf1b8135fea15940495871b64b3a463f8c224bfa17cc6bd2a6d046631f82f902320ab42d693af126624c4495936911ca234496f92851af235c49d185d11ab518fe3ac82ad0e7e16b408c82f91b02585c96f4095878a025217cc119055a16b43ac873f05f2377c355863f055a2b0c352869d0d7610bc29380b5282e1c326a0c6ab0c7f57149d742f99afe350431f8119055a16b417c93af0b8a24ac48d88d1250a54c42e88c01031a2dba17ccd7f1a8214742998ac30d4a1a7435d863f02320ab43ac87250e4602d438685d11ba6169c9428919114e162c228850705f251da6bfcac30b5a1cfc58682ad0eb218fc60a869d0d7616b429380b50e1a36946bf94411091369635d85270d3a1d6415680b50e1a4f1435282831b4a235c9d14da58a4e1aec08c82ad0b5a18443ac873f26d2629c3138cc7085e0ca49dd4d418c7e0ab42d687591b4e2fb49d7892b11a2))) (q (ReplayFast.packedGroup 6 0x92e6f08eaf03c60d3c7808cc5158a0c8c12586170c32143ca238ac91dd602d474181b104063b846fc8bf70b8e5caa287c65b30790c8e30c8b81182606346ee424b869e3abc6f08a1703c63c041ea8307198a0d3c56482a90d421a4475e8ee71d565aa412582d72e56577c258851b09ce3b6c07a850f11520c8a780cac503120d3c7578de10d421ce41e183d0998b0ffc1e84c81807a187430d8093023e00ba562c34f1d5e37845648ed91cc60eb41e847f3b1ae611457541e58d321a841868ea51e01078e50b81e31d5e308430b8cc30c3233120f1cac5142e3abc663861719861aac3a486190c3a097c6f08ac905520f1458c8c8106663b6475e8eab081e0eb41328e6303c6392cb5c8e8303ca386407396bb0fe60c8ab5cc1af1485078e0f188cf1d0606bc71755ab95923baa757cde115925ae2752c6190c3a395613a825a9bc32b247694c739c9239543208e4c942f0b7c50b8ac588122b2476c4a1795921a8439c86170c3256ac50b83c11d4a093c6f08b81158a5b2c164985d1bca341c3a486ab0666398c6fc81b314852b1650b95ab0e721a841e096f11d4a093c30c86171bc22b246398ac51a0e0f1c30c8617049e37846f287491b2231ca562c2291d39285e30c861d05be097c50b8eaf075a3ab250bc2df1592186450b824f158a5f12ad5c2df159218647528a17049e2b14ad597c5b336103c76c55ab85be2b2435087390786103c75e87390d420f0c56482e503f23862752c6190c3a0b7c12f8ac91d550fb636883ed2ff92b265648ea52b765d8a752c3912b562b2402087370c2e186cad68ea531620e5c03d80650892171c9915777871a2cfa782cf051d195dce273928eab83570424184811e255706ae08f1eadaf11dc23a8f1ead43185c30d96a09d673c5c3208eb29e0b39ec3208e969d93186430e968095933c1456495ab0d321cdc34887252dae02d4b5b857f0af205f43008ec8adaf3c1456495ab0d321cdc34887250e125b440be857f1e465ade30b86192f8a36ea782d5ab1d493b26b68870a9d4b061434c86912da23a943844ac9ab561a643488f2f15920614b688ea58c0e1c2a564cea515913ae6ccd892e9d4b56ac77b95ab04e63ae413e8ec904f23a947828f1f1e5e1a6435086192d6e5b5ccce8e3d0ab63174c9282af2eee32b2b6bc7370e4a15fc2bc83670f260f52b5bc6990d2256ac13e870b04f23c7c7978f050e6e1a8439282d72d6e15fc2bc9723004656fab5bd5ab2d6e667471e56b7ad965ada564d6d72b562b2478f8f2f1e0a1cdc3928e3d0afe5ade2ad97731b812b26ad58f2f0e72185c30e87252d9608f4b5b95bc942f2b241278a16b33b0d9cb4d599b833e068495d5955861e103aca3c1f1078164961278dbeb2370f8c5d852b78d421ce430e861b142a285c1ec8c91256e0f0ac89c49731b538ae71598e9836a06c4714546185025182c6dc27f25195fc630b86192fe231c2c61c6170c3a593ac5dc7cf275d62c634c86170c3601f413e87a30891628e30b86190502628ac53c6170c3231c4bba8c72aee7185c30c80b52ee5628e2488672aee736ecbba8dbe9e473c8c7204cc58d5e331cbb98cc4b1374e044ff5773aee61e2ac4acdef1cfa0abc73c539f9c8638440e38e5a9cbf397472f82af1bd938ae9cf8e2ab12701bc035832eb1034a5ca02585f80ee01d49465859816a3702c23cebd1d3a0abc6fc5841885e15fac1ec6990d221c24306870a899f133c224544d8d221a64384870b0e6e185c30d8725016a1e8ca26580d8ade5d82bfdc65b0d221a64384870b0e6e185c30c861b0e4a1e8c29586010c0e02d422485792f895fc632e8c72a89b1804303944d1b754c5639b86170c361c9498a96c9030a05f42bf857d2f8f171c22457c58cba36fabd5d38d275d5e366f1822918e95dde704970d061d5d862479762ade3185c30e82c52c9f09dc11e56178016580aae5c1252de1571636f95c4ab03630c4cc5461892a4a32a23cb7d0cba2e02a05c6970d3a1c22987d40b12793dde3a099169a5f443c88a82af1eed29368cc8a4d23b52946c6d83bc949b10448a94a4791e6227a17ac2f51231290eac0878694771b74029804d094a4c3a371c6e10ec6628a0d6c5f10be6179c2f7806500a6013403485a5035a28ec2e885d71486291c52885391a5e2cec37185070d2a16ec94e9487149906b60d689ab0bb617545288a4332b2291a64bc4a1288d06b62f785e728c217cc029801d003601342d281bf2b96325c0e081ad1fc1572e0e3914309d24522a30c053009a013c86090c309d23f3a697c01d0036013402785d90bae26ac0d68a4714a24ee436695cb256234bc49f88bf28c1572e0e481c5211d13d636e869509ea1c1aae2c6bd064a4ce438680c132a94ca61429328ab330f949bd55958d6655ee1f495992a7d55e604a82312c35558e3a59916aa6f1d34c5d95789f4310dc7d0550f8606480aa77c0b9017e1af4b8f435d86ba1c42a4dc10102125812a45c0a72916240a179d3192ff60bca9aed35d102552368e490650ab64742a3ac3df2c510bc609d81b685d70bc434182eaa8e70fcca33c6d522c5515e1c891aa924f1a0c49354418ef214cc3a9957aa83f1d4cabc541b83124b1a90fc3f50316487aa0bc7cf29d94f8e250985527c613c2a05d2cb0ebd4f4e06b942d29e14eee29c9858a75b2164c8d53018cd2) (q (ReplayFast.packedGroup 6 0x123422484b10e6e1c94bb1857d00820144c4a8e1f01fa320417e8e6f1d82021413680ab2fe21f9c46798472645625607580330c321874ba987e704b6611e130827325b20d32732cde10c3211be27c928e86d73c7476d8f151bc2185c30d86911d3e1a7c2708449090a11bc2268551267e05c473285b11196611c0798e0700663c34025930504d63b841b58ea2b08f378430b861b0d221a7c270844909223c9a732cedb1e2a378430b861b0d223a7c34f84e108921214248846f00fa01ec99f8e651dc2186430e836b04b63a6aaf6cdf106d637e2732c5852bda185c30e8e6500663a8411f836f1bf557b6af696ae9ccb16140b880f3260a20a4c238f0d312a3994ae18ee0b12b03cc0fe820b037e183c3e1923109ce1792c23cf0d0b0a16242628e52b08b16142c48e4f03ea05ca74fcedb1bc2133c74f93a181e63c5274fd8451e4e629c30b8de10e6e1c94c4a857d2d0a1cac7868e9f1ce216b42d193a131753a7e30b8de10e6e1c94c4a857d2d0a3c342678f15314e4cfc2588edb2dda611cc2295c131623a7c2c2882b1c4207d40b1482b838620aa74fcedb1bc2133cc2295c1312a5bb4c5386170d321a4430e98bb0baa1744aef8e210e16568c74f58bb8c2e18645b5865d16d162c672993a1269d629e6f09895308a133c76d98a7315339c40d78e38b14f1a643488ef32c6a1c2ac4acee107223b841b38ef29d3b013c74e58479bc2010439b86170c361c9403d807900ca01ccbb18449264615f40a294151dc14d0e23f8511268616c2c22cde109224a341408ee0b07b070c0ce57fd83825e32bfdc0f101d637d2bf8d7f10fb24d240558e06adaf5b5c78584831e1d5fc60b881691ca15e162c487de9d63012c0248eb0a6a74e847864f218e863c8296cc1711db93a8601b80331be13a7e0228edb1bc218640e1935304160b7c411882926a21454273928f25b24c1401b8ea1033a3a7a96cc26125b23a6a9a9c1c326a65e12b77c0f32ddd20ae274882aadeb3c7cb7a8f0e83cf03e40f357c782362cd2be2c115039e4d7abc6c11526bd5c4639b8739025e58d47425275850249d2b54c36f2d515aee30b861b09225f1cba156b7890a5f1cb4255ab8d321a44ad5568b8d321a4438355af8d221a6438395abb1b61c32aaec11b12d1545628e928ea89b059cc5453a19e3a1624729533f8e6e185c30d8725089a1124247857ca58703fcbb452b781fe060c1084f078d561d243c247ed81d2030430c928f2526139c288859f11420c343f64f038bf23c62267c6170c3612342674d418e923502780c1752ab93b9e30b861b011a1354961973e8b5b013c09285ac9db73b6c2f685f91e513b6e74985eb1d313b663068f289d7b5d8c03d814c9bc337847814eb98e561cdc02780530b453abe08a81589d570134a8a4ea5b33a1e7274ec11d2575392ec3c926489a31344bcf4c81809a320270bc6ff1dd5121e30c861b090d37862f58f068b5b187430d803b0b590bf613882fd25b13316136834c95930bfcb884ac58092099c3ec4a17811602da4ebc31511520c42295c0e501e2385a287c1c71c210c3656281e58382070c70741e383c63a94454852a83c7078c1eb86990d420c340f2991b062a143c564873907c6092c4eb83c32b96392c1c18eaa8a1f1a6435084cb809a014418a41e5899607947578ac907a23b4a265c30d03c60f5c95b81e51d5e1a8439c83bb06464e041ea430d87c2078a0f2c1e307c207940f183d7256e646a0f2c1e307ae1a64350861903ca498c18683253185079656481e307ae1a6435081e5064a0c34752850e83cb2b2439c872506f60ddc75781e307ae1a6435081e500a222a41888c8107860f4a0f2cac90e721c941bd83771d5e078c1eb86990d420c3418a804d03c9092e1f183d917a50796640891107a5078ead581e31bc20c5c7578a171592185c0f2824b1db210541ff83ad10f2398c3e78ac92de23a7405a86170e020c9477397f12d6e331426592272f193316b788ac90e72185c30c872506f60524344981f1c963a0c0e08c130cba303a454c6190c3a09c412d43239d72014434c86a107fe4cfc75c424b862e330cbd58cc683cb285c0f281f3871a32420f2cde103c63abc19283d283c73abc6f08ac90d321cdc35087390c3a186c0f193c90496331419181e51152102c75e830f03da034c0f98eeb1cc600bc09780b507a2051c69998cb16c93af65648ea51dcd22a66f081e306461a8434c8ac9049622a430b861d09960f147738ea51ffe0c3cb868ac9308e629a75cc7391d7133161b68a328647196c34c8691064522a6757824b1a12078c6f08ac9115233141d68ed8998b0f1463a8b8315921a6435087390c2e186430e8725125e30541018cc506f6498c11e830f00ea01e4b868211274133161b78689198a5c34c4a80f92ed1331634c86a10c321874187825b00ea01e41088e63158b39140e68e1291531a8434c81e327923abc1258d0915921ce43928de1159a22a41bd869107a60b5c6a8968b17062b246ef81931cc522a6350869927921cdc39c86190c3a186c931836f061e0c3420580d303e607b4ad7452b9592143e34c86911dce0c8e38597fb0a565132125c6190c3a1a8434c81e304960c3c12d807900ea3784757834f1e023314562833304221a8434c81e3061e09147578ac90c2e386474183850386218460a98bb181d) (ReplayFast.packedGroup 6 0x3b6cb778de1000a15ac7868eef1bc20014bb085510ad611cc7518e531d6e098ca26419b8ad63c52058cde1000a60342b58e3880673784002856b301a3b6cb4a80332c6a3784002856b1de500ce6f080050ad66034c548eda800b378405896bb000a00cc133865f1d92164c7648e9b2de23ab2019c0050cbe00ccb4983651ded012e07d8ac880673b2474d40058cbe378405896a12b823b6c30b861b000a3c4c01985732daa05f470295e31cde066cb6f8e50806700141b58f0b0cbe027476d8de101625a8478980f31e3e570430b861b2dda38d401a834d0fb21f9c3fc80330aa2113425884d508c23812019c0051c6a3b6cb76865f06d602746f080b12d423c4c07995c11c3639bc0198ee71c0900ce0028edb1bc202c4b5095c12dda38d478980f30cbe0dac04e80350fb21fe478f8f0b069a209c0da95052c06082c728810d037e5092002c65f1bc202c4b5095c106d6027476d81710c2e186c00284b1089a11242a8857300f611bc02580330fba1f7c41385850fde37a471384c531d2082c0df96628fdf02740b8855100661f643fc87df00f6386c2c2817111161fbc0da8e010b1213146f547ef8aa21a6434887ee9117154434c86911bda63a43f7c1430e160d3c98a404b81623784b5095c10cbe0dac30d8617000a12c422685510ae611bc025844900f601dc04e8edb02e23b9cb9580b90046020444580351c361f743ef8e6b1c221fbc2c285892e26390c0df815e911738c47148e0d09d260f4441c7f50b5b22ac28b404b813a3b6c0b88de12d42012c71980350fbd11be6f096a11db65bbcb9596d8800b378405896a11db638540588de12d42570432f85ad06d6001404e8edb02e2222c530803311061f6402f934911561174b508e030ae605f428c846e9c0714647194a8581f65e3a441c09d1db605c4019805f1156220a530cde12d42185c30d96d509aa38cc71884e92e563832445c0b11bc25a84ae0865f06d6027476d81710c2e186c01a87d900be4d243fc88ab08c2220c26a844d0aa21f7c28c804a91073784b5085191c05118632f8edb1bc206d4055800b2c0604f42a8834f2d925d8a002c09d1db605c46f096a10082185c30d80050aa25d8c226806900f61354b6c80330fb2017c9a488ab0a223c24701845d08de39b40da80ab2ea6222c70e85892b96393a22ec1b12e6900ce01a8037006657b46f4409d9d923ac2002cedb02e23784b50861708c2387c0258511114a00142f58f10800b220c1a6800508ba197454285c714c1012e2c28edb02e23784b5080410d3e1a8430b861b1e12012c2c48e4f02ee13147368e1b1c665b5474e98450139386e0d78e1a9c3f3784b508edb1c2b0384b7796d901165cfa230c1710b62231c4358e1501e603c4b778f091d7e118417e8eb29c2b16c446593432e063c221b5cde106d602c22d6cedb02e2378405896a10c2e186430d8f1701e616b4947848525265a1427384490b0a154425893428b5b3b6c6f080b12d423c5c07981712b82185c30d8f0f009616b470480331c2a1f6402f87dd269222ac413820b037e387cbb1844d00ee12c405597530a22020471184e701b1387e76d81711bc202c4b5085ad1c12385478b80f32b823c3c02580330fba209c10581bf0fb21fe432f85510ae61f7c71e85852dea580c0bb810d02bd16b6787804b1db6378405896a11e2e03cc0b895c10c2e186cb6a84d51c7a113401a85510fbe1f64b7a87f90b5a580473a4e1b82225baa70acedb1bc206d40d88e3d1cea15cc08f8ebc8cbf02c42f58eea88df38ccaf18e6c86d7185c30d96b6816302c439b87251bc20dac24697630afa3b6c23781b11ce23bccb908ee088df3a7c70340b186d602c437f8f2881630dac74f86190c3a11bc03a810904b602c2237cedb1c3e05c430b861b1bc20dac246844909621cdc39297630afa3a7c30c861d0cbe5fec72f825b04c2381c762846f2d5a4a4cb6b96af1cba320470a446f9db63a7c1b586170c36378424684491c3e1c9472f8e070c32498c750861d04b6098403c825f0cbe5fec0b884b10e6e5d8c2be8041023a3a740ae808101a602ac70d846e9cbf197c74f80b19c0e164c76d8e9f2ff6387c0b886170c3637841b5848d089212c439b87252ec615f402086190c3a00cc75a96ad25265b5c75887d901624d2415480ab2ea602040428e652576051c08f82411cbd39960268e208cbf387c74f86170c3222a4732804f00a63ae44c6898b130231ccb7a85890cbe3b047004e65915237841b5848d2ec6185c30d84491d3e01047328e071d8322a476d8e1f02e2185c30d8de106d6123422484b10e6e1c94bb1857d0c3200cc0758eb52d5a4a4cb6b8eb10fb24d240559753010a38846408e709d6b3b6c075803302e237840208e9d010202ac9a48f271d6e120c562446f88de4d6a732c7370c2e18741308e9b264608fa72ec0330c2e02c43ee82a9055e1f9c94197351cb9386e30b861b091a112430c804b008a545470d4e158066185c3ee80b10fce0aa4157975325063852237cde10c3211bcb6b4e1f9c3e3784c518edc9c3f1cdc3928de106d61234bb1857d0c2e186c22484b11d3e381476d80eb1c3e4d2473280331e3e3b04b6b8eb51de22b1270fc0ab2ea6021470f8c811cdd3bc6b6692d906ce3bc2760c36b1d3e381473296d71e3e3c2c0258edb01d600cc30b861b1bc2)))) (q (q (ReplayFast.packedGroup 6 0x4c00b806f00e21ec423783150622096cb5586fb0e02643c32984ff0bc20692244c401053e4e04c6a41e587920792243c6e700da01ac037807126624984237831488fb1aac35989f488df0054cbb4461951e117e210812888bb2a3c0c88a4e8843086c1c68343149d0e0e01d803f03ea2aec4cc8229014e3dea1b5c61111fa20f49e3434d9a9e4a1217ec4372431094601e80410b6615ea109c3df033107d63aa853683cb0a5436396e683334b54958413f80a20134352869b0629044604a86b70cde652a062c485084102c60cf834b125d02761f583dd1921022e074880c80b71df43c083d080b30afca484055812a2c6c39f805500b62cf43ab875516662ce43088059166a175456c8b373272022c59794210eda1b142938b3b0cb61f14b2340598eee14c402c405b80aa016c59c875b16664bbc59b408b92361ddc299982c80b7025458d873f0e425dd49d78b3b1262218c472876d0cb64dc402bc2452b31015659f873f0e42174c3e191710db62cdc2eb8b3507ae2cc402d8b3900aa2ccc1898b3d27d25eacbf78b2e80ab2ce404a87250e461544a2a8761165e015435c80572571017676a953a80b7025458d875b16664e8c2d3934111a901662d398ce80af54ec76a956a80ab1d5c59987551672172c59b8b2f28aa495c59a87d30ba2174c4a18b3124762cfa021c03300aa39140218005085e1a7c348813f1c9e03a4707972b09b6181472c405580aa03840218057000a10bc34f869109b65cac78a80e91c41015e2f68055808600cc02d80330116396c08a805d0066396c02186170c3a015c70980e7011239f4ad187031cf222a402a84f90161015600280331d1a107c74b805500b200e473d8f05042600443e48891106e11f40628250811700cc021809d01163a3a04ec043006603a407a8e131cfa015c640971081175e1c749405d8066010c01195bf1d25016e74780e901ea384c73e8a171d09015e01d861d0c363aaa021c0430066015c02d86090bf63a4a02dc0ef00663a3c3058f1880af010c07780330e561cdc02b85a30ba202c40454057808600cc02e809d00b6044402b8e45027f180c72941119d22180c78e405b800a10bc34f869109c6180c3008e9880af03b4071803300ae016c00286170c3203847098e7d1d1a1c0c17e841f0b123c1422f8d6d1b9221ac21b88c70b61038630686031e51027602180ef0066022e7818e8e80bb010c07780330e561ce439886190c361c94243974108523a3c03e86990d221c1c30294c51dc1010e0198def1c161814703403380b6001407580e50066010cb6c8de70e060bf47048df300ba380420f8641011637acbc88ded022a070404e845f10165ac204ec05d1c0216242f78e04811703ac02180332db21c0c70480e51bce0bf46f9805d1c02190404e804d2b96022a04ec0050c2e186401f8ab30c4637c2045c0eb008637b40198dfb2de2010c075803301ca379c17e8df31be20014b6c87031c12188c02e8e010c82185c30c808b1bfe07140fa8c0a81170bfcb944043806603cc02196ef142e3bba021c03301ca010c3828e2480bb13ec0584043af22013401d808b257600cc17e87030c3a185cad1805501c21ce402184fd01b60b7c488809d01625a9c08680050c32390c7238e491c9a31cc109841f2c1a2cec02e88368163186430d976a813b00cc38187051e5d017600280390c2e186410986230f9206646ea4043811656fc01982fd01c23adc27e80db05fe0e0c77e403381e203cc29597fb1d7e022cadf8ec4800b3b6c058816d006a00cc6f080050ad6603499f84b12ec2154402184cf2ff65a5402e8111013a209441381e51bea3314700409d9db63784002980d0ad6010c267969500665fec058816d267e12c4bb08551041606fc04e87f903ca04fcaf48df9021a50946f5409d9db602c40b68de1000a010c26780332ff6044402e865b006a0d347648593013a1f6423b86071e210d3602180050c0e3baa02ec043069a385c02e434d8086518402e41e5a6921fe4b0b80aa80bb3784002856b1e4d010e01986990d221c342f880048067010c6f080050ad6603499f84b12ec2154476d80b11c0e03ac0888f0d00660174738411189120012019cedb1bc200142b580431c0e03ac348980d267e1a7c27087031e4e02c40b68035006612c423b81111c425d4c9a48ac51d6e3b2477041119bc200142b58691301a4cfc34f804309c21c0c7938e0701625d842a88edb0082013417e95cb1d6e5a44729405dac021fa422e40439bc2133c002856b1db64e8402196351bc2133c01980050ad6603499f84b11db607f40888e331c52079470681c3069a1fd49a888ab1046082c02e85110fda13a4718434d9db6070c6f08005301a1864c1e85152ee638c20f2cde1000a603408891b91c5d044602196351bc200cc00297610aa2603476d80410e6e1ce4088804d01164aec086812f2dfe066e0bc81bf0b2e058a088c0432c6a04046f084cf00660014bb08551091e3b6c020819b11b238640888de1000a0404020848f11b2010cb1a8e62822304440e196fe83373b6c0b68de1000a5d842a8804f00a6066c1a6810f2dfe0794287434d9bc200142b5980d267e12c476d8e4d1c1e390c239882a8087040430e86172b4637842678033000a123c02080b11da646e402188d8833737840cd80048087014c0288043009e) (q (ReplayFast.packedGroup 6 0xe5a1e7c06d007a010403785550aa60e5c82c4383b26a489a157ca870322292202fc0d903ca0a4c3a09405126e220449888e510c61acc16f803107ca1db43b799790f0a105c241817104da0c84333883511f2011c02f4293a70203640f28741007e010414982af13ea18e432d86692dba27e2157c1e50d5618449c083cf01b21d043bb819113c2202c4ef833332021e1a149d381079e03640f2877705be1adc35d82af13c61e3ca5587d7126624c44f6865b0cba218c4fc954b0dca0e0c12281910da6566414943cf84a24e044f442afa70227d20f2c3cf090e01bc03683990ec20794157825113d20f3c3e284d48ec30abc3b0938113c11d8608d80d8890f0f3c15780d92fbe11761e383cb023627821e7c2af270227f2157c0d9055e094454582a9079e292cc8e8761145d0f3e15783cf101628ba1e7c2af04a22a2c154806d00de0d3c1cc83d50e8a03643bb803d00821172157c3cf055e01bc0368487069e0e64114803f22ba00fc73047ef8276411a243c4872fbe286c36287ee890f03642438a1b078e046c51b44878d8a121c3f7c0d90e8600ec02083e50dbe5f6450e86d3256224fc4a288e5110263aa243c0952c6d0abe0fa83cf04a22a1c53182af14525f7c1e38486855f07d406c8251150e1d143bb806d007a0104037834f07320abc22eced1233a117482a42af83ea00f401d803f0082262409d8f3f208a41841578793209a1c1426c43cf879e1fbc0fa806d00de0e5c4068487101628a40f289f5131200f401d80a702763cfa406c7ef086e01bc036839700821f148d847ef83ea094406c806d007e01bc543811b147a202c5108395270227a43f6c2291cc2457231dc7ab24ad155e036806b0076010403780710aae277c5148fa112c1155e01e803f0082155c21b916520de08a409d89508aaf00f401d89f51312029c09d8f4a89131b4cbd943cf84a22a2c3a280d90eee01b401e803b008201bc244880b145e0e541e78f8b1e7e37dc22ec5570ab6633a1e7c25115161224405806f00da0e54517803d008211741e7803d0082606c25a91b70c0e470222ec25115161224405806f00da0e54517845d096a00f48b9905b0c02418222ec03d00820f3e8b9905884a3209c31d82510fde1d6c1898ab7045202544068991014e01b401d803f00de0e547bd42518fda036431d80950e7e203441386b505520c4c036806f07320f3c3c3892b248a20ac22e8251007601048d2919d1f0e180425a919e90572914a3a8a268fdb18ec04a8729104e0aa418983d5053e005400994132de60f0222ec0d932ce117231dc63b0e82209c3f694048c7720ac189880d01b22a9454d85390c76292c3d58ab5132118ee06c83130c76202c1f28a2f244a569c3e547ed906218ee41588270626036431d8aa50e82501449591ff2476601c53b85d9138918ee020803f0cb618ec18980d9101a1ddc3f6853927d62adc308874302360f945259225101624fcaa38a2e8fdb010401f865b0c76209c189880d01b22a5454d87430cba4b4c54b8a710fda202c3f48a24905700f402085450b6615fa413c313101a0364413938113fa4b4c4f299670ba227b2413d38113dd203640684210f92298a406c4210e86184406c880d0b4a16cc413892b27020c4c4f18a650d5e1e1a413ca5701b21ddc8ff88a714ba14e4981922507021f8a406c03d008215ec2e48a5d14ca659c3558a5725a21744529480b8686086a3fac2292f951fbe04a8757145d1fb606c954b08bb046c5204383a702279206cc45d01b20e0c53484218b8e4e9a1c1c45d01b2626c036806f0fda2b342108a33072a0e0a3f6c45d01b21fb42108a328fdb117406c87c915761d0cc4d87e9866662ba3e4c03f00821d6c3d845378c224d52288c2291ef9143e1f198c881b3175c06c85db136614dc3e48251138227142508539129a143c2e188db265a14423e4c5c70b9225344e289ad139e143cccf47b18d6e18f23b0c3d32fbd197e81f8f750366436206cc1bf00da01ac10880d88bbb065cccf45818d62504206cc0d90b0206fc29b97df27020f4a06cc5c901b116060df853701b2160450c85970b9228ba2cbc33907c61d04cb28c5b10c221e42ee4581837e14dc06c801500da057403783990e8e17240df803b002a004c0d183d12232080c4b28991264e42b47c396bd21c9036601e80410af606fc29b86e700d600ec00a8013003217cc944865f0b021cec2eb85f10bde036426c821b095e165cb8795350799197e00a81bf007a01042bd92890be614dc0358013012a1d5c2eb80d90b2f0f44c1c4537807a010429b857b0b2e17c496e4597807a01042c9c7210e5a16022b5c5fd0afd14de200803d008214dc394856b0e7615fa2b5c72f0bfa4b7229bc29f002a004c0d283c28a574344ac190988a2361bc4d3450f832606344d344fba082631c86d44f9a276624482044c583265ad2230d3c122a1117623084c508b9135601e804120c246c42ad91c10bce46f2267cf41207206c481444c588c2131400a80130355131623087c3098a28f403680150ba6176c0b08a811376055cb258a82898b01b403885d30b76176c0c8806d002a058401e803b1482269c2d3815720423d5c84681b312c9123e86c855b204912260c88a4a890f0644237ca4903ea292a116c26304591186230846f2aea1efc244846f853e100424386e7002a) (ReplayFast.packedGroup 6 0x1d44a9942af849e204a0fac1f50f060a44036806b007a01bc03887c507e62afc4c4845d0626174c5318a87152a16ec2d382af014e0e0c22a8a29073204ec82e42af83ea2a1c01e803b1e9204ec51494e9055d0fce3e283f300be0a4450a8a0f0e8611741898a052ca628221f9c7c50522017c036803d00de01c4243989308ba0c4c22a839908be29a452a83f30ba616ecc888a5688bf01bc03687c500be121cc49845507320c4c148804100e2117c4cc89770ba610dc2dd91ad12fd117e3e2805f090e624c22a96cb06261ae4148803b007e124c2ab845f151e28f436d83c92a5a49fa22fc7432ca60a4422f455786260a44541843708be0c4c541806d007a0104038868c89271ab43e2805f090e624c22a83130e861844036803d008201c41ed8493150610dc2ab868d8ba6289c2dd8a930276169c8364557852228ccac0977889270a3414890570d1a2a3c36b85d714d9121e30887c503ea00ec01f806f00e2121c18c87610d7211741898d890f3620ac04a86730db21c342ab89e912ee295453692bf05ae1ab436b8a8309260a0c346c7790d19155e3e2848706321d8435c879b012a1e8422e81f50fc20f242ab89e28fc31d0c24383190d721f143b0879b012a0c4c22e82910fc256041f987ef2ca6260a249c29100da293c41b85d309251fbe01e803b002a004c02083f3035644023f0c03d20f51d863b080050b96172430887c503ea1df41488013003201bc03886b91b1212bc415865b0ce61fbc36c8a69151e29fc55686a70d5a4b7c36b849b0ef20a0c3f0482b85221c247a686db13fd1d862e585c90f8a07d403780710ec21fbc33986b90db61c223f7c05f002e006403884bb8bae1b843b185d308ca59d2243c7c5090e17242e584bb0d721d8436d87e98bd21c323b0c29114d210dc54744bb8f8a01048c744878f8a01b403786b90f3602541cc918286d71abc1b5445d8b964e9a1f9c48714a90bd604a924085a72514440997885230a4448e84ba852312ec17a829110560b4a148c2f5052212ec1f986b900be0e0c3a198930fd10fce4fe82d30d7a0c5cb7397df053228bc9b68a4a85eb0a4417a89fd0d7a12ec148803b007e0fcc525829910560b5a1f9c4bb0daa0a4401e803b007e01041f9828d2bae576caee953f0e2e0cd448c893d145e4884a5c83a3156e26440c58415082e1db418e81b12d061d8217ac45d0fde1f1417a483780de01b41cc803d0082606c51e42f5879212ec17a882b862e20361f4933d2a7d0bd635c84bb0daa00ec01f82d71e9a0a0c32d82f5101a257cbd78a26901b12ec237c3352bad0bd625d829108de1d0c17a876c8fdf12ec02f989305220e0c22e89df0ea21ae43f4c7a9127e23943b694210cb627e436c883889770a4402f8a1309765f7c1e589dd0522017c50984bb0552624c1e38a0332de0a4402f8a130da6362450345538326283a25dc05f14020a44509803d0aa60c4c50487c50976419a2a9c05f14020a44509806d00d601bc038855313ba5a8c3f4831314111fa602f81f5142208a401e803f0fdd154e02f829114260f243f48a090522017c1898a12897704ec4ac447d8276449a210c3f311550a4614886b10aa6017c25d847d08421f2450486d507f221a2210c4bb08420a4402f880d14022774508822900be27743c1803b007e25641ea8f7c901b108440644bb88420a4425884bb00c3018400a801300321f2477144bb8522017c018880d128e2774508895907ca4ebc49b88811266225c05387490d626454bd584170d021b4c190831f040e12ec5bc84bc901b203448e89f4901b0fa436a82910d6220aa210c03d007e108404a880d078a4902406c421008252e414886b100be20345018a490daa0fa4415c74910d1203602094b905221ac402f93911156488c50844218aa611f421086d507ca0a44360c6b110d111f63a4874d105510861f282910aa6017c5008a090e9a1f2450893af125647fc95886d3140e283c9f485d114150a462a9805f106e11f43608291140a286c4f183e914aa1f2453186ab00be281436a803b007e242c51b829905ae0c5cb84429187ca1b0402f803f00822034355842114122a1c31c82910cb62a24972894111e64ec2406c03b00825f644068a1d25a2289a406c74d28d2203223ec83700be00fc02086c12bf611f45028a6307d221ae3a486ab127111f601f80410d8257ec23e97df078a21ac33d86750d5621cc524486b80760104bec805f10d6222c146889088fb00ec02097d908fa279496889ee91570a34a334891940e4b44507488ba8e6017c01d8041140a4e44bec91630da6281a435ca3925a2291241bc55300be20dc48e8a08906f1acc02f84212af62812415ca210f9228a2413c6b70521203602f803b008254fc9588a050da65f6450347e980be280cc8e8a008ec3196c7a28f3c852300fc02082908dcb093cacc46c18d761af44f145538aa61b0451383332a6e260a360c3e50e96017cae38333322e28022a9c74b00be154c40599171405154e3a5999689ab0ccc29b448792da04ec50d438393fa07d44fa436d807e0104360863c8527489c9b0921884a31ad498941e58e924fa206cc0472899017e06c825103ca1d04149805f06da046c51e880b0fd228821b6c05f03ca03649d7893111ca1ddc149861107061d043b783cf121e0cc4243836d25de289a243c06d00de))) (q (ReplayFast.packedGroup 6 0x111c224875b0af90b0608182c114335c7cb724a1787ca669a50ac3c12c1e1ce4509c34b13dd19f6340867d28a5284613b837687431c741d04a0f8c9a498a505c779313128261ef92b1127a48843e787890e2e485a2d7c037006a16ba503c3e52975281632d9668841b0834107807e94074c5c95e923a94031dd4299942f274526461fc899093ff1e2c94b985493fb1d34ae945af91662164c42871d06ad0c8e3618299078a617411c85af3091004e009832293f3004cccd49f58026634a4f7c0132a4927b6009961c93d3004c9ab49e78026492a4f2c0132929278e009949293c3004ca8d454b8026152a3dac0130f69277e00993d093bb004c9e749cf80264b024e4c013268d271600993348957004c25549c180264b222a3c0130a8d26ee0099270805f004c017407f802601fa4d9c781034d26b60b59784934f2bd457f8afb10e62b4a4cccc95063230fa4c8c24f12ed262636d980893071dfcca0497f80261cd41a58349053254924bbc813257a1eb24b6c6110ea20ccc48647278e6e1cb4399872732d52596b7c879c92bf4dd40e981cb214925660b5858909d24d0a4a8c74b2a9d25360df99908fdf1d3c3f744c58ea213124a5c775254d2526356976c928f1d2c9f349398cf65162489c74d315d242e3a8938491f31af4b1548d98d7a52b2346c6dd0d1922ae3c094ae8117011404548918e9a4e2a125c3e50495223634d90b886e71b4c1b9488b8e8a54322b1c74f0ac521ce367932e8013059c00448398c3635d241bc0e32ced20c635b8d4690570254a604827812a52921bbc09506ed0df604a837c86f302541bc462f812a18ba405c6bb2c6112fe3a784be8fdf1efcb2947e1812a57523e4c77529d51c26bc092368e071aecab546e98e96571a346c4a52d6519ae35d97e88c4b0254bf645578eea5faa2a4c7771225138e04a961a827b1d1caa34015831a334a006c013092e09fc9a34009821e04f2003c4b500121f9c0558007001a0052059c013088a15242a392c90166138a2a9c5390b1e54ac44e88c089ff431c0e6901889df070c7e744eb8382431a249c68f0d2a141a234c7210e4e168a22fc11b1355116e0b8876e8187126c28680c309dd0f3e30792c30af50e8e92b963f25bd0deec4793b504fe147435d86dd094a63cc26d8101085e001497092f7065d0db628285010d4d0cfe1e983d507620c7604a837a852305dc0ae81630b42049a146c66d27250966009973284931fc444680cd001a116a10dc78106861c4206ac0d50dd20ffca1841f58c822fa206dc8e510c61f2c1c2865b21bd03460839768818f0b9c1729178815f3fec7fb82e3201d01c62a481a480df0e6c6dd822900de215492297f52c5101be6dd87512ba501ae199838280c3419c0da8f9a80bf49ec8914041812a0d1c1be403fa332610c7d8403d90e24cb43e989370b8619e43c5403b93ce4cccc26403181d213a406840198d761b64292866b0e0d005601c84b508f25112009c05f002a004c01d8a108027006402f801514060ce401880130d561d24a2f855312b100c600c805f002a0f64501401587c200fc00c8041002a00f44f094b91492004c9d78937110224c4472886312561d2430889490eea00c410d8331070e0e143b6876f0fc610540b582650906161c1e7831d0fbd00fe009801507b61d0410d83312f6e517201ec3e10632004c359938d0f1500ee01f804130e2005200cc80b0029004e00a880b0025005e7a881c71e65004e0fa8a4b00be284c146801305222b3400a8061156e4c8443687430aad004e0fa8291159a1f0c0fa8291159a005404a836d08d200ec02097d914fa004c035805f01b6284c00b801900de01c401e86730ec602bc7fe80c9139e17842328ac2815f07d41488acd002a02541b686bb00e201bc01e867326625f7c1eb805f142600ec02087033126137c1e284991322292c552828d0326539c1d1403d83ea005404a836d156e0a4456686bb08be2b0432e803b00825f64038801908ce005c037805f04b21b6c3848a7d002601ac06d86110962252c509834f007a00c401f97df3126478c8b4901b23de3ecc83e917d078a0aa431280c7083e13ac12480af14960cfc0d996ce88d300ec02081f5007e0c5c02f8a13063227f435d82d70d4a149c26f445d8d4a137a036d00105ca45ba00ac1f5002a28bc3a0806d106200540fa8789145d01b600a865b08d228a41488a3300be005c037865d08ba28aa00ac1f50522017c036806b00de01c41cc8015142a2b34346865b08d22afc24993af13fe24ac35e92452e16293c27f831707c25eaa346c1f505222b343a6868c8ec31d34563468d852207d456695b10ed913fe01d803f275511a601f80412ea90056037806d073213fc3a68015275e24c44729213002a00fc02087c326dd005602f806b00261f0c2e980151422175c2ed80db14f6516c4e44015807a418402091b100da005400c80710f92209c2dd8469237a156c0b0946f150113fe0fa805f007e010450984ff156e1adc41386391582196c9c444ff83ea1d1c037806d0732017c50984ff14965c2c436855791ca07d4a108ac12426117a27fc1f500be284c24989fd0d7a1b6c00b806f00e2095c8ab8ac10c321d8cb3a927f0ba613fa249c05f007e0aa418c822931264562243c3d92c31117e02f801700de117612b982a87e71e6c36383cc8707) (q (ReplayFast.packedGroup 6 0x3d740da90269bd338ac6f798e91bd206bc6f64df7894a5caa6facf59036a408a6f9d0a32266073c86d40c7818e02ba6f8c1b51f4937ae15f82cd0d4d379e20181a49bc35d6c05c4dd58d2a53926e4c1b31ee535d67dd81b51e71353e3ad960a9a8f12ac28348058d2a201268ac02f0a8e10b2636c04718d914ae1db873c81d703ac2954cd38d2e3452662c1cf219d31f6b3f968706fd21be7ed81c7210d14ae295886f1fa6074c83f4c7381e6039480143a987521cf2638d15f04d646fa138c05104e201fa637d00103923f0a636c0451f9d319e88b81c1215530b64af9011226a071c85f49a7934e30b2630c0ef01e63de24d3c9a7038607047da49a7a03e07347dc40eb90de269c0e581c91f7d038e07580e318af03bc0748f3481c73dcc0718ff081d703ac07980e51e6d313686e8ff5039a4292621c27704fa0c7261bc86711b52de60b68b78985b3edc81281c72039307615093d5061d2fa60e3908a972b1d9c931414382da4a2c0a149ad808e26b25bcc16f02ce428257ec16902e24082566c6bb2c3d2b2648488032bd12b16348869f09bd2b068c1826922bd09968ba826523092afe2cd8726957709c412b4ab7a9e200ba559c7670b452ab61c3816b0edd2a9649e818d259616fa54bcfe9219e073484b44cfa71e133a4d3d08521a2071c7ec486f90de07440e281cf1f8121be29581c303823f1a39ac1b1035e3d3a2a9d1f51f6212d48f0439f9ffa13a48c843639e7613a47d3435f9f7a13a4839400788f2001a1add8ab0e5204443e28313152e0d0c39c872f06621cd435c879b071a3e8c36d85db0ba6175c2f484070e0e1c3417b865b05f61a9c44689a705120e7c43788f306b606445b0931716b50d6e0c88b50830f0d7c39486b92db504461a18363167a2a5c39496370f8a0c4c0888b2f16662cfcc9d8b3682230d0c1b18b3d166e1ca49fd8b2f12d20d1c3978fa30db6176c2e986b92c5a0c4c2f385ed0bd20594203879d16661c1c386832706520d841ad87ef030e044459c43638686154c59f8a972a3e0d8a39dd1ff24490d8e1a18553167e2a5c198836316661ba459b4363954a0d0c39d87290b8e4ebc59c9229088a0d8a552c343241a2cba2a9c3430aa623162eb8b308aa71f0c5528343152e0d1c2a98b07080a1b9c2e98ad902ca2cd459b853902ae23142c784510eea1cbc1988aad16761d0432c8e572f41231619888c510ce0e1a556c53908b221cc2c7865b117a59a496593df165d154e1a283430aa50bce127845905e5154e16f85db0ba62cdc56c8b350192055c2a9845108b25c6c59d4aa58e5e3e8a54dc6b3050a1dd425086d7153623ec46b893326b21c54a024a9b8e321c4cb334a9786860f6454b83e50bb62cfa0fdc6cf2c5d05860b081fa952f0f641a183e315b12a5629c941930a92a4e3a99564951f270495a4a8b87924ae20d4c197035109660c0810704b12a2629c85be90cb0a5430b86c30d4d0bce06486d726320bcc432868b2f452a1e34f86990a0d0c46049809906212a0e24181710fbd23260b888c895030494bfb4a7f8e8e51c253ec7ab18f9269e4d38af894f708a49e3937d2ad929de81590d1036a3d82538d13320d206bc87e421d843a096a0a9c153277207040e38fe094db1a443cd4a658fe62f4a531c1b3036240ea52ec5390a66314a51ec3f1166d239e1c188e7243101be67b8c5d00de34ca265c6970d1e132a460c6db0e191d762de849f0b7e2cbc0c68bc4860b0c1427b86a6898b04ec26245138a4e501a0edcc6703b6298c63741db94ba30dc28981db03122bf41898c570eba172c6338c4314a6614a3aecafd0626315c09d834f14ba30dc46081db07720eb43ae906483b72bf45328c6f14ba30dc0ed8513947230b20edca6518de076c2e58c6714da315c1a78753066655f442a83910a25076e6338a6d18ae14cc0ed8c7114ca31bc52e8c370eee29c4616813b147a65d476f4a71812a0d0c1e3976494db29941898c6e94d319e438a85bc94cb319c531c1db18e22304530c3d72542489252ec1db023631c2524c65b0f9527de1a2823c93e74bac85f48c193e6076c63888c107ca0e441ea919a93e7319c57e89f30626315a4f9c8c1185a0ccc0ed8c7107ca527ca2048c195fa23040ed8c7107ca27cc4fb8a3918de29743a097e332f2105c10380f118ce59b4bf0876d14921dba52ec74503b631c41f2819912a2645cbf199790da62e5460e831725563132460c1db18e2046c61b41db8ba6318463387a50a72176c2eb81db172a29746268c6d02ae31bc25086cf08b221cc2c7865b11822274a118a1c9497037c06e802500ea095a0edcc7103b6175c62641db98e22e540ed8c6f09ce29742e98c6083b71d8c3e085d7266231342e983d70942318429c815714c230740648a4b03b529860ab853925ba30dc0cb8339070e55144304a5d989a2e54c2a874111aa239445f853902ae163c228845918da484cafb4a578e9652c252ad479115d294e46a8a4f90b255f2525c18d15f92926241826d0fbd291639e8579148310bc0024a3d8ea6634208cc119012a01e413c972706f128e63e294e892770fac178818d1276204251bc3e306661de429c8157121a2184aad4a338696067c1de4a2f92561e2a515d2831442498a514c27b05020c72513d4791255289619a8536944319a4ba34a1d8d721b6c3df87069437) (ReplayFast.packedGroup 6 0x3f2e29c803a9f9302fc9328f4b0992135c35d8fc78122136a6f8c02d0d6e08d43539229095d29066f891428b9b1ae43be8c4d016e0b242e693e101221c1479e8a4109b53f1636c87688f271e4c39a4fc18e825994ab94fbf853e661a7dcd43712613ea68a4910703623ea27dbd8a91d253ed636f8fb3864a5ffa70ed0671c3a44ba3c9c4fb0f26133a7d5c023017239127d3c3c92b393dc619a941e9e870f7cb4b4a778f5264f4a974a6394ee298c7b881af1e853db681b8f6d036643327d2ce27222d3e8634a869b0e0d13d627a991e9ec71ae49b34f6182da2de481f4edb8e4a1cdcc208004958b00142178ac49c230f841ec8b9e948b1c9439c8737148919c67b08e10839f073c80790bd039a43f20e7cedb1fc2073c7e7466f8ce219bc03f448d9ec63f9a212c48d08493e2e24698349efb02140448f3a825f583c1da82a5025e00ba7bdc6950d361c2a0e8c1cb03a2436a7bac48308fe47ca7b9c6970d3a1c2a7b3d0dd1fea074489a4f63a19a074488d4f619ec207140e090ba9ec343ec0e4908a9ebb070c0e08fc49eaf047c0174e139da6384cc784f518cb63c7a721c6c31c853d36c5a8786889b113c226807d2e0d3d2e081979f2922134a58ac4a116293d1e2c48e7a9e8b0314c1192929e8305c40b490c49c1f040c7074f3f838e401279ed8f92cf93a763598e9c9e6f1d1c78f43fd9e6e0ff45e84f398e8254821fec3fd191d3cde1fa998a9e5f1a5c1874f1fab161db278bc7430ed928963bd8a249e232f1c5e68437178914a6358975c8a4b14a4292807e9e1f047ccad42bf8a3a5decc79869d057e5ffa469c4a111a61eb2785d85d03e2525a784cae50cba2b9a782cbd303222fda256c6bd09593c0e34a869b0e193bf608d8bd09d831b7428e8ec127693bde1c68d449beb37d48514d759aea3fca778c3e9273a1ea26fccdf922413bbe5b28191167d3b9e1ef83352f524822771c6db2ffd0ae615c86f90d4d3b6e0e881d3211d37e66fc91829d8b42047ea81c72199194e36c866d0ca537ce7628df29da73b4c0e481c7201d3b4e85e81cb1f9d3b1676281c9038243f2762d08f038a42f2760d7710a0d1ba61f283330dd13afe20783c29d7b14cc99b4eb9864e0ca403f432d86560cb403f4eb7834e63f275ac3df07d22e7a759c3e732353ac636f840c94d31e2c53487889d5b4acc98e4eab8d76649a751d2cd259e1e22750d2a12c453a7e24c863e9d3b1aac0ed4e9bab223ec274bc31d07a93a36746906086074f2c18143a980b60ea41e8436386020bec32c435f86be06d41b142e785ee0c0435342e3a2f60b8c1738ff89d233a4474b81cf03a23f4274bcfe303a64242748d011217e073487f4e8f96b2046c5984e8d836a3e42713ce2720a53a167428fef213a073486a4e859d0a3f740e390889d0b070c0e08fca9cfb12949e54017835e005a73dc9090492201a73cd073036a3e9a73ad6e92bbe0c1c9714e738d12640a57ec1252b1125fe8ed90c703a640621fbcaeb02362b621a2c73912fd001e077800684bb09741a243f1833e0fda0d4c3f1035116be3bc98bc89bb1d4c2d7416782ce13724ebc69913ad05b60b68afc9cdf1ae49804c5781e6315a21ec4a708791f560df87d49cdb1ad492347b5876e1ed2001c16b000539ae3a696b88847185c2114e658ece461a521c74d1485394680c91530386443271dce3b1ca23a52731d333120502761f3809c9c375c7c70d4e6187ba5dba72fc40d01d529b63928a6c9cbb046c578405f80be461272dc7812a51386e70d92649be337c48384e59aaba267272bc2cf24d601d411e4e51835e39ca1bad065225a06bc87b418786ea061c1bc4345abce097c1a283769c9f5e2c7f54e4da29241d40da8fa89c8f03f4a164e45a2a63ec40d8910c9c8708cc31e40f581d203d47fe4e3d804e112a71ac30524050186030912e9bdf56b48d241859bde06141bc4def86f250a41be4735a72e1cd46f7903287e70fcc3ab83d087e70fcc1e84017836a005a6f6cded036206bc79f4e05a21a41ec0d98fb09b9337248168e0521ad37266e48e0503623d1a6e4cdc9207938ce41381a6961b2c348974e318d9249fc0d34e2f9f6645540da907c9c5742ac0e4918c9c531ee42954e27836a3e121fbc1a1069200ba179c3f705e538968a58fab036a41da711cadf03222b6270fc4d90d8a50f427084a7089538760d790f89c371b2416186a6861b0c349cf4def836a3da214bc6c9052e0b5a5f4cdef1c36070c5f44e1b9fbe07047e64e198f761a9a27fc4ff22190bfe17f929a9c2f385c86e90a5039e44d270bce1721fe07248484e17838a51426ffc5012a1d37ee0e1901090df3fb443781c303823f22626c2c9308513ae62684eb1fc6071c84844eb838607047e841d989d607626f7d09f1fe2073486b4c6798ce438a275c4eb221913ee6f784fa89df441c83a81af2291054e6fd815309de4ee2063d07b22a606bc88640af818e02bc6ff918a9c2b63541e94e13a146074c7f94e11a262427c0e790d69c1f023405d445d8d2e1172706c343324538268968f99036243da10ed263043a0c72702c1af036a3d8a701c6910d3e136a4fbc9f706f12adeb3c8a33156d27de4fb83749c030eb41e949d78d42275a6ffc2e922d5379e3bf812b1bce61da6fdc153211d37e620891a885970b2c9cc4def9ece40c40d88f4a9bdb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11143a0946d0a4e08d481284da87e3312c172cab9120108b6076805d292e0c8c1eb83ff2042082664e886b1b2d03b602e82e50ef208241ea80ed045a374c6848da70a720ccc1c887471da250bcc2a422d883a0e841ea8c4f07ca2474650839107fe466a076c20907aa017417280ed045a30bc6768cfd0d6627fa116c0ed0e9a53b4498892b10b223441169855124a31941998d91070632d46e683ff316e504c21183f0845b1d346288d950d6614e43428d91031262dc65140ed9d4603b46128ce5120214e451340ed9d461d34a76966d126224ac49a893714e629bc624885911ca234440c88810d660f9419986e9322a3f3434080ec8413017410482e50ef208b46e998591a12369c29c86bd0666615446a8537334a378a116c2e5045a107667d995919d508b6172822d074312841999623142e24fc49e8859259616f438a8355035e1d7a116c2e50ef2364c29c9623127e24f4a8b813c8413017417283a1041233b48078cfc841302d415481bf0e9a53b4498892b10b2218c47288d109f2615419b83332ba61f2c3b7835509064d7c09a8387071216c41f0822d119903b62e1871d0f9648241a98355090609ac09a87df041206e4076841c89f353b449888e510b21d343bc8a9d1b2a14e43e5865b0666574c29b82211a9e36821d0c05d05ca3a8c1d0996719c90e8602e82e51d460a643a694ed2cda24cc498892b112e216447291ff0d7a1f2c90487a90cb6169464d801307fe1b7c192933919ea4bdc38587a32e56034cc3285090c0218346aa880524d237e463e82d72d3613e46c142e585ca0f541d08c691bbe247429d8cba8743199c6ce8d031b8e31ac05a8db5074232f41ff8fe9072259544278d788743489c49988412a5e5f346bc83a11bb1199e33386d30fb6654461547dba476505c49e46679896565464e853b87fe0f941c8919a85cb14ec6808ddf1b36371491d8941127e251447988e511020b946bb987f0f9636cc32d93f31bae21fc6ed86d90f460c5c192841507d232ea172cddf247624fc43193c50d7a0b8465d83ff00af015c67a42e1a47624fc47292090b5216ac3e5865b093625144408941113a1b4c5518aa707d23bc420a8209062e09b43ed88dd05ca376c33386d90c221ab438588fb0a120b82172c6d308b225dc17284f08a7714ec55790211a06371c05a8db5074237649d79775126234746ee88e5197a1b6477687ca87435a241d04d1d9a0624c449b88e511021f2c68e865b1bb25dd46ee86d90f460c5c7c04d1d94924fca557c53b14f23674673874d1556327400980b107fe0c9436f8cf50f462a3c32d82552dba3662555c74d322d14ee3ba8d1d1a4235e45578aab1a06371c05a86b109361d643a683331b6a24cc4988a430a76225c42c88e5026a04ccae9822124121f2c2d4865b04d6353c6ec8623044612e425e960901421f1a16bc09f036a554c16b4d21a04234766ab8d9d19ab2ae49064a9d816a363253ac5a71d79058605e80bf2e1a008c039816094db355c0538c4a924b29d454e8ea3153d2116422952e80bb176402e491fa4a2376202ec5db206e247c814805d1a4e34f469987c51a8a4e8c46a88b3117e449c445943f027610bc22c8cd5167602547618a211a3251546a5405da05240dc48f805d124a29b4a218d1c99971d54aa987b094db247c81b902900ba2494cac87770f8a29b42e58ec3199604ec1998e3694db1ae42998d0b28aa4f64690902711a9249602e8d2932b2346a02ecd351a3e1df469585310d721f1481c85cb257250f453687031a7e169c4928b3b0db2017281cc5311a221d142d3923b127e22cc472855f0ed610bc21b865b27fe34fa81bc5db071940ceb22952ea05b1ae43e2879a9e37235442c8f7095db1b4c5764e378b4e4d1471b959f1e3540a6189891e95db064c5765027916623943aa94b29ff33144a978d5a8077064c01d4feda25e3e6c0d890f89b4b36946d64fdb8e5a15fa01dc3d90075247e2ec891e9fb306446ae458787b2161a7e5c0b51fb24a127a1c3d903263f2a692c7410ed5247e2ed891e8b0f1d042c3491f923e34947ed8dd29a4b58f47a18d3b32b234927b6c4590c2614e49ac93e31fda235c060828311e63db418a4f43ac7a064c53e8d930da62bb625087ab15da3d0a48fc91f20523a84813491f9ff2046c77b43a1a7e6377432d84592b6900f60c9837107be00f448f9297074140ae2dc8512a053351469e900f1a4d409e8108d1ea04b12a42a340b3a45251b411980b2897f10dc25f88b511154086c1d923aa03b0c5ccbf501ba5966152808d855049e4d722c3c3390b0e60da807d85520071f4c49a95729fb7369c6a88ddf1fb6236c996984e9ff31d047fc40b38d9202ca2c3d2492a72161c43083869ff70c9499c8cf52f7e5cac93188049ff34fc44094ff78eb65d1a06dc33301b53fc60c983a18742620a409c1932f6218523e4c5390f924d623c6c24f07c24cac40946158f0e24ac46881930b8216fc345871d0f1914ee30a853b121d3fbea0d985c8ef71dec2e147c98fa66532342c74d0f0e1f24495868530cd27d600983ff1a9a04fc4fa4fed89424a8cc2a4fe9802602c41ff8d4d2cf204fc4e0451581d2484428a4fdfa4864f627eec22124511dee3bd94de9fb7064c9dd4fd98cb6623a522c72b14893f4635594829f9b39ac20b4f6d848a204a6f6cded1ed9) (q (ReplayFast.packedGroup 6 0x3a8c64d86012b2a3122158c20901da0ac41698cfd196a1d340df95731262216443188e5066e55f41f0833305af0e1c3b685430edd0b4e169900f19d90b4e3e48ca305a63144359922706320a144998931108223947fc82b32f9a08846d0922914fe3632169c5390d7a53b449888e50f9661fc32d8d8d05a6356c29385c71f421c3c8e982c909c10b4ea768937110224ac46886b1309a0f841998fcc85630824cb38ea319ca2aac64d4255926a1d34a89867711590826076805d0412377c6cd825506860ac41ff892f292e068416b86df2a760c5c169923a85af31a46ef8d77017a029c16b42b184aa377c6e28d9b19761ea449f88e5056226446ed85270db25924b348dd70cb63c5a158cddf19761ea44a093691552366c6bb8a7718d20a641e2832330ba1af4c248dd7034227e411089911bb61b6493f841d10a109566cd82550fb60ffc14f8d011bbe1b4c6bb849b07ca48ec4a0893f113a218c9bd82450dbe571418a81ef31a909566808ddf1b8a366c65d87a9128a22044c88ddb04aa35dc36c99992a7509566ef93c514ee31a435e82e0841303b402e82550412371c15884f907fe525c635853b1b6a55c449888e50e9651c46e3453b87fe525c6358901068624bc49888e50b8e1d043b785a50a4e426a27ccdc7056232f47858c6b09f231ac65e8319050a36d4ab889331082542c49888e5116636d404a86bb250a222ca59969889f313e4499890089f30a1418c88412a16088491484f91bb114d629386bb09c113e63a4853b1b390ac66ce83431af213e414f83ff125e525c0c481a1300631ac05382b10b9e3ec227ccd9d1af2126c3588775197a1b5c27c8c6b2a5e0a1441e884111fa24cc389940489f332f46ce81e305320f14191985d1bb206849d7893326d223cc35e82af3092377411086d92fce49fc20ec65b05b1082602e82550a6a082420e8f0b259e54f427c441d9b0a363c1f8d53d0e9624c4472947084130824785923b127a1f3c49f88e5275e171c2588901083908261f8949706460f5c1ff82088a6b0174076825520420d0c6ab920d125647fc3d48c9d07fe24bca4b980314da0b5e1f28f9e84ab0954076805d1b3a371c16b8535197a0e448d2856b07a914d668183332a6e36d46e3878d1bba5a246ec8d1d275d0b5e6818d9d1af20b5c65e83ff0eb20f5463596550a691d666bc8759045b08b449842d78eb224dc440893110b224cc479889709361ac43a694cb055e0f846358ddd082a105c14c86bd0db20c5c16b98e52ffd0956076825500b91f6e2b583d51fd10956810825507aa312caca8c9d0b270ffc1f291c68ad70c9436f953a84ab339c3a68789322e24c464e822d91ca2924b4640ed80ba1e040768343045a1de42b5859303c6374cc2c8da715a214e42508f0b18ea1f6c663829f01620ffc49781890342170c46b88d511b623cc45f88e51102213c6c086df0d76149c41c802f1be2378c308874310fe3c5c48798df1bca196c1c082552f4a163a427cda71ba614e425085c311b6206c46a88e511ae225c05a8acf15961de404a834f32da1ad405388890c6e06ec28684bd040e10bc36f88451bca28846f186110e861db44878665067a287a422c7790d9e3db23edcda7094214e43bc86791b021f6c46b88f30c7e378c9f9865b262e5a246f247dbb0aa369a33cc84527b1164e1a185930cf2656463187db196624bc0c48831a61e588a3edc6d309421de41f492b1128224fc49e88410c7e2394965952f1b964e8c6b78dad0b7a171c297871528d91a061f4930c8cf30d0c6c98c4f0c1a18d649781891b2614e4b1285be8c1b14e4cc78ca10f4e0fa41428319128224f44a288412596220420c85bd0cf20ad40d892c68b27525cc2e83d707fe0624cc792b1127a4b2c3af998f30ba06249638d928ad708b43bc805d01da0d0c04a860d03c602d478586350942403c6328a9f1b5e1acc4808933126224ac49a889711ca234440c8681196a02c4c19892f0312170c2978715104e15ac6b885c71a9a27043b4876f043e16941b795f88ad7029cab381bb085e04c42b585928d03210414283192a5e18fca858d711fba373231ac1e3068631446ca89010a7224ac4688635125e0624333d64d309a12646a68d5a8c6b3144480893310822a74651828506323fe4a858221245236843a48d908c1b08b402e80ed06863a8c30099671892240449588d12b2a326c497818925e118065309496845b03b402e822d1bbe3c2c6cd923b128a22043008343125e0ffc14f9979062e07bc92c460198d2247465d42d98d7a612425795e7084e195a116c05d01da0d0c3c0822d03c602d416c8d9d1b8e2ac46358db512021d04499893111ca14ec65e829f01620ffcc19892f0dbe06240d082b11af235342e389c11be21dbc6ec94210b4a377410f825506de57e444642b1920224d440c893111ca24cc4798841112e1d0435980950936029c25e81bb085e04c41588dd91cda1adc31a92d71bb90ac62178ab110fe37743b7876d0b4a188c2bf82b10a8e0c5cb08453b90821acc3ba8319050a3e0ca9782b3013e35e411086bb0a4e171c91484e11d3e376216cc1e30f020a64a4b83c506460f5c6ce8dc71bb24ebc4998931126e23cc47288810d7a21fc78b84151bba196c18b86d92fa20b64160870a845b08b481083f089f3240462a441d93e2076c62088312452) (ReplayFast.packedGroup 6 0x108a069c743188e314c3698f1f32f6196c32e8c3d331a316201fd43d05da0e4c27c803f27f61ca42938703067a24bc1f280d30f5a14ee49f84bf91ca61fa01fc2ed072600fc6b48cf9055749446e1403fb212337467f80a70fa212fc155803e89f30e4c6cb8ce71b1e08a43a1813b30fe1e541ac439399e236146d8923b127e216403542ed9856312c62a8c5f0ea6169cb10923a845b017400985d9066e0954a1e82d9037e08b410684b10d8a149c381970d05da0cf41c891b321d646dc802847309d21452106c393041a319462e8c4528aa076a1c9cda119da356c62892511b190956009805d066e176416c85cb0b921e643cb833b0726095427c9959247624f496593a30a6f0e84677437f8da665641bf44f989f214dc29d80d31ad233e405880a70276053c7a7453b8b4e48ec4a0893f112e22cc47294b32412337467f849b04a114de3698cf11abe24743a380a7194e3c7c70592f70cb617a47d044f9985631544918c5e84ab0e4c27c8255041b04a43bc95b31ace33dc6d7820d014e1ad4adb922d0a1259244ad8dba84ab1284ad98c6518ba095461744f9ab6631ac6818dc71af236d415785a7027656dc24d80a70d6a158445a88b9112e217425e84df885e332a1c9c393083a108c26f84f91aaa3394053813b1f225a6c7a744f98a6613e466b850d8276295489344f9893e495c46b88d5112e22cc47282510b4e52cc9048ce889bf354c053849d87223e42211cc3b188e3094624849f0e8e095220ecce71b0a248c6c74393825236321bfcc3f2f66314a106c4a10ef2359c6d78dbf0d6a1b3c1068cad07fe1b7c7b6433daebe5c1484d42b185620f0c1eb94ba867702f405f979f189a650c013802500ee01d438786d9047619ca19bc7c500250cc605e98ff017d0bb6a3184db09524a0403b926485c3417c89081b51f1d0b663e282d3a63e07c49a542af98d6340c6bc891f1b690a3e28f86b90dba3624974870685171ad41429032845b04a46da422589f60eb49de421f816a36d2106c6b50c260a1436890328413029c6bc42078c261b4450540ed849e0f8419982ec8027176400940d3995e247462f40578e823642009c5db00ba03b4104805701a602c41ff820d1ba6369c56885390942004c1a19497125e31d40c481a10b86235c9b488f30dbe081c6c088392cd200bc32d93171bca19a410f828f1bc5081e36f8dd30a72369c25085c311b6206c46b8841112e23541a78acf15961de405386b532da222431b88450376142428682071bca59246f1861128aa1d0c24e890f067a0cec0a087f70ffa1f1c982828b044a4872009c3ff00261f6c14f87811b0208b463a83d531aa029cb2b422d99ea0c9499c97bf2e563fec402995706fd083602e80d300ae08241068343125e062411688311b2508b6069805d0412015c116820c851f088435787430c5108b61a1892f031214e458a83430c69083602b820900ba034c1ff801301da1e041068d9309420a3c63183d51fd259541168d6e851f1b4c2b58cf52d1a0c9499c97bf2b8a091432d972b100a226c1bf88f132ae227c6e7420d8a72281c1ff80130f0208341ea8c4f1fd259546ac822d87ca3e4a106c56b19ea5a3419293392f7e3564122865b2e5620149ec837f11ae291cc5640d380ae0824076805d045a034c6e98da730aa369c66384a10a721de446b88d511e622fc1068c750cf218fc6c08de30a4e59246f28459262e50fc32d93f31b81083646b88f326d2331c5688da703c60a641e2832330ba1af46f1819f03420abc6f286d924fe0a3c1069579151d0a3e35e8d812dee0a3c16c42b18a4e1a7415296052cfa54ea069d98f01a6364c65983e905a6318c15886b50d5e281c6b78dcb0a5e149cbf296490ed10b4e250985d031217043e989430f51034ecc78c97331e3fbc069422d80ae0824076822d1ba6369cc2a88d50a7234243bc874707220ccc09e94f90a6e3b7c6f298ef1bc508b602b8209045a364c1d08cfa85630a14250877929761c641c987ac841b1b6400c953b06560cb4106902a845b082402b80ed0459095609d8a74845b663c64b85390ef233ac65087a9127e24f443192cb27b23564acc824f12da149c6d196491b3d034e3068c4e80af082402e82b100ae034c1169573068624bc6ca81890942531a116c343125e06241ff94970026403c11687d3126a0b82116c5390ccd034e02e99671d460d0c497818907fe525c624890112562344978405780ba0ac41ff80b1053e082402b80d331aa0f540c481a1282659e4198822d19fa2a7c632802f1226108c6e6422da8260cc43bc8539045a61543e9893504aa0b4a116c53919da3144359868481a7017407682090562015c069822d19f9034e1ff80130f020cdc250985511ae1f4c44e89350dbe15acae28cf52d1a0c9499c97bf0cea1b3c069972b095e544c6838805005a19a4326967a866f33b4116c22d2ae50b4e4808c2e80af0174158820901da015c1ea859280af3a8c02e83ff32ce3394a76893110c6015a158c20901da0174158809505a60cdc250841d09be32d463286d7050a1acc480894b1266373442085af247e374226fd00f066d1076785805c866f3c2c6288901194636547858c51050a0c6435989331262210445988e5056a3fe404f87410a4e1aec19b92131f410cde26f84e1085e171c4458d8c85c3240462842d3b2ce))) (q (ReplayFast.packedGroup 6 0x3ab45b0428f800e3edcaf089f084c72da421b8b448093001c77940478a3e1792021cf29000f001c03485eb0bd256ba003c5e9000e17f434c86910086644c38340438d321a44afe40078bda098c3e2826318965b2c2e486910e4a1e740038c2518a6010c64095e30dee275cb704043adbe314c45480470d221c943ce96f100860124b658c472d1609fc50f830d2b42385a003c2630d22312c0038c53051e2a9ca1c86a0851f098c34887250f3a312c0038c5300860e54147834f078e069c0df8005085e3a647208f2302850a3e1478eea872b1a443928aa90f390a3e34c86910729001e003828e92235b4418e40079bd21a44392879d18a65bc461d96cb0e7224441e6831d1d9200142178f23000d2446629957f0d430e3c775428f8e4a314c39587370e721cc44ee86910e4a1e74b7896cb0d421ce448883cd078607e414749118e722aac18e428f81f65b2c35087390786244414782fe9897172cb6586990d22610c05f807700ea4a3438542638bd6098c77c4ac5ada20dda1cac7072b5601ec13f839484c717ac131461d896a1462131c61d158a314c6288eea800f001478c8e0b04c6001a50fc00500723a6450f8c4a98a309f4ae14ac5958a314230ec61d18b2171c62982c90202392c03d95ae98b31a643488c4d0e191876628869918a60b24b3495ab00f65b4430e4c538d321a443864c519db6173a625c2632e991f960028e931e2a39c47038e53096a1f92624c59f02c507de0fb966284c73a9c1318eba8d3f0014217869f0e622914c3c8de08093012476e4c47800a11e423d8f1298775bb49bb4c258d221c942e48ea4809305c474140478092011c724461d8e72185c30e8fff1d2d2de62ea805c836739c470381b31c712c5601f8210959f0b1c7954acb803a01940a64ab782020164a774ab18d72486a557c1a7101e4a1a555d5bb2b5d2aa674c8e41035e06d473b96351c152a9e0f581a695471b6c46e4a9fac922372456d91f115a5d047b94a7fa1fe44d40d88f9e94eb3c0cc8f44fd8a021b7427e97710e19166e2d0859b104d1a061e98e151f3a1a02539c095317d200e888904b036a3dfa0b3c80302cd1bde0f894be8ddb1bb437b4a6f804e2982536c6b72505298635b86bb0c5a5a7c387479f8f3e453a52ac69d0d461a5c7874a478a8e15f22d7cfad0b5e4422513cf67039607147f14a218f020ee470c4a1f9c163a640d88e76913f227c8744a19a1323d540d89084940f1e6497349f99d8a27e47f381cd212927e60e181c11f85238e471962c93e35a547494913af1265dc1a5941291fb23f44898cc5212d0a6e012801b00460a6c4f749c58d7a1b6cc2581032d492116a19884492ef00fc0d3494b957a4462492cbaf170a65445d84923a26a41ac0d790fe923f420c0e38fd6922707240e2908291fb449485a81c121dd23c606f98ff01b9237638795ff0e19233680490b5039a43ba45cc70d0e1e22d636c8672915b3dcc325991e913f447c0d88f8c91375f6425292931d81222e0d38e4490d71c847ed485d956e06840174851ac861dba427c16f05b1211689f90431fea4294a258e7b228920e61f08cac8ffb0eb41e6465f8cbe017a3fbd12321da06c47c847db87fe0a7c92c47d1b28e0eea32fc4d10cbe58d48d247c98532524232fce8d224513469e19122899311143ad857e884f132432f42e989a2031a168c2d12e3e0b0c213802e84bf0b8c8c6916d05d23ff212bc25f04ad0a3634b937884bf0a3412f479fa21606c47d7479586624f843ca47978efa0404c2196cb29dd1c4e35c877d0e251e560a8814f00e65d12263c4c730c91186697846103b51d66a24905104bd1c4e377868582062862270d60509c227141e14681854a34520f9c3e507c207ca01fc5d5007d14363c098fa82db05b428642c385860b4435342af9f320abc87b4003808e000a333d1091f5a06c48a6464da0f206bc884463588fe11cc8f4460da0e206bc8814035806a00dc81a450d96f23d840b5901e899313247a481b1205d13260da81af1ec9108e211914708f644da211c47f08f244e219bd12b066e43d220ec1010602612a1c9d12521de06bc831437f9cce3a1c0d88dfc866f06c47cb42ed9f2a43cc0d8912885b311fc3ef42b18b664bca01fc5db007d0166080805909910abe0d9906485570e4488c420da0c243b40d98f90807f004c19b803f25725c3c02e85d905b2493c155820d055d0aae19b803f2e1e4ae4927805d0bb20b6415586b90f3a1ca4c9182b105da339466d848919dd0bb6cac8cd719c6515467442b188463e6a155c337007e5c3c95c924f00ba176416c86b90f3a1ca439f992305da0ac41558f9b014e3554a218d5c855735a4155839285630dfccac85390a1a0ac21bfc393083a1b4c23e951d0f4d0bb61bf82ec8c0307840f48fa68b5f06cc83c40ed8da203b22c9c33507be5974af8456187d21a04900953e87e70fcc3cf454384425dfa29bd39b264a55ca27cc7412cc9108e66e80a718550586c01959102c108261048c6a84ab5b14702422d835e3eea01fc013062600fa069c39122c100fe009833704aa01742ec82d9045a00fc0699443067a6424672433d8a6651e448c987e81a7034ca1e902d0e7e0ac4cac853685631ddc6718d831b0e14e44ad40d3a87a29740ed861101a60dfc9fd87290a4e1c0c19e82b1184a0ccca20437f86fe) (q (ReplayFast.packedGroup 6 0xbb40a4892b126a027c4688819135a63746a241418dba1adcca18fec8227063448288d711aa236c44b881b265a4f6c69d8d171a9230e429c80a70c6e18443a1890f32da06e40dd820103fe044c0a087fb0a2d0cc63a09967242a204c5e442eda75e1e2c0ed86b51af505260a48d4504121fcc7af4149935a22143e9893505da43c47af93af096a35ea085c10b02920f54148ce1d06623fb20a4c10b052257242888149083a301c5ee8bff0c7b127c29c9626883b572431e841c8d030634612441dab361cd41b387f6829314442f287370292107405e82a51c2a1a84ab94149812a566cab98735125615a40a487d523fe48943d3931d07ae1b54c0b98d509561a5c14f868126e6192c5d647378c7a55cc39a88a30d4324ac1eb873a8a231444348ca811829144645485110c7b5cac05f807302be13aa288c741115214440c687e50e6e35ec3578c448a2308241018f788523179436e86b70eb6650c1488429ace60f54be7429180021d6c35b863d0f02572411a89ef13ca15fc1b78fec8483080c444410b8f021794b8c92c530062aec08583d5048244bc8e591cf1f3612d42144241ae3209041ea818905221444560429187aa01840b9811f32ee2c32085c5e50f025c649628abb03121b74ae499771a8e0a4408586a1182a301c5ee8bff1732127c40f88890d22162c41e8411124d1a86ae486a0984b2414553c7d3128651f2350d2eb0d412a065538d808217042c45489bb957255ca454c8a918110a4600092c52e3252fc148870f1ffe5d0417a864b0ad238ca148d7192c9e3092085d9770686600c962971905221c3c0858fff2e8219b44dd814905ea0c74a5f8a810d410a46000997706860254b8c87812c9e309461688a305220c7239bc78b125624d44688819135a1cdc10191f91af130961a194bf05ea0ddc0a496d0920b1704482849f1add14463a0921525e22e4c6018bdb0a222ef2560cc09333e2f7a55dc0010dba1adcb2487eb0eb659cc27e97412b92351a555c40d013a03ac0b98a62955357240d24aa79bbe31d4543c203031a22222adc9a70ab621ba2abc49b0d621dd42ab988b0c22302a532cbe117ce2e349288bb6948b1a744c498d4945f000435e985d0e12525a350c8a30d41289e14f981707860694cbb8311064f0c54193825a8fcb4fa43f28580943f2d3ccb38b44942b2cd4cb38b3e9413055c696838a93bb175c2e989dc94030f8c1c349f18ba64fac57049dd968261545a249d7831a2a243af85c1093e35524d6c18d15121d7c2e0849f1ab617446b84959a4aa28ba494d0d321ae12d47ad48f18d1223c42754907812a131c0b285691149228e0b988a28ebb65c43ae48a997be4fac60048a580021dfc70b84eb0f725cac39e83611fd9228e6168e17110f047ccbb4885831a29923f2c18d18011f560008781104e50323acc15720fd1ce620e8fec8e6f319462293df18d51cc696e84708e5724045814303a536000407d83028e4b0f8c91746a18d32069cac4997700c20eb4616469fa6b24f645ea46998e6a5cac2754691980e2ffccbd8bdc8cff046c599467197d20bfc33842cd80020b3213ace1d189a1cd210ec27504391076c2e8e0c859b610c166841c8cfb61cc6e0461b8e6a248cb95841e898f1cd4b9584c68c33398430bc3df15b1182e5748a0915b1182605a8b648bfb2d045a28a031695156605a8bf6898f13ac0b1892902c9119e00082c32a3110a65ee82031699107e1eb8a2684af2aec12b439595761d621a2c3e129fd0c3635e8344851f0244263426389823e2a0f1c5850fa90386070992883671e0450a40e18cfe19f2024c74b1401010e0748958806711d44d640079c9e0dd2002d3e11c3d00060038005085e000479380490066149c7014033800e098c7038033000e1cc452281e28067001c78e8731148a00cc0028e390ab6010c25a8ed91e2900060038005085e06cc0708e03000106ce019860b0c12125cad740018066001c0028731148a3c7423d82631c0e038478a84b501de146445288a3110a4d240d980012e6e38e404297c31ce106ce00382630e6229140d981e39de6667477041b3800e3c740028e390366156c0b781e281c3038401941e38e62001c52287250c32185c816861b1ac635846b287430d561e1c49988f3051e1144ba089070ba6078a147c0071e3a00cc0028f0d083e221c2c28f0126a5098e00380330d321a447798c4d0b2900ce0038725205a00cc024c0070be23ca2021c6170c325b0201ccd611e0e358a019c0430bea010c3e181e3006600e403b807b000e00142178e031d263c740b88731148a0124b6f95e30d3e1f92024c007000a38e42ad828e80731cac39c87310c32186c39284290ba2119a019c30d000e3c3478a8005085e380c7498f1d02e211ec02187c30e62291439586990e6e185c34896df1ca64d4c2d183950ab217f43858263000e3a4c01980050072004c02485e5333a5bc42738c71246117f600396df1ca63a4c01987010bfa4d3c5a28b6d0b022d9a2fec0071d2600cc0028039002601242f2999d2d52139c5609230872b5ff46ae8dab1b5a5f746d4430d800a001c78e80430f86078c3988a450d321a4471c855b061a1c2c0038f0d1e2a00142178e03051e03ec0808e21150e27c42748b50861b001c78e80051c72156c2178e030e622914c2f828f8c320a3c5a18b5d16c6) (ReplayFast.packedGroup 6 0x1524897818925d6503c4af9526821700043e185d70bb6174c3bf810b034e07941b889c51f6a101c7088a7e86e300040d386db0efe0f4c7f68def29dd079610181e5266241241e9832b9f6a101a0f2c1a70b9e1b6c3378f6f07a20f4cae494b90d7a3b8c7da83710e0e4a6c195865b0ce60e3c03d815f08c9042e35887c30bae176c36d85d302161d8cb2492dd005a155c0f2878b12662104a978b9127d62e4a016c0010d7a49fc4468395005a0094257455784061d8c2e7807d0a9344bc26383d50aea15a40b988a4821700043e185cf0bae176c36d85d3096a19bc348867102161af493f93cd30021fda085c7c30fee1ac43ba85db0db6174c3bf81890216152424d860b0e821e2c36b85811266155c5c9868725291a467da863c8ce300042e784b50db619c435e8ee324fe4a6c9e6980102ca27e2338c66f04063dbc2e783d52b920594483940f0dee30b2337c0010db61dfc55b94ef00ee01d455144b587221dfc36d95c9145e56b4add863d30d21c3c1408aa288cb19c443780c908c9122e94d98432dc2058c4378be908cb12d47998f3103823cd203ed719258a2b0c232807700fa122c197870e8c7b1b6c96e94d508021cbc1ea95c9144d18de000877f1c51155e35887410f0e24cc2ab892a8c172ea49f58ba686e31ac41b887410f0e24ac468924513ae4c4468f45a3834e387413a97ff07a50c3618689d683cb2ea45d381e5175515262eb85db2ece2f9c0f28be4871f0e3c9d78cb7197e21cc658438f926624ac47988d113ae32bc98b8cb886e3327464d81e5193d0b16461943e850f48ec5aa41958f9e29a2089c5fd0d623ce451e948706e22852038c5cf0aa201c42f581130b0a17542a285d1058a2e0c5a68b7515d22d5c24f8373167a51f41f592cd128224fca5d858b113a239438c871d0a8214fc0c48195050e2c047da985d162e2cac47894e133121f2c90493bf08fe114432d87ff0e42168c387838f20c10a1ea3e893f11ca218c4a083eb131e264c2a482870f8e231cb20876d155a5d3a1b9d205261e0dca162c2c507f215fe30c8f39244a19d4358893d0c162d1c59792210f9e555a1fccaeb169e2ddc2ee8b3e858b16142a88511058a3ed423883f92a7e3ce449f98050d62218cb2494b916961b9458e42c58e8215fc3c3902112560b1456e451195d62d3c5bb8b590e821ac424f96670f0e1c742a08933126224ac49b884b113a216443188e511a222042e081890a223ed4c2e8471165a5384904835508fe1ffa288c1891606556458c829f31aa0f5c655411380e2044c5c18429969a2dd431e8b6c822701c42e785eb0226144431b85d9085118de28886191e721ac42feca1f168d15fe35986b115e5044e03885cf0bd6044c2ec8511085310a4294d8050f1624ac8ff923b046910a635b96492802196c3a0823532d217f211acb5516a64fac5a0411380e2173c2f585e50a22044cc02815d95721e2a089c0010f021adc3f5875b272a13f432d811308520004089875b0f62592435b86dd0f02572411a84ab13de4bdc4f284712dc205742bf83f906de494c5868ae68a232d3c5bb84f1a7d62dba276cb4f16ee2df40f28b6e80e301c4211c5d5002506eeb3c885c80e306ec03885850b9e1544211851117ba301c4e689d1093e17445f586d324764b345768941127e24f45e8889d10b2239496593590e3a1db432d852118221d9c10d975917821144904835309e213b41aa826b01d2213a290c65b0cba3fdc60645119376108e2e781bb00e2108c60a450b8cc21db2211d5731256234449888e51266225c3a08bdf181215442c285eb0ba21a7c2c08bed0e3a22142858423229644f48a784b52f1a3de4852972b0b3e512a285c00103122f7c35887410aa216140d892690a1639ac5e180950b361ce49df83670ede5e3485941bb837601c220ed0030ebd0dfea6b9572837717ac69181ba8663080c778430da9b60052120c18d189e09046ac42ed909a55ca162d1ff28f90a6e3a092152fa906ee2e8829b0376369c6ef82bb935a236c41080151f6a331a0ddc5d103760aec6bc82032ae6452c89e8935096a20647bc81bd03725cac09881892896167c34c42bba00626b20ddc74103750a6e54081ff8e8207fc148c6b129ae1e1a100d0210a522f520ffcd79188a62044d641bb9b3a356c0c6858080e301c42e741498b4e449c0988426828b2fdc2d38c0080e317ac0384141a90255ca085c0012e321adc3ad96732f022aa2038c5e50dba042c35e85212ffe3ecc9b98071034e05042f28145029207fc1988bcb3032300a0a4c8a918290516000840d013a05146268a63155605cc27e8a191cd207047454145872605cc47e414180021af43ad94b9296e390c33783d1058e0aec267837f028a27ba038c0010bca1b74bff832b062e3ecc35e8781061a0a6493f84fd0536044c75f81892e326004038811f2b9204942bf823f0e7e6124a5f8141029230b46038bff32be2eba0a4c789185a24ac46891ff0f524bc45d44141828230546e98ddf198e2a2410183e72466236a0a0cc2d1151044e00086bd0f020a6c36e927f05321d6ca5b8e43058a12ac2a381b3023e15fa085c5e509ce4f142a8810b034e0f4c0a08149037607fc089834f052107fe6038bff14fa2f42089c1131a86657463441bbaae63fb4897892b308647fc8c48411125905261e986911152)))) (q (q (ReplayFast.packedGroup 6 0x2cf429c83df29424f62018c061006215442f5804b0b0a17442ea807d01c62d344c9898f16ea2d5c57486d329120fec4a0893f2976227443188e50e2a1c7406196410eda2ab41c2848300e1038e2f5804b137601f62ea85d10b0a17ac2a882f4809701f4214807d009624f491287a707ae1b54238829f1f6a6352038c2670fbd012e3e7920d0bf900c6000802d0ae2159c2b980610bd6012c0d085d90baa07c4c329463006201c472d83d5140e3f1493f4071833e06ec21f80710a520442018c1eb02da07bc0f881bf0aa20d3c785816101c601f4422820b0286208c83b906b20e63ef49a883e9006104465ba80c596da65645ab407189da2e0a025c5eb0aa20184038804b018a16142e883911a720bd2062c02d0bd615c42b385730bca1b7496280c505e61af4b1c870680970004016806100e24b142f587810ae2159c2b983b707721cf408885d10b421d9cbbe839113121a9c35b8a610c5a012c97f8f09238504462078fb5018901f65b78b83169e4fac5bb407180024b14b8c85eb073600b42b885670ae615440308111104e01c4a4b8141063a0aecbab807c857700041cd81112e324b14413949702820c7431696392c921da42c285d105ea5df415d95ad25b60f9497b86cb285a11c417195a4828300043c0971d0e1e3e84b2786330fd61c1c97b94770bca1b2c2c285a105ea30b40a08ae885eb14445c1428f950a017a038d2c50ae61bdc17a882b2e3a56ec224863313121c1a030c5cf00e2176c03885d300c109d6000877f0f6614aa100c8632abd0186016807100c2069c2eb85eb0ae6131c000877f0e6a387414783d305861eec3738e111245018601680710bae518c2f585710ace15cc36d838f0cde0d7c1008fa306e21cbc3838a5104ea01821afc0010db6209c1a187b9302e525c1af98d52aea1a5c14687072dc25d24488438f8db61d8c93686530cb24b74a7a43718db61a5c5038916840300043dc820086bf0d0c96282bb0e1e1c1c62186b7047a1124add831c85775d2417a827580024b14bbe862d0a19080631b83a9099d07fe1f297a70f4d07d61c68bd2831f1b7c0c7407dab761122038c071005a07d403e82750b9e17ac7da84230ae610340ff85a312461b2c36e820107f909d603e81f5005a17ac2e7985d0ae60e44268407d83ea17ac016807d0b9e0f4c2b98e1c83ff2f7c60a8c090e8222142c0407d83ea00b42e78781084617ac2b9807d0ba2291439a8e1d04ea02f41478a6f08cd01f62f2807d0e6907d621185eb005a173c2b981a703ea3ed420794970722197a0fac00108464b14b8c81a7136600b42e785710ace15cc2f58071300607fc2e8977d1c4a018463083b107aa52fc2cc87110b360aec3878e2f27f2310c422825b1cf20d7c0fa88028577000403083b30c5a3954376850d25ee3e94365940f05c624920ffc423018b179417980c480e3173c0df8071034e17ac016857303fe3ed4206861a83ff06fc1e984cf017a02fcc21802700ee01d43879639153e1b7c206809d072501f600086dd2e56650c55b8f45092501c62e785eb005a01f40ff8d230ba210bc6ef8da7057601c20ffc5710ace15cc2f581bf0bca1b740ff83711f6a5ffc340831719761b5491a4371837e179417984c7018b0314b8c92c52c72112438784f52b76593c025833f12250bce00087810d6e592427e92930ed2647c39e86a50692284a0ffc6dd0bd610bc6ef89ad11b622040388fb52ffe331c18b91a280e3360403886b518e901f62f582ed040606fc0ff8fb5081e525c1c88eb3223501c66c08ddf18ea26b424f80a7253100b603885d30bb6175c03e802d16ea2db45748b570a726154019c8d510c622fc36d83e302ae163c22c803316fd00b603e80710bb600b456d828b8bb627c4571402d80fa01c42eb85d3005a2d1c4ee8b451682235429c8863117e1b6c1f181570b1e11645a580338ec62822016c07d00e21f0c2e785d70bb6174c016803302172cdc2c38b6680671b6c0198fb5021500ce20387bd114621aa016c235005a2d9c3a083e302ae4fd44988863117e23941c3838b0eda1c74122865b0b1e60ac22c8b72805b08d436d80330ec64b74398802d15364fac57c40338d621544348847107ce1b5c3a093f52cce4fac49989310e3a25f45b5889d10c623941c3850b3312030c019876e82171d049f58b35264e2be203ec0710bae176c2e9810b00fa35dc5ee8d6f13ae0634120c8db1042143a03ec10b00e21f0c2e785d70bb6174c03e8bff180e2facc2a849f11ae236c479932d04823044145984f17a10a2eb248c0d0ec6301c3bc8beb0db64b740168baf0c7e2e62120c521262d01f6000807102161f0c2e785d70bb6174c3bf820300fa069c0ea8929138a0f4c86741d5831a48146a1407d80fa4b747da837080fb080c36d81d50ec65924016807d0482366c65d8dd718d2126c36b80c90c220a2c18c848b1cfd0906101818d111209041868c1e83ab604436d84b503aa37146cd8ddb19761b3c22c824f05e64ecc38e864683ab000410189d7031a222446d882103aa51fc35e927f279a600486641e5839642ba085c0710f86175c2ed85d3021607945ec8bdb201e2f520f2c6db03ca069c82483d31dc63ed494d85a302e613aa0f2c0010db6079435e8ee31f6a49fc94d93cd3002059427541e58b9e079496e83718ec618f20f2c2030b9e) (q (ReplayFast.packedGroup 6 0x168e1e397cf0b451776238849c8b8b5f3c3638299269661244b2807504ee51922d1d24f0b4516fe1788c2e8b471f84abf45a197ee2a1c62e459b831a064c5e34599962e2c3c5839633312e2c422c8cb5b03222cd2184c3090fed160e2d3879e86131cd4cce8fec860b4f9418483048aff2b84c3f8ade8aeb17a400a4573831a064c5e840018002166a2b8c0011441159e0008ab68acb0004376455780021a122a4c001113514f600089c48a57000452a42d180020b42286c0010a190b0e00082c28a5300043894521800237c2288c0011f91143e0008ffa89fb00047b142bf80020afa27ac0011e7913b60008dea89af00047a544ad800212b21d4c00107510b9e00082e68573000415c44d38002386a268c0012e5d131e000984a896b00047184493800238d2165c0010595122e0008dfe88e30004a8c44678002379a232c001151d11760008c1c860b0004182411980020462160c0010581112600084d686db00041b6443f800222aa214c0011a991076000898287f30004a7743f180023b521f7c0012ee10ec60009944872b0004970439380024bda1c7c0012f010dfe000990e86e70004b09437180025efa1afc0012e010cf6000977a85eb000441342f380025c7a171c0012e5904ae000812a85770004b93428b8002596a093c001024d0a1e0009614846b0004afa41ef800215920f5c00109a5075e00087b4833f000490141238002048a0b6c0012569050e0008598828300042c840c5800249fa038c0010e11016600086a6805b000439e4015805a171c00a805916ea2d7403885d316ce176c57195112b9a61fa038c5c716ba2ddca9e892b23fe601c57185d9050d016600a802d0b8e01640388b630bae2d5c9d188d5117e174c5b685db15d266045b1407180b2176c01685c7002a01640a185d70ba6050403880c48287016400a802d0bae176c2e385d302da171445e8071028505b62e98adf16a22d6cc2a88d50fa6218c49a93af12022d7c57b955f06462c820a1cb532a222b72062c74b0189050656f8b5116b62ccc1ee84a10a72065c2c1867b24bd031659883ef15b9016600a802d0b8e05045b18059167a2e0c2999543018a2ba202cc7810b8e2d8c5c1805928862d5a0a0c02d002a0504977814280b317ac2e385d90ba201620a1c5c70285058629c966d28f21d343a4892b16422d7c480832315ed050ecb38b5b0ba240845a84141805a171c00a8b650b8a246c0a085d100e22d620a0cb6530fe2dba062c5d90baa031202cc0010d7617940a084a52ef61b749da8ec12c920164b42845c8283000435d85e511361b7402c93b48223080c2d390d8806763f469540158066176c00a80330f4a00b42e381111b6602d46038db30ba6642c6e24111802a00cc01685c70ba60dfc5fc83f117e1042e1918db0802b00cc01685c7002a042c2ed8bf50bae174c5f593a311aa23945ff987f17e9042e01985db002a00cc01685c70bae174c085807117c61714c86410b97de403c5f04015806600b408585c7031a06fc00a81a7040643642e985d71b4a044446d88210b4e050200ac7c30002171c0c681bf0efe175c2e9811111b6208400a86e7080255d414f981726621aec69897811caa4c6a00ac18d0406050c00a87251965050e3928d9282831c946d6410b806600b42e9818d0b8e10742eb810b12a2360a085c18d00fb400c5444033821605040198423180d00ce016810b028201f4019820307d6171c6d987450ba2366ca4485eb127e23940df9135131228143b64141821601f4019802d0b8e05042e3818d0ba22a9c088414188461744089c11316262faa089cbf527462faa088c75f2a62362a085c02d00fa1d04ac987410d7655cc498893711ca22040ff40e3a4fa2fc2060c18d0b7d01f6019802d0b8e01f46ef8dc130b2108c2e88c151b4e063410193a311b6206c41082f11a1255540008095084630546ef85d11b4e06343c083430b32305410183e303ae0304a2540c3a4aa34ca03ec02d0066108c03e837f181101f62e884230b8e01f45fb8bed00e301c4ab9407d8b8e17440c69863031a10746c64071a52e4e8a019c02d0bd6004c2e3803300e201f46d98dc53216301a03ec07100fa2fd419e8bfe80fb01c40c6807d1b5a2a9ca98407d954e2a22038c5e500e21d0403e8bf117f2623cab985a71f7101f69da831704060facbf1841880e30a6c0304033802617942e380330cfa4fbc60a4033802600cc6da8dc732163022019c013006630045fb957328563f2a019d00300650186977996717dd00ce0c680328097536c3924033aa622a246d7403180021e04a4b9613081d00b62e780310ba600c4030802d0bb6175c0258b7516da2cf4574920516ae14e40198a888097176c0258b67168a2cd42ee8ae08097012c5a3900313b9012e9f5810a805b00c43e1802d0ae2159c2b9803100c2176c2eb9463071e012c5ba8b6d16ae2ba45bf853900e26152025c5d728c60e3c2ed842f00962d145b586b10e820d7c9fa8f21164624c45b486b71c59012e2ed85d7046a518c2a8804b168e277456d8b4b0a7201c6a8488d480970a2c3a093eb27ea26145b989331262055c3678459113a23cc45f864323d6479c83980c30b1e198429e97148063173c0308031009617442ea80710afe2dd459e8b5706e62ba2038c3f91705012e01880612eee044c5a68b7516da) (ReplayFast.packedGroup 6 0x5245eb858317b105263e085cb0b92063410190d90292495440881b702621cd20a4c5d3041100ee2ba877d0b9606f43e0804b0d7214f40d38149056614cc01d42b38b9213cc2e99255102206dc0988203032622242e482b30f8211541ce41498ba60c342d08bc90292639c45745a18ba61f040c6820330a6222446a88db1166206c17881490b1730cc22a8ccc861b174c3e085cb0b922f1c0c68203111230c42f485d71f6a346c1868c868a7b1b6c29e9942832306445ae457f9686064459744dfb1c2236c996819730dd070659983dd032e1f042e981c108aa137a279c5d31e862fba1cec3911bd90ace52e803a841334342d38d0e809715d40de87c10b9617242e285a306de174c02582090f222d1c5ae8afb164a0a1418c8a7b01da2dc4b038b72841317142d1820917e22f6c5c98bbd175254bc9d4957c8413171435c86db3286168c159820919ba13cc6b442098b8a168c1598203073a082462f84f3aafa561caaf439d840630ac63f8cf90632029c0ab8f53253e3daa159cc551abe33c46538da92a5e557c42f883c809715d40de836f0f8217242e585c50b46012c3c882b315be2b6c5698ad7050a0c640768a7b15ce581c57242b38aea06f402585d30f8217242e585c50b46070429982b3163a2d143a9955f146e545c43042b38aea17242e581bd0f8217142d185d300960dbc3c881c10a660e742798285063229ec35a8319050a03b49ec88d711aa210443182b32abe08845b48e6f16d513ce57c955f186e495a1cecaef24ae235c2eb884b2ab22c7a0e0cb4316422d6c29c955f186e4f62025c575037a1f042e585c50ba60dbc2e485a300960e740e084f3176a293c5ec88d530aa175c5ea44f38a6613cc52993d889e719e45ce439d974a2f5c5c78bef0a7219e2025c5d30f8217142d1818d04060e7427988890096191c178404b99b6012c54444f3831a13cc46d9853151230fa279c203031a206c41082f10e4a30a21cec203031a0e744448cd91aba2a2461b955e873b080c0c68779187a309c52e984d07222354740813c86df1f042e594d52aea1e6496285d72efa0dfa104c13b0c8e565a0e0c5c50b462e2c0e088d524ad07065278b86837b15d42e585c90f8a06f40e0820915c62cdc5ae8b770c862cdc5ae8b470d721f1457d82890d6a0fd4a3e88ff127e2d5447293730cb617449428b66841315d40de81c10f8a172c2e4836f055211541048aeb15be2b64c8e8ad6841308240cb839d1c7e065c5a1849f29ce4f6a1cecb4f16ca0e74511436f86de2bac56f8adb0c762b621b7c209032e0dbc9ed83f510e236dc26fcb4315ee127ca73890286df2d3c5b291131605082659f8b2f16663984c9d41c18f8a17240e0820918122f2c5f8863d0b922fc45e58b930c660f7c2e58bdb0d6a029c14485c917e21ae43e280950f3a23fc5f28d89189a17447d785a717f108260e081a70f8a172c2e4820906de115426f818b07ea1f1410190d1081a17a47da44df9a56333c101813b225e410ccce912286df17242e587c50382082475b86b91a2230d41f58203014e3de489a8eb1328508266a28db50fe60dbc154820910650dbe6bc8c6b0406182a0e0c7c50b9617240e0857f06de11542c584df032613cca668bb489e71f1422a987b11aa1f4c42c894307be3bec7b88b9d09e61eb45db44df8b1614cc5d984df11aa1d7226fc753027622cc42c8a93085e332c788436f834e162c1b78bc51716064ca9883df1cc50dbe2c5836f0f5661ea1b7c7c50b1614cc26f836f11ae1d721b7c6b9012a1e745c4877d112e2104aa6952f085e3c445cf98c10dbe0dbc23887348b172f1c5eb8193093e1eac2e044df97122ecc9288bcd0ea604ec29993d911ae235444b885909be55322bfcbd3110a2fdc5ef98530c5a2fdc4428bdf30a6236c996881b11ae21045e998871735082619a813b04060f74b6141c1834e1f14c8241bd8aea1ae43e285cb0b9228e42e281bd041207045718b2515f60faca3e891d127e25143c888e511020e4c3e584150cb60c5ccc941c18f8a171451c81c10b162b6c56b8ad324ae235c46a87d326d223944a182fd15ca510c98e857f15ba20b4573458b8f8a17140e085330d7264e4579947d123a24f43c892cb0ca20e4a0e0ca3916862b7c590849f07d651f42c599a9127e070419dc8632ab508262ba81bd0b96168432982090613348c5ed42098b961f142e28a390d72172432f8bbd17264944601924f0eaa082419d83088cbf348c0de46538aea06f42d08a390d721f142e585330ca664645da944328f22f5448c8a4926e5194e0de85cb0f8a171451c99190ca6029c32f8a5324ad197e3e29443176e362436e87970ba23ebc2d38bba8ca714cc5c3813b0ea6495c46a88b310b22a4c2b1842f1996076a2eecaa7018116862ba85cb0b9216846918bd68b4315d42e485a11a462fc22d0c5750b961f142e28a390d7217243be85a1171e029c48e8ba50dbe17722d0c49f0477063455385c0837b172c51c85c9037a17f2104d2c52e3208ea0dec7c50b8a28e40de812917ed06f610185a11b6a340c104813b037a191e52788148b4316842df8ce105e2204446889ac8b7f0634101985311b6206c8fc85be8b4316846b3464388aa6474592463d88aa18cec8e8bbc8c5b3c6c22a8bc28c370cd409d96c28c170f74a4545fd82522d922e2c3c90b89))) (q (ReplayFast.packedGroup 6 0xefa062c0c51ade1f140628d6f06d6336c5a2813114720172098c20d1aaa03146b782390b9235740988d711ad24e8c46d932d06d6336c22a8c3f168a2f642d192391a1d08e60628d6f06d608e466d436b968a03146b783131aba0d3c1068d55026235c401f8bd92912293c49f420d841a03146b7836b1472336a1b5cb45041a03146b7834f007e0fd46b5836b0b8a30fa1facb45069e00fc5ec81311ae203146b793ed1aba24ec6b4436b818a35bc199890b0d72115a106cb45026235c468780c51ade01745ec836b0b9208346b48d5d11b661f49968cdb2472115461f436b9a1e04c46b8805d17b20fd40628d6f287a35ac1b58cdb298621b45128d69062614cc6ae436b818a35bc11cc095205908360628d6f0b9235a48648d5c826304c410685d71aa904c60628d6f0bb61f040988d0f25ba0dbc390902c841b03146b78d690942176c3e081311a1e171461f8779192a266436b828529d2336c076836b1ada35ac3b18422826303146b783131fb1031609880c51a1e16845ec878b126224ac49b8863248a22046524131826203143168d710efe1e0c35486ab0d6635ac61f82390f861b6c2798865064a14f44024131818a343c66d874d0b422f640989327187d04c666d81310c5a35c43e180c51a1e1d343b18d6d090e3254b46865b2a72246c3e5413199b618b46b887c3018a343c19a917107ae35a492e8b44818b18b46b887c30db61d0452c84cd080232546c88c3f0d7a0314098820d012a0d0cc2e862b2d3a0c3411889cf0c6d18ae04a8c9514b20ddcaf3823122ea273c127926d1ad90836098862d1ae21f0c31541318c5a35c43e18741099a100464a8d91187e1af43bf85a117b20eb41e28cdb07222d1429e8333041a62740989828899b18b46b887c30b422f641f186db0efe13348d583912b5a0d9c1fc9273255a2d12316cb450b422f641fd97e30b4262745ec46158e9a21343c4460b8e9a5c2420a8675293a21e22d0c78300262d12156c3e70559160e24c84ac8aff1d5cb16456fa5da4eba279cd6f1a1e14dc64a44cd87c606fc5a28203224a615c8cd4097a932025c06f44b5862658dc2e585272a761d54381983f0e1e1b64ba18491004e19cc03a926488471b64334988c87fb0c4c35c877d2c6e4ae42e5953b0eaa0fc438142bf87fa0afc58743fd8b0a1e442cc42bf8ba62c6458389eb16090ad601f8b791472108a153c37108110a0e3d38539254905b60c9910c82bf171c25285350b8e05b428d82830c1e4f842e8815f160e004c96181a90b8e0afc153428382da146c0af8b070be616e42db82830d7628ec9ca832d054d0a0e2e384d90ade640a0b6c5d102be129436e83130f860a0c15a8c8f02da307a15ac15f056a322c648996719110ad636e84a502da306c60c996718410a0e18987c325ea0a0c6608cb71986659c65842838b8e2b3421784a50a6a027c3e1815f0d5e0ff49d78d41126624ac32d884123fe3aac18b82b505061a0c19e87810f4e32421fec5c70f86129429a83130dba057c28d8c8f198e1d0c1fe88e123fe51f42ec8bae87fb1e0435782a905871aec27a880a83531c8c399857c82bf17640af82a90352171c25283130a6a0a9c65d8baf0f864a44663415f83520e6c97a84a50bae1aec36e8313198232ec5d78c1f198e0ff40cb84b502be10347348058854f1aec36e939528d659a20d4c5d703524bd42e882c3054e065cca442a797560a9c5d342c399861d243558615163106a62eb8cbd17524bd465b87490d560fd4a90415f82be1a94351869d0d2e171c74485d10bb2175c27382c323fa1334663986d197606a45d744cd834e133465e8ba9243e2c42266c4cd16322b540d48b0e899b064c87b415f8bb2069c2e885d70d2e171c74486a50d3a1a8c6458c911912057c16191fd191e0a9e3a4966c82bf2e7cb7486a30d3a1a5c17982a729225cec014807302be397a260c4cd09820162124c0e909d2092226fc7f3167e22146a244898bce00ca1cec27330410d561ec8b3e866f116454a430d812a5f6a175c6bd01890aceb70964f158908265f28bf9262e30120e0c0c905d506f63088751146d06dea91955e82ab0f8c19983552ab605543ff41919f6a0dc427b93388097099c1c240338066176c01dc04b006615d401d8b7703221f1451c839107ca46ac1ff879105a6247457d419182362cda0a4c11b1a55012e01985db0095025e04b8058809715d42e580330076012c2e48eef0cfe17640a484891d1d052608d8b2e809715d43e28575147200ec2e585c9009605245a18b1d0a661d4c19980e0829315d4019803b05a628e42e481112c4a495a088c39115ee0f9448e91a5325a1e42025ca390b9217f201dc03316f200cc01f8a390ae900ce2ba85c9009600ec0198191166d00ce01d81bd0aea012c2e981a70b9617240198d1117b6357c6b4818b022100ce01d857500961724071803b0aea06f43e0804b0ba6069c019814903160f74101948b21b2186c2d38c5f08aa33e20a4c575037a012c0d3877d0b961f0435c853d007600cc2e985c91a6a169c19b8427333a227a019c7c10b9200ca01dc04b0aea172c2e4803b0afe00ec2ba804b0b92388c2ba81bd009600ec2e585c90292137c0e04149807615d40de804b0ba617245998b3524ae235445f9980807715d43be85cb037a1f0402586b90a7a174c0d385c90076) (q (ReplayFast.packedGroup 6 0x3fac1d68e12803711a42f24017802e0194031837f0421005e021804d009e0dfc032806700c601a400d801713b60e5c4fc401786fe005c026804f02a60dfc0108017802e0074172899e803b005c16d89a10f5224f43e794ed1346617422f401b8dc6007c029801d0036174c2eb85db0f86069405c80511396270c4db89ab138e11640c9910480a3014405c801f0bb61f0c00b878300ca018c16d821107a64122028c6e30ba6175c2ed80508173176c2eb85d30dc604fc02889cb138626dc4d09011138d0146031801f00ca084400d801d034a013c350820300a2081c105818d0eb10146028804d009e073200bc01f00ca018c00b82b50421005e00b804386fe4eda00bc017003e010c15a89d28087013402784eb002e007c10187c3142e2b42010c04f009a17ac2754017803e0194031801d00360084026804f00d2052c1bf821103460e6418985cb159602e42238017135606b451f855b084d005e0108069088e006c00f806301722b2c0328211002e271c4df89af032614ccc268efb11ae236c4d0884110364cb416d9887133d005e00f804d009e1a844d3886f031617a42f380171b9224a486c848f1fa6010c83f4399803a052c00d837f0346018c03282110efa007c01080690f8a0c4ca1e8acb089613ec2d196d286ff0ad400f42dd8db601620a5c01f029628e401f414b82960f1c04a8ab1003a006c0d282dc82974edc1bf8065003a007c0a580630422006c7d392650f250dfe4c4806300361f141fe80b9276e019c0328399003a007c0a58063042237b20e6d0931fca07348654301888a5a1a16dc295064a1b7c9e4413f880204fa105caa108b229e209fc13f09960dfa103ca0d049e2a620d5c285040d035627495d0803f0194031801f042207a406a401f81aa0f5c34389950efa01940318053003e019c03481ab04161b1c180924f2aa211544b287a113161c844b082db06660afcbe48ac313190c0634387c513290b6e14a82d505b60c042b3420b841626744aa81ab01aa01940338e59072e2474279895d07fe253a105c0d50f6e019c0328397234a06ae0d5820b12d2396406a86e3080a263424382be84170354343899508060ffc1e4899d057e24744aa41ab81aa007400d9267009e253c02680d5035626743db84ea83571a1c4ca894f03560f1caae41ab80ca01340278067073227e206ac0d5003a006c10581ab0c01082e06a896900ca018c029804d0422176c2fb85f90bb226744b983df23aa475c274820a8c03013402780eb32e6253a06ac699129e1a1c4ca8063003601a406a85f90bee17b430085d5287a49944c3898113160014189897128aa25ea06ac699129e65cc0c489870bb6267406a883112e5035602880d50bbe0afccaf89808d33013402781bf0d321a7c075469980ca018c10846878d0e267403280630d3208442fc806500ce07a41cb8d388d331a644a785d50bb226044b98687133a1b4c02980510dda263432b866913161d047e846ed8d0e2674032805300ce11644c8895d1cb20e5c1ff83e5234d1a7e0df93b68d3306fc9db8687133a013402780eb07ae1a644c6869f0d4f1cec48c4699809a013c07583d70d0e26740328053003a4b9449e92210f9e1a644c0898725de13ac4bd85f10bd611a4a6495571202052c4b4985d12a91a86029804d009e3a1234fc05300a2195c32d87410ed91a662c281bf0d0e26742f28a3b12e21a463588f388d0f01940318053003a006c026804f0dc626342e989810bb6253c10885d712e6069422c8e8484cb0ce41f6826529f51a16334982a8d031f0495c40bb820602ea33ec05d057d19d635e8325332a085c16a467188e23da2337c5ed0bce00ea32fc6d90c3b1f141fe45898bf2470225bc757205912ce89a8dfb21fd11e69d887cb16510e7e101818b31b220743924361928248ea171c32100050b761e3959a84cb196c80e420ba00e0194033839683bb0994982419b86c200b207ac03f057d020e1a7803e8013466416e80092156013c2d285ed0065003e09281dd297900268cc80090bd2464a004c0f5232e11fc0418ffd0012197c88b819b233200cc0298acb232215442c4800f26bd03d62f391988107197c8cc804d0911002632f911701e646640b4819b1d9a3b2c829810f01ea3e14713820b2dfe208c412882926a220049a487f9111e5ac4004853106661d4c3f1883b115e020c7fe804d006616942af84790c39020eba988372e62020c25984b7252a02a207ad19901ea0b762f3919681eb414c32f911701e6066c8cc8ecf0b4a11fc07a90e305c600cc7fe805323220e7c7a340f58b4a414c08780f303360b740d78823269e5bfc9a885850b1244748c896fd28c63ff407a84e72e2d066e0fe819b18ce38ac37b9188833707f40cd804f0066466232fc5ed2331194e79f90b08ca3441c2fa910c8c8f1ae41c9464382a60eb4c1c463d97e21854678463b881e262418746339d46354a316d1c930ea4732276c6bb094a1b749da82f309da59f2315c5850bc9168e29386bb307e0dd41f8953a802b0054307416196ca2d6c0b08b5c8b43040456745758dce1ef227cc38f034913ce026804f1295133654585c488b7116c20b4457b0fe569ca3e442387921f1495c85c482cf059c48443f58bda179c2ba438389f22402093c12702c90daebe693a9070508e60788a82841b27ccaba4131881e) (ReplayFast.packedGroup 6 0x2d0a0a4c2751b6605241068db484eb2d74155833119e20f2c62a827505590cc60858d2b069e00fc5f883dd040657cc8ad42ad829236d2155c1491b6a0aac2ed8bf0855705246da827518aa042c69581bf0b2e36cc3e0845516ba069c1c8818b21c909d60858d2b06720f649c1886d10c6176c2e9838717e2055c6d441498292042e0858b5c84170a34105940a84631b6c196410b855608c465382ad1b6a1ea449e87cf04ea36ccaca93af0216315213ac2ad1b6a08c465387a912822104155809504ea0cc462a952f2f3a357a198d8ab05550ab6155809504ea2ac41b742ab84ea00fc5f883311b6a0ab46d9820305561a043e084cd1abe315405383912b223e1a156c03f17e2080c1188ca707ce33c43a68783082e0ab443c8c550f9e0f0c1bf433184620cc465342758462329c13a8db516ba0e64198c03f06622fc21ccc2751b6a08c465383c7078a36ccaca8c5484eb09d41b7c20d1b6509d61188ca7078e0f243e08cf118aa0ccc1b582b31b61083610685d31b5108c61188db508020e6413a836f11c509d613a82310ba636d21ccc2311b6a0e642f082759b6608346d4423196ba08c45f8803f30660f1c5f88b5d002617545f842319a462d72028c6df2fe60d0c04a829f0f021af4175832505f25f44a47805100c603dc0168b95061d08361068db507ca08c45f89807128a22041f842318b0a1e0c0098b5c841b1b6c2c285db17e21d042c383e302ae34ac1068ca71b2231541e182eb1abe101420e8cf1012a0d0cc2e83c50c4a08c413a812d0a9d08c61e2985d0686025436d82eb21665e0cade8231084f018c31b441daabe4e9490644058f86525ca2b420d97e2055c2c284010f8608321ccd80b07310fde19a83df275a4e2a1e1c3c30f8a2a2a1e1c3c31b6a00541e18db505321e043648b5d007e2fc43e186db067a15ac04b83911b0a516c65343c39b660f0c5ae803f0c790f0e3d28db3064636c41e187490d5659bc5f843c3878a0c8c6d88db5012a5e741e18db287eb1d3436043f1af6a2d721e1d3af125647fcc0c8d2b078a60cc3d48ca6873300fc5ae437f9b6648346af435b8b96149c3e2963707fa12d400287290d3a5e2c1e142538db219b412994fc85a3050446e42bb8b660aec2e98b64857716cc2d283e5057619fc35392091a4a2c8451c8b62857716cc1f285a50cb6093495882bb128224fc49e8b6311ca48849048b21012a28e459987c50d7258dc22a937316862bdc38d986b16a10aee2d987410cb609342d28850849b1b343698b612a962d420c3c0d314ca2f52069c0d315d20b445758ab906fd034e1688017049a061c3e2902d287a1c845698ad715ca08a49c3865b1e124dc494180d2849b0934363818715ae0b4457583130f8a2b7c3d083c9323a2b62126c5c915be108c56c818715ae0b44c8e8aea830f0e6456983cb0ada115436380950efa0d6c1f8824d052a0be419286df11b214a42639963087201dc03995ad2f26061c016856905750fc61cc8ad305a262e41fb439985a22bac1cc8a3906262b6430b8adf05125764571853311290e663a2831315bd0dfe1bf920d15b50dfe48093af15a62b941bf922b2a7a2b7a1bfd4ed15ad0cb6a4b985d012a1dfc35e82db871e119a168c7c3032908660278234832b175c1688ae90e820654570837f065a196c56e82db0eda248448d88f30f9e4c5c57393af2d122b920cac2d115d20cb432d87410eda06542d282d115d21d0416d854506fe246c3e793af280a2b9456986db0eb6132491592290466107409081ad043106561688ae90e822b8c3b7891b25960652196c32d06ff2b6c2e98ae105a22ba43a0837e865b0cb416d93f307321b84b34439995ca2b74573887f11e62484a10437fa7d22b8a16dc2db065b174c57042db95be388c2d386db05a22ba43a5876f12364b2c3e789010f1e2b4c56d839515ba4e8c57142d18f7e1b6c18983fd15be2b8c56d87ef15ca0acea1e82778bda087200bc0170cdd02ce00b80b284b3005c1fa403b802e00ea10ec017091100ce00b80328377005c0dd420b802e0962103c017148d07be00b82d0825f005c09741d7802e14920e6c0171d7106ce00b832c835b005c23241a3802e06ca006c017001905fe00b92748297005c4f64141802e27a209fc01713cd02e600b89e48133005c4f1407f802e4c22034c0170a95019e00b81d680cb005c4ef4063802e273a029c0171391014600b84aa809f005c4e0404d802e151a017c017005d010e00b807e804347648a640158f86149c01083c50db61aec3bf870d0e0e09fc00a8105065e3efc2009575067a4cc40ef81e12ed2531410e8314802b0d0c04a877f002a050400a8021078a53a41a180170db61aec38384970e1a09fc3bf83f12bde010c99885e70ce6138426c863102fe0cfa021c6db0d761c1c24b870d0efe1004b7085bb0b8e13643dc81ee802b005ca7480148043005c1a180950d761b6c3bf8043004217843b2841d13c2153427c40438db654ea010c0170686633436d86bb0042583cc2e83c104ae5b8415986a52da21a141bb8277065e1494b3597490e0d0086010877f0db61aec1c780950f72119a010c6db122e55bc04c91710e5a59e49989497068663343bf80430bc60082021c099292e59f4b3c83430d761524010c01705665b8422196d108d60de421e8f56803f146c2f2401d89f6))))) (q (q (q (ReplayFast.packedGroup 6 0x854670416f8a6610dc2b1816f0abd08563568cf7086e127c5188a350c22495c1d1934d3356235c46a87d30cb609ac2418897116624d425c95670ac61424077816f0fb220bc10a8a0b0d9608ac9d78d0884571f1435c8706842b085449c822a849b14cc14483352f7a0e92100c313022328e4076c33101da00fc3e282d3022103b6156824d084609d401c87c506621ae4076820114ee029c1a286df32861272100c20101a509d63e293fb0b961d5433585e484030cc41f5824d16422d6c1009224849b0cc42c28275164225e44ba80d307ca51f43a3893f128a239444087cb2412196c241824d08462bdc20b95a508b6081418f87de84eb0cc435c82ad04ea1f14211839106b61b7c32383fd328617449e6814f002e6004c12435b8f8a103c1b7803907fa12d4bca835a86df0d1490780ec868b348c5d24201840224fa198c2ad04ea0cc400b89fa86632d9401f8bf7031a080c67b83c918ba22246b387c527f60ff432f87550dbe36fc6dd8cad0cba4dfa156c275055a1efc15983c90efa1b6c35c85d307fa0e4401c853d0bb60cc413b88e31f1e0eb405390eb031a2e3a1a0d6e1303d0cc60698b2116be06f45ad42ad8f7e09dc42d4291807e2d92132c4a5087d095e3a287470e8633ca129c1e32d8a00ca119c7c30465090ec3284af085615e2119c5db048608ca128c6b909fa01f4386424384ee1b9c3bf84b104861ae442d962d0a7a02541e683250b2a222a121c0552c5909063a08290846708cc6a185db17961d041214233846614e425885db04a22f4459e857304821d72128d3eb0465090e1488b36846708cc2e98d3b04860c4c69442438ba634d42ed8bc90dce1dfc2998b35034e0634c2688db1036090c15482f10b15090e59a8533031a613446b8897093e12c461980a704a234dc35f867084671d049fa85d30bb62f2449b8881313a2cd20b9c17329ba05940b187270afa15ec015807b299d057e3a0966128090276645815f192208cc64482bf00ba2e7c04e818d3241057e0af8c8704661e9405a82bf00ba2e7c0d38203031a44342f690dc82bf0afc1898c8f02be08cc02e824329ae2e7a121c741280a305c9d793f5191a48ac641415f8486321c0af8c9104661f0c18982bf07a201748d291d32b7249cc10e424398ee08cc644987f123622c4121415f82be322a127d87f283a495a0afc2331912057c6438457049d057e0af8313191d057e1198c8918ee1d1c9f492ef1906321c0af985b1e3e520c32d86ab27e63232127c67d173d090e23e82be846708cc2e98c908467093c1198c8f19160c4ca218c868467174c11982431919093e2e88c8484871aac64887410ba2616c12742338486320c2e98c910466616c3588741049f07cc43442338ba632444168b3b0486320c35887410465090e2e98c9127fa322c6439443190a20b459d8c910d9a1d040f986e92dba645463b865b2a02305a119c1f30f090836552924c83c70c4cacf409d813a3ad20dbc03f176a2f142378ba08237344cc8e8cde81db2bdc691803f171d01f607e8492807300e436d807d1926078c6b187c301da34341ed811b04ca30f208dc0ed1a1a01f464981e31ac60c641f640ed80721f0c0f18d6300fa324c368824f07c2046c61e8319050a4dac076884919b21f3ca7489011ac9046e0f1807d00721b6c35e82eb0236336404a83c5292e617412e97b9084d046e01c85d31aba1f0c03e8c9303c6358c19993890f1a196c9b98d528073078c6b1807d19261b446b383e9256224fc43181b703c601f46498d67041a359408d8d0d07d208cc01c8c3c8467078c03e8c931ace358c36883e925622504425834480730c8c01c420d80fa324c6b383e903c6358c972893f10c60ab40dbc6e519b101f603e81b706fe359a0dbc20d1aba052429c877900fa33640f18d630c260ccc3a381b7335d01f61068d5d029208cc1a182431ace602cab48d65031201f2121c233041a35740a48a3932ce3592119cd0d071a08346ae8b430bb60e7c5eb420d841a343408d8330841b078c6b1820d0ba6359c3668a391aca1e9cad387410d9a0f94b6e99152842196c61e95011ac108361bf833083c7078c12b8d67023634341b78c93053e08cc129876719b21b641c8820d17ae18546b283410c8e090c19283c9257e3754be0967b1cea19d2121cd6119b218546b28c3d04861fb21b7c2571ace08cc66c87a9127e23943e5865b06de552c7328d5284af174c119c37f1ace0e6435e83a71ac219a4afb97390c721f0c11986850cd21af4b468256874f0dfc6b38cd90c2235743a385db029228dc5eb4399987a0dfc6b387631aba3364cd7955f10c21f3c42b890100d635941a08d6086ff08345eb8d2316850dbe1068bd683c7078c6b282ad03c6359404a82772c590ab66b3811b147234320f1c1e3055a0dbc2f08d6686df05242ef8632855b0ab4686859717ad0ab60f182ad0663174c6b342ad8ece052417a852f290d078e6ae814903c6659c2ed8d6683c735740a4874103c6354c2eb82ac83c735740a481e332ce1f0c6b341e3829235743a081e3055b59b46b341e38ec64cc42508bd70a721d0436c82ad08a219640f18d0d032e0e9cb2641e389ce2f5c2008c931496078a156c1570a72163c80d88bc85571d0c1ef83350b263b9cbdd846f2cba0fdc0b888771232089c20a87cb01e2198c429420d807e) (q (ReplayFast.packedGroup 6 0x36244fd87c50c3a0c4ca1e8c4d04a902fe57786dd0a3e02fc5958d7f03822cb42e88b230f4e489436a822f057d02fe81686b90f8a18741898755017e0956b1d8553163908be59281c1165a4fac58e84a50bb210a415b41c18f8605460a881bf0271054659281510bae2c7a0a8c5d31646054459584e7045e2c843a080d327d22c7436d85c72a7659a418b865b10e62ca4b44876300324cc459383d70d560954289981f02f615ec217843b28c6189c099836311c2091415f8847038109562d285b9070606cc577422f81a64e8c46a88bf0ba65444591415181a61b6c2e98b230626187429c8b21163a4f6446a88bf2a2104ee3e18d30826f1f0ca9d41338cb25e6c32a40e78c3a4d94bca8132808b29cc01f80ed0292166ccd0403594e600fc25882550d8e1e843cd83c90eae0cc401a80452e7a210c0a4859b21d501161699152806b095436387a106620b3c164877d14e600fc143815105a61e6c3ab82a9096250f41a290411fe6445401a910f026e04ec02280e704d208bc89d98ed318a183a117c437086608ba1a2c2550d8e0cc40a8879b0eae12c4539803f287a60bc95b99308663095436387a1079229cc01f81a71c0a054612a86c70f361d5c2588a732d8a0542169c2550d8e1e6c3ab84b114e607f41698151ad7e05440a780731f550b4e12a86c70f420f24539803f034e64aa12ac4b114e609540fe82d304aa07f4c81825503fa391453982fdad7e1d5cc5f42d3b0061e5406341e394e6078c307425585a6027c8a982fd14e612dc12a42fda2a60b4c17e8a73007e029c2588313287a60bc22781db280603b217eca7312ed0b9e0ef897e85a712c474d9152817f5e7cc2180bf32861c3c03b8075116905b60d3816c85831bec173419f81ba1b740cf42b98efe14f2025c3e500950ade3d28618844b08947f5412f875604ba156c6fb09e90a4e37782b881f7141407d42278806089a148c7472ba505be3a7816e85130f94305427587d63ad201dc5fb007507660ec8df284d71a94456412f877204ba126c4d3098d03ee07d848a84930b0426b422b8d76136a113c1e12add0716a488510829b27dc0a680292c9e07120fcc6b707de608a0f3c1f91dea38ec113805a81f303e4115828703ce07e62fc8f2c83cf03e4b8681f9059208ac1438ec703ce3bfc2088e948457079c07c970d007e525c5bc41f981f207e477a828683f303e40f3970d2b3a2de20f3c0f903f2079a113c3671dc9079e937828683ab075411540f9844e079c11380f91c120d9cc2840f981f20e44c2840f981f2089a0f3c17b03cd03e60bd80f9162908ae2b98c06845317e427d422789f617e47024211ab720842111c4730491085613b91d2838b0d1c1bb41bb941e04aa021c17b008506e624681c503963f520dac84d120101be0378dba82d30bd420541398bb6034a09ad74d02e205a49814133989a1b1405b84a9004e04041649491051615942e684db255e112a054c0a916f9030e0618b6d2f8e2dbc59a87c30e8214dcc529539057e2be448d92132d19030e1898590815728cc0dd403b8c0600ea054c08516ed028e682943d1a1102866a5943d1aa1021e192829532a50216094806f99ee01bc699986116c901be0378cf7002202143c081111b822d9462e86ab2a26063414987f5125610bc32d88d10ebe363435d97d91d5613d4c47408582223704355878119ee004414c8b65007e544c5fb892b031a23443af833d1b1901be1488bf68023021401c80111a6601bc0618215066604446e086ad093e1d4452190e1126624c449b889710b222041a9968f044212f404f829932a60c5c192883916ca06d42094085810a10dc2998011042a021c59f803f1526137cc4488ae810f021421b849f00de085414c80a311ae23543e988b3126a021c87080a11705028e92b808481430f2436393dc810b14cc008806f042a34643c08299169e00fc5ef818d010a4e8c2e185831ab5021646d881b05e100460618215010a188c05588af0022359c5a780878a662a4a008c0ab115e224c06180850c46085411382230c4200dc19a806f05521d4424f80110a66559c549816f0abe12e4077848313361f649a496e30152021cbd64011893e2a445b2803f0326559c0518bf709720284240915b10e21f4c55a875f0a7e15042d68010810b0214055c215066a1d4405586110ef214cc3f140aba48a23445b2803f2ff23fc2042c215066a1d4442a835280df030c10a87510c3e18443bc813300de14cc09a8a6b14ce311468c86af04520cd4144866301564f1c6de826d010a04e4a6c8356815714cc0554085851208a435785330fba1f9c04282b70157289441f4085898a02ac04284a3049904d630f813300de085409a8229335504d609982150c3e01bc09a8b02826708543a8813316ca2d3c581822911d60bf2099c03f042a04cc09a8c5d02222fdc0538dc1031a080c6be4135807e49442df8b9a82671d446b38c4517be04ec11482f1102a21641ac40c3842a1d4411580390d5a030c1358dc0818708ac01c821502222d9401f8bf71a66064c19a86ad151a2a443a880c304060f7447088112d86189c31481b9026a04cc21a84310446089c05087cc845708541158b4f007e2f7c3b08d810f8a0bc440b881124aa4da468c95490b8a3112135c787126223943e5422b842a4b7c47488b7086e14cc54985fc842b) (ReplayFast.packedGroup 6 0x120c00140fd891a06e487381c32001038e88c919b082245fa068cc6f038e079205dc343195102be0f597d681571724129409b812a066a04cd7191ffd00be0178af680fb3fc45e440698316064c07140519a9636ec68283dd0316186a009c03f00ba28e4009404d8f8a09dc01a40478dd61bd402c40438f02024c0d0809b1312103c160830e8083010c0288041008d010e2fa834300fa01a4a058495009a041c1058ca900860dda026c07d00d217d4a05849505460a6415294e900a201041398343012a1e048d295ad02fe0a041be823d32ae18c43b4802d009a00cc15a992f02c101f61a187d080f31e0427b80fd0726067a021c27b008501463e185db00a201f403c811f0f722aba03cc05100f21ee4a4b407980a20d0c1bc95ad319a01f472380790ec6097400a80951562010470798690f7209dc0578feb0b3101f602883430f720ef203cc343044e034465440518f020d0c04a802d00a2026405c9287042a025436d86f905b501463c08095068600b436d8015084a01442019497250e53dcb3c87bd0232138c34b86ff2f2d01463c08095068600b402080510d2e55841e04065847a0c32028c041012a1e04028806502ee1342032c095002a09dc3c08343005a010436d87810a3e1f0c7d1830523f617dc2b882b705d60a9405d8e0902a60652028c7c3234901062e9807d068601041e080650f02014414597d3329e08dc08181d72bc1014603c807d068601041e0928700ca1a6c055882b023e014458440abad3a0e5a03ec065068601e403e80ab02120ddc18696d10502664a084c07900fa02ac1a1804107820194bc89287081e26243c081090e22498c187836f02810426943840f13120d0c04a826314560c3c09f836f2da20532055c78100820a2c1a183c1250e262420780592f220b541378217061901f61a180410fa101e61a180410fa21e0402086f90e0a1bbc1a1928700ca01f40a0826f32a901062ea829f081e1754032834329ee0504557811f008209e41bc4069868604241b78fbe80cb0d0c04a807900e617d417d86a5054a0a8c03280690ece06040ad80ab061a3efca059749234a05f412f812e81570d0c04a80650ece0a941518069053e0a6435280ab07060ddc1b3837e87071d9c352807300f20254ade986906ff502cba4825f8b3a10b20c0c2fb053e0a642fa807304e60dfc1c1817d030261a43e480331fd6097a1c1c5f523490dfea5182fb86861f44c7b8343078217d403c878130660c3410b86df2f220c3c37e828b071e4b148a0421786860f0494380950f020bec10b926332ae1d9c11e812b00a109ce2fd860723a509be139826f06ed0dbe13e8a1086cf0424795436186c20e421b1c28709d50c2e0c08391298a5b441a1975104e60c2a1b0c09532650c2e49783ff09ca0c2a1adc3d304290d561f2835486b30f8415f425facf25fcc1a182bf27a6403412f41ff883e12ca063c689018d00f601e81ff0dba18720ffc03d0b9600fc18987c5008a510cc848bb6807b00fc01e81ff17820e845f541ffaae61d04498892b126e23948ff88810a4e1aec0ff403d807e12942e88359007a659c7bb8bc908522e9a1acc03f17fe29f45e884a50dba1aec1c982eb175e24745cc4357807e2f345df987d17e50d1e0d997fe8423060410841678db61872041c16701062b221a2c2771c090cc62fc821105fb09dc8e042dd84ee443216ac68f1e5d084601f821085a701d41ce4121a4ee505409083bc858f176c0d3414dae8e053215bc77f05b90ab65398e4505fa640a134cc23063231e435c92fa84ab5644b9d86c51f8d00460088d7a82c305845b1423582e25d32117c0330c1d081e157973b06e9052ecbb80932e32047c103402f805e2c0c2e3814b088a08ba0a5c5c7005e2c0c0a5822f8db61dfccd18137020207120a5c1db0b8e00bc581857f160210bc293813b0cb63502017c02f03b64fccb44865b15fe1b341178b0102963cdc05f422f8b8e00bc0ed8445159a2bd4b448aff27e6196c3a0923b140624fc57c88e50a8a51b2017ce5d0b8e08bc57a8acd088210ec217868d31e61b74252861f0d761e04214805904260bcc0e282bf054602e415680750daa00bc3d38eab0696250432d86730c964da4016943b0eae1aac580422f8da6187c1898b011d3a5d72109c4ed31e508061e9801507a9070632d93f3288d02fe02d80bf1635016e1098201057e016c58f81c1165a48ec49f893d11ca1f3c1178b2b0e821b7c4808aef064a484c3d1422f8426080415f86df0c39084e0e08b2d00b62c745928b1f0da64b4cbd98b2b06262c82100c05b163e2c940e08b2d04022cac10992d31639084e592805b163e0704596820116560d8496888f30d562c9ca21923b164224fc9f9968911ca196c23c420183822cb41f4805b163e2c943d6893d25964e8c100405b8382005c02d40bf83820e3202dc2130efa2cac02d82551639016e56682130efa1e043518693017e016c1e882bf064a08ba02dc2130f022c6c56698f30efa1a8c349872300b62cac0e08b2d045e0b1c21082150d561c04b058b26845f10bc28e8b2b0dba10e416a865b0c6235045934213817e1af436e81c1165a08bc5958255163a12941ca823516360afc3a083df0daa1084aed82130d56246459080b3164d095659281c1165a1d04cb393f5164624ac8ff947d0baa034a117c51f0dba))) (q (ReplayFast.packedGroup 6 0x12842e087d3126a53b448093af17862e6c1918c0e809b0014051808504b2161486380a9015600142c285d50146096404290c7221a045407c90190112174c8a980e52d62201c3f880cb05be103c8ed83e9009902ae2ea80ff24e64702054c00504b2443408a8e451c0a17dc2f991f523ee085423f935f0aa266748e040a3800a021412c80a181f213fa042c0050baa096406385d302ea0cc4000824b0816476a03cc7c3042901be3e1805e80cf1b7c35d856b0a4e54eccd184db0652607202fc00506b5016e00283d10429015635a81aa805f00bc5794053881629c2028cb59170211645b7404d87ce604a022c35931660d5201dc095292e019cc2e40358eee47fca6987e28013034484a8fe703a6446a002c27700121f14a1e803500761b1495c93e10bb617dcc179751000a02ac16488b8807700d42f980350f8a29cc18996c5287a00ec421982f089e014201dc5db001100d601a803b00121f1435c82b88077059c00440358f8a50f4004803500761b149fd92b927c21c842ed92c5297e148c34d87bc807700242ed85d7058e4b14bbe86b90db614344fd40358626011401d87c5006a0024a1e877d009a63b42f785db0ba6175c06986b911c60c14028966302a501463e28035001229cc0a885d30bae176c069943d04ae606c01a814916a204445998b5b032e14e425083350ef501363e2803500121df430785db0ba6034c36d88e3009a09440bc8152809b00242dd8497143901163e2943d27c21c0a01dc313006a00243e28a730bb6034c0f188cf029e008cba584ea806b002413b8181007e1b6c3e288e313f652fc30e85d3006a031435c8313008a0ae472296c50be6169c2d74011879a0852004c18100be0044004803b009a02fc3e292b927f60534c8e80550792039a026c5330bba00f201dc0090b960c4c0088181029a1f1407680450099002600487c50429002618980110302017c0a68009007600e4026803f093e08ec4de8bb9178e26e41558bf2809b02fc5998b5f12ea25e4155403b830200241e686c70076060405f80110f8a647402a82770f3500ee0268009002206040a6811b0076060401f801100be0144664929117690146008805f127664740ad403b817e2cbc4b5896f055500260a681810626095c02f87790792044429980510012016c579895b16910026028805f062604441e48011007606040a687c5007e510c029800904d224ec037405180be0c4c08883c9002206040a687c500a200fcc9c944300a601be6c4818680a3017c1898111002205340289939049e034c2ea8b6880a30604189805b00be044424f83c900221ab421b805111ae23549b488971166137490c92df0972559c0b7895309021994077944326c50146189805f24ae0442008c18100be05343e2801100a217241f94051810a02a401f8c0f04060142008c18100be05343e28313010a01bc0548d05007e1334607818d05e2204407388d130a6004201dc18100be05343e28783007601e43ab80a10222030404280a3321202a2060c18100f21d5c05080c100b6017c08885330e7e00ec0a687c5320e47041b083c91616459c1a880e0818301e43ab80a1022200ec0c087c53212017c03c87570142044401d87c5006a060401f85330bba00f45da40a180f21d5c01d818100be05343e287830142030402a803f006a069ccc2815b830200fc02f803d178903063e2814d00be060401d80790f061d5c05080c102b601144ba8979055602fa0adc7c5029a017c0c0803b00f21e0c3ab80a10e7e056c05f83350a660f7c38f40c18eae05b4060805519a224ec1ab416d808a2d7a060c0c1323a2c9a060c53301820d5a050c08500de0284051987d0151056e01f816c80f300ec816405f8f8a05fc02f8079032605343e283130292039c0ad819b0429056e0ad8b7681cf0c4c3e2877d01cd066e18981490d721f141e681a10336076c5b8891d033e32da0d0c3cd0d721f145928c2b177a080c2b08c7f033f1b7c30e80530e19066e0cd8afb17260fac7c4419b923a4e1c46f865b0e0e1b6436f8cb881cf4ae42e584b501ce1c0a0adcdd91a0635e49288c6a80bf1f14363929d0326133403c814d02b64ae42e587030ad6187432f82c9081a60fc387849111725c94ba8805e82b709dc3e286c7253a064c2668455029a066c0ad4079832605343e2803b14e601e436384cd253a056c293819b806a066a03cc7c50076064c2938079006a0c246bc40798a4e17dc01d81930f8a01e44fd415b82b62dda0cdca5b1ae635e466e8a5f0556344203ccb470d7229cc01a915301a60f3403c90191ca2072c3fe91da832b413c8d7419383263bdc0c98a39007e2dda0c9c14d0f8a064c51c803f164a2dc435c831302920ccc0ca8afb15160f2414c934b168e61241c88437089a46c20cac31302920dac47382bf086e1b7c30e8b468327060401f831302b7056c59241818f8a05fe13b8a728183513c060417da5ca2e5a0bbc5330419056e0a4991d166d05363e282b281575cec71e825480a70f1c01f83c901565d44c1781050682014cbb486b90c8e4a74c1a8277325e0112055c3c9078e0534c2180ab055905361e49843028309dcc81413fa67a4892097c3c504290466a0780f882130b1447a401b803615f2083c3e510a1040e3a0833907b2161cc1b953910c221e448d8387082e10543b680f104da) (q (ReplayFast.packedGroup 6 0x301a065c0051b8102de0028bf48157001460a40a9800a2e0a051c0051821026e0028dd2811f00146ef408d800a2f02045c00517b902260028d16810b00145cc4047800a303201bc00516f500b600283d0804300142e785b30065006e00280b70592023c70a400b8f1e12fc49840038baa174c02680470016000c00d8559288602a200dc00517ee05247518bf4801700142ea800b034e26cc0c480470ba22f940428bea800700142ea800b009a17e42f882590a8a000c016801b034e57e417a8390803700142a285d50016069c02685f104b217e401695f905ea15eca5f85d30ba20084092801b0b6a12140028df903660f52010d4bf13660082016d4bf1366047cb908021834a039c6fc4003800a15442ea800b258a5c640d389b3008e01342fa85f90be2174c12c858523a244b48e6817108fe03cc2d888cb111e008428c8517096202aca6890b7023e000c40781a504c20eec02191a104b60d7493b4021876e0ac41a181212341002e0028021008e01342fa85f90be2096407c8ff32292453486d847f0016428c2cf80892285002e0028021009a17e412c85f5229217c48a6847f01f23fcc07490db0baa011c2c2816b00165e32010c0050baa096407c8047009a17d42fc85f10ba61744010802d006e167c344808d0c1a18d4326808b1fc240c4274855d0aaa2f945f5948517d9022e00281af1f7613a45f28beb296a145201bc0050b0a175412c804d0be217e42fa8047004200b40458037221247440d79079333a46ea045d08f216e06bc811999d216100de7a080f301f2022c7f080d50017001405a803726a220040ac800b022e0f9406680cb2976558c6034037800a02d423f88a1006d022e002847f01e63abcbfe8807111e02d401bc5172886028a016c4ef239a66748db4021800a175412c8111008e01342fa85f90be217442c285510a8a02340108651218647c47d484ef239a5e347ba847b08ea47748f28577251e167401681230c92026c1e883d5069207ba010cf410a8a154407c8585019e1674002855101aa06bc0d880f301f200dc80b8667218a41e48e88eaf0136201c3f896fb07aa0b24010919507520c6c2bb808b23bd00de00280f318da11fc2d8978d118e3d647e790b720464d4404d96fb07aa0b3c16490a7215200dc18d82d881ab442487b908f08fe4d7c086810f20625c8c87540cf81aa033c88140d58c6a03540b880ec81ab405c86280d523d103b62d8978d11963f3c11190c0811b03e42c2859f0d1218342778473019e06bc83c808d1f75033e23991091fc202360b885b10446232a023c203000a175412c85d1009a17e42fa8047011a577c2e98153022a452486d859f031a450c2748a171b390236002808d008e01342fc825904520474068408d800a011c12c80f9000a011c02685f904b217540a9942504064482040c00507a9011e00280ef0baa03b416f804d0bea17e42f88259008e167c57e81250d1239340d2997718ae18d404081151106033a023c005008e17540d3804d0bf2174412c814e808f001407785d5034e26cc076804d0bf217c42e985d104b202540008343028604640a38047011a1534559814b05da366a0a5c0050536368c6c586cd02ed02360d381a532ee023400e4047823e011a0a3c0952992051c0234119800a069c2fc85f104b22a740a5811a81df00142ea818901da01342fa85f90be2174c2e8825901de12842e087d3126a250c08c8095008e047ca64923b2ae6616208cc0ab0231053e08d95df2f1e65dc08f95b905c103be00285d504b201342fc85f5015603b42f885d30ba2046404a8047023e53240a4821f0da60fac0cc80ee808f069c1a189b3012a050c36f829f2e320694c00997701ce0c44023830f297e5944137825a82330e4408c91212162047c0e39977022904661c891a122420b84a5f95df1da503be0028d231bbd02ae2cf8afd024a1a245208e4d32ee13a405540eb881e03aa076c00501da01342fa85f90ba6174412c85d502320454077815303a2167c34484ef029e13a43069142829f001464e8ca1194605360c694f281df00142ea8259009a17e42e88119022a03b42fa85d30312069c077859f0d122bf40008a411c9a13a464e8ca11946541c63d40ef800a175402685f904b2174408c80ee81db001402685f90ba209642ea811901da045608a81a70156046e3218e1281571a2405541159fe6054c7f08689045903b600285d104b2175408c804d0bf2174c06480ed0312062c0c681531b3a366c68f9541000224f4a0b8ce681db00142ea82590ba2046402685f90ba603b4344811481db001412c804d0bf264fc00282590baa01342fc85d10232174c0768115881e384a076c1a715fa03b2077c0ef1c2504464d981e681df174c2ea840e81db0f9c11240e78de21bec1c740e1a7ca563430740d181f2054a060c3fb29121ebc49f81c7067502ae57e8d74811303a427488830339013600285d104b217540268089042a030400780aa81830854a5f80c11ce6640c4438c2c8183577c57e8c2c815752fc17340898baa174c2e8808918122f94054c005014740846034089800a175402681a7136606242e985d1010a30544188bea810b174c2e885d524b60214978931d0fa624d4a768901275e028c044923b176d022604a834302860222051c5d10baa48ec5f340898646660c5cb408597da) (ReplayFast.packedGroup 6 0x5340a4953d125647fcc03408f811e059c0c6817130c631720b8c06f02ce05c4c18887882e305c40ba92a128f905d6c4e8afa82e36274581416f82320bd4040406f8ba601bc13b85d702da02bc3e18167016a05cc10a83ad02d713fcac681d882cf059c5cd816b171605b63e180050429019e2e39229088a019c2d099a282d7059c5cd816b17224fac03c416b82ce174c5cd41679726659c5c88ea3171a1d04ab98f77126224ac5c288e523fe0f943b6817d0cb6118a09cc03f015901e603c85db15f62e4c120829d1882005461a40c38be20852056c107018602b40b380e7021e04e425080af07ae176c0698c9911aa218c5e741678bae041a061c0ad071a02b42e985870185052e3e180308273174c0614107871a02b2077d2271262216444840ad8296041c59f80ad165e03bc59892d3166d041e2ed8138815b02b459f8b3701de1d040838b3b02962cc436992ef29062ccc35596891671052e2ec8138820f02b459f86cd027206fc077874112ce258c1aa96dd020e5f8c2418661082a105c0788234827304e405780ad165e08cc2034139967e034c59b80ef0e824bbca3e81b5166624fc49e92b315e223943e7805d01064ebc59c40ad918a1f0c29386bb00be15ac15f86db026e174c09d877f09ce0d7c10a84e70f86017c15480c30efe12c4165814b094e5e6c09c82c70192404c7f190151e76114c7be80ac827b02e439840b5880202be05787c30bb61dfc0c88575016a017a057c5db0f86174c2eb8fa3027a02bc476940f2b1a385a09ec7c304ee3e8c05a8e1123b502be3e185d3037e02bc05a81a681c30eb410a40b98f7202d62eb87c30e5e02d4ab485db017204f4c0b80e0827b077c14740e1853e1b9c3b18327255102e605a85db0e5e55a414f86e70bae1d8cad6978f302e5a0418a40b5816a02e41c895ad292e61a205cc2770f86470205ac7c305fa176cad6827724e61f0c52640af83fe563c7484079810201e202bc11700ae2e9a052c081042901465ac81bf00622ddc057805116ca0aec2898b4e810f501418c938c80a3034c01880a90e82266c4cb86b1093e4fd49f48959126624ac5b78b3f112e23442e8827724ae4f642e082bb0a8206248fb97990ffe41ec34484ff218e577c07097c502d65ff47d8804923b616c48a98b0305fe0c1c465830b014a0772018c0b516ee00c45a780510152034c3a093e916de4fd449588d1093e005c4cd89970ba217e42fa93d90b822d6438e874127d24fd449888e510c624cc44b83e30ede1db45008aad070a5e64bfe82672d8e4522028c031169e2ddc05485d509e101161c88edf027900c630480310baa2ddc5b785d900a25a245be86d916b2128429c85270d7602a43a08775010e24c4495893711ca1354468888131be02fcb268189008901465ac80a90e822e0402886cf038222ea018c60900624ff45be80d30a4e1aec05487412eea4ebc5c08931126e1b64472888131e900c606985270d762ddc304801716de0e3459f878102ce1b64b448b7d037a02fc05c82f50bca00c4b0f8e89067a10ecb8682f32cfa09aa05cc7810171059e3c080d316de02a43a08b810ed2184c51b80bf05ea02e605c833d0bc9021e0548901275e2c0c0438b7c816715440548eef30fe04a448d83c50f9e1caa057c0a90e96627c5bb40878d8602a43a09777064602fc0948b650eb638b4c5040838b8e02ca024c04901061bfc36f83250f46021a041c6df05321e040248371010e13042618066809301240c78325015d01263c0808706e6020c02440afb046059c5be408781522d3c358808711b202bc1e28859017e24c4a894087864a1b7c3c083710d7a021c05f8095078a617402095eb076206ec0c740878d7a02a45a786b1064a1b7c14c87810e9a1e1c498893710b2239444095d30442654cb958557260e4ce2041c3251702184c14c80a90eea23bc47b92cb0f9e215c433816d16ee021c4fa8fe9037e0ffc0c483c525f2295c05f82450e9a0ccc4ab890d071214e404140878f0205b447b886711de215c19286df01a60f8c0b79995050e0be404383c504420a4405f416f848a498c9bd8369017d05b647b886711de215c19287810152143c1eb80af048a498c9bd97d3078a02fa057c8d911f20f1411089fd017d012619286df17022d6436780a9015e05bc67a999501ee0be41e280bf066601245a786b102d905be19286df0d7a0a643c0824524c61914ca9865b0aae063a0b6c74d11f208847a6835280930ccc054874d01a62d643098b77009228dc5b28b6f2eea4ff45be40af864a1b7c14c878107fe02c428792f9043227d41229263052e02bc322865b031d059e32d80a90e922b1a044c931127e51ec3c5405d82ce017468c808907ca2cbc2ec97e3313a2f120b3c05d1a32342c0448ea31a2101763e1805d178a09dc0b38d1080bb174c02e8b2e82cf2534597408f96ee023cab989371102605415a8b7682c3000c069415b8db60d1a0acc1bf0d12384a0a9c40b0852103a002c005040105460028160829f00140ea414b800a4cea089c0050225051e0028efc8287001470a4123800a3802090c005067d0476002898e823300141e94117800a2ffa08ac00517d504460028bae821f00145ba410d800a2c02079c00516d903be0028b3c81db00145b140e9800a2dfa073c00516ad03560028b4c819f00144c940cd800a)))) (q (q (ReplayFast.packedGroup 6 0x4bd402b8bde811b005403f9227125647fc98e408b8116020c2eb931d0289022e00a803524760512042c01500fe1acc2e880450019011e0658114802b005405b8047022e14ec0a74047802a023c06685d102250056085808b0d76053c4a28881127e239404280470f02005404783e50b8e149c3a195a90ede1db405184830cb61b6438583170836027c04685e5067a63cca4d87c8811b15442c2821b000623241c88c7281170214023808f01a6022c0468111019a0e8429c80830ba2045a045c085008e042c045808f07ca56a405180cd043614e408b408b811603347ef814e8223023c3bb896d127a053a042c14d010a023c0aa891d0221055608586b7029e24f4965893f11ca218c04783e50726126406685bd0e2a1c742a085390a660b5a0a7d623011d053608583230d860234069814d10b255f4cd280b6829b023c1f2887b127e10543d392e5062e1b4c05180830a3e608a02dc7c300b5052628e8eab247a2262009c5d500260afa07ad49701e904960929800828f59e4a53834b035904f62f587e8827709f41694137817208c208ac7c30ab1006eb1a801a8217051c04741098e9a0552012c0250a4104061f28db881f7055c07940aba7d252d46d740a7936659c408f822f0dfa1bcc038404f809e10a204fc0fb0605023e00a80aa80ff00bc042407d8d4a65f2033c5f90429015e3e193eb1811013602686d90f861d0460493eb17be1aec29385c72d12303c355804511320e54132809f00ce01ba026c7c303e901160268083008a1e2c49591ff24760584600404d93fe020a022c0af0ba61f0c01a83d700161d043c5892b11a24914069887500f900d63e1800b0ba609dc3e1874101724b7443a8057326e04bc0b34019920201ba006c74100161f0c604800d01061b4ca418c0901061b4c3a086b10d562f6c60180d300c23d449f9400d8dba003435986b117260e545ed400d80161f0c0ae8c0880170034066800b0106175c66a8c088017002c2a880cd0032040c5e54019801a03343a08019181202bc05c92dd07ae09dc5d48087042a2e4c1e2993680331d04cb4400b8292002c0b0800d019a2fe43c7893111ca22cc35b85a7296602549a08bbc801700640b080cd001a2fec0058bf28033003400c80830936058406686b102921e3ca5587d7086e24cc32d865d112e2ff44a484bd0db2142438386bd1722029c069401982c20334006814917f20d34a55865b0fd6300a006c0cd17b60064006804d01a5003660480450bca2fe429386bb0e824ed4c47865b04fe09dc44c810100fe003430785a50b721dac0a489190a6247fc45380350b1a0e04912400d8d76149c44c93b5311e0034961837b09da06a4047404597f21794bec8acd0b8e08742ff84ed0292169c792401997b6149c3a086db0ba604dc698865b0bae0854084810b0ec6592400c804504ee1c0c164816c8217020c5fc865b180a116436788ba8213020c5fc842f1a82300cb248445180a08240a484590211019e7c18bb0808b171c11584d9111a040413885b9079d00562e98117022a02bc1eb87c30db603343bc8539021604ec2d28045002a54ec0338513011a0c5c02381fd12da21e42094045821602e40578401022209dc2e98117019a14e43bc80d30db6022c33c93d9010a23541968045011904ee08585d7010603342e9811702762a5419b84512bee028a09dc65b0ba6045c29c8779015e1b6c05c84010bae044404184a103f6028c33480470e861dc4490891b0c7e25b4042832d011904562e98117016e169c3a285d701060334c2a8337152a2354051845111ca50d4afb410b81a61f0c0d3814f05b9041e5da92d31779020e0418be1022a041c2938bd502762f8ca55810b0d6e2f9a09dc083022a174c0658bec820f04540418be1027a2fb42e98be30b4e041c5ea8fc10cb604ea09ec08301960452085c5a7022a52ac3c78be7126223944049209012a2eda041c10b0b4a04543a0808317aa598490640838d76149c08585b70b72169408a813d17da020c3d48ba30dbe0734385865b1a4a2394044413d8a4e042c2db85b90f86056c0b6410b822a042c5ea813d0f8602bc36d81370a260f5c18b806703fa2f9c2b78418827b2fb4b11810b17aa020e49e87cf127e239408a8741275e50145f380831719042e0838be30ba62fb408a874127ea24dc440893111ca15444da89b107ca1db43b799791b7209b411c4107822a1d049f48be48197018406940b3952e3d7448f409b84ea36e4778811080c31d0404d878912622394001801300c2042cc3f8bf881370ad4047c7a5002e069c056840b0496023c0a4859b21f9023e05681a70f4a005c205824b011e54f449590fd01f247148ff8069023254fc99c809c811f053c87e4051811e034c0838b65016602a41f18741078a2dbc0179405126e220420b85d103fa0142047c08f013647b44a88f048137023c1e2802f011e1d04a028937110224c4472989d0ede000c0a2408f8156032c1f18203082e21ec472987f009a026a037c02f0baa0ad4037807995f6659c57c406f805e0ad458185db005f01e4037808f1606023c0b383eb240e1a440174079811e2bea037c06f011e059c05783d70f8601e40568af7027a175c57a80c9128e1b5c9eb867b0d52142417783171181023e0b3808f00f206343e180af042a017c1d682dc811f059c0b8808f07d6) (q (ReplayFast.packedGroup 6 0x2d42e987c30db6037494d8a4b01be01dc03a8073004e00f4168404189d6002a01ec763026500c634a809f006100be017810c807739f429a403586560462018c4f71e0500b60098010805711240154013801200b41c882770b1100260168391002600fc3c08277000600c401a8009224100d600589f9050e6142004c03f04ee0024005811f32ee194a004c00b0f020b84c13828700120eb455e4031807e233c975982680574c2c2f24013805a0e4417e802b008a00b405f80130dbe0c941ff80308027052c00983592a7e24fc431803b006a09149bd403b8daa3cda01ac14b06b2004ca9f893f10c64dec133865b2a7e24fc47287470ede120ca9f893f10c6556c01a88630dca06fc074887d007603ca01ac3330e8e24f43e7893f10b21ddc080878b051203c433b89572cb20362015c045005a0e4405f8781001600d40a583e5244a24fc49e885910c623943a3876f0eda196c01584830b0a0ccc1c2824510fa00f415f840f0dca3b5c0748b73301e042201ec371064a01f427b818e8057011400b802d07220a643c0803d119e5374393816302ca01ec01585e5067a05cc50d981b02a100f602285e5006a011436e82990f0212b435e8017001600b41c885f906da01044fc840f2e3252a4192803c806b00b401a4045805a1e0436d85db016a175c3e185d30d7a025c00582bf072202fc77490070192039c5a98b550e8228da020c00b0012049407e403b8daa1e9c4a28881127e239408e80cf07d21d1c77887cb08b64824ad285a931c500c60168017072200ec01880291f3a0104cbb87da808300fc1ac91a880771af42fa870a806300b41c8803f006200ec175801705321bfc0209953008a1f6c05881ad2e550116a2480f506b246040368df71d51010632d8391059e09ecaf2823f09b20654c1180d516961d04b6e403b8532653c01d8041077e051cb9e80e280831e0435e8017007a00a4038960e807b0a64ca797d30f021af4124843904f600b411f9823007a0f040d1920b01ee28b431d900b002500f63c086bd2fa60a64ca78249087209ec016823f304618bc01e83ff03da004c96d900a807b0a64ca786bd0f020a1c96d863a80770e44016c2990f0261741e29287025e1af4020803d329e5f4ca47803b1e160a1c02282eb0872018c0168169141e28b2022c299078a2624943403d85320f14943985d064a07c4016c299078a4a1c09b840e802304e40d3802d042a00440568139001600f447e88cf008900f609c803c808b17ac1ba403d8f6e102a00cc605055d00560c18330802300b4033400d80061792005c00b002200340228bc2801b002c0088019002a00343a0803d020e2ed404193e90ba22eea01ec00b00320054006803d01a50046008804580161f0c01ac277326d004601a800b0022006400a877502522fdc00695731262216447282910f96088432d8d4f181e1aac26a80450a72174460040358022006400a8741001a659c75180830f12645c28f8931125623948ff87cb0cb6063c98e9176802301fc01a80470022012c00a86b300d20114042404b802a240449888e50f96196c42c87412a96012cc3f804d17ee574c03582212efe303a026c2e50029012e00a89011262239490487cb0906218c0348c01010a0f9419982892ab61ba402582e2808f00d400a800b00fe240449591ff2c462f0a01ac07f0032002c00a8741006a02bc1eb8401010e2e7201ac07f002202bc00a890112620f5c06d401980d200645e9800b00b50066034800b176600540428019008e027413a80350daa0fd401e81b6803301a400a80191792021403f86b30ba20112023c6df00d20054042800b1766022447287cb0cb60c940c787a30a3e01743588044806b002c0348bb3002a022447287cb2412120c4d289a90e82027413a809b101a5f8c22d98e28033005400580691766022402388e5178e1f2c32d8035127a1f3c00c93af241a2f34180805c806b1e94125892c80170584034803500162f22023c0150b4e1d04b20400b802a01a401a874100162f4cb368bca8017011c00a87c30016175c0224047806a025403480150d521aac35886b3179a017403f922b178e54f449888090ba62f2201ac015008e1f0c2eb821501060f1401a86b300fd011e00a800d0e82015c020821504ee030c2fc804701a6000c8e6912d23a255cc3e780610bca246c4ec89d51802013427395cf0a16304a030cea10029011e00a8057008e085202bc78104ee00541e280d300fe1acc3a0800d0006179402b806101560454109808a80af005400c892b23fe2344499884126d200343a0807f0d66588c600853927d616f4045868b00ae0dea045c01517b603144ff99670106175c5ef4085802a00345e54069802a021404583d90672316c1cd806901a5022e00a8551020502163a0801480af147c36e80150d661aec25292f50b8e303c0a487011015004600a807f0d66015c008800d010a2ff402285d732ce304a042c0150ba602140658c12810b005403f922712622164042806b1815021635b99a48023005403f9227125649141a78011167651d43e18c1280af01fc1a7805700221f0c00a9227126223943e5865b2eea24ac8ff808b263a00545e98085181d022e0238014810b150c0774057810a005403f9227126223943e5865b02be5dd449591ff0d66003404580450bae02346078c010fd6) (ReplayFast.packedGroup 6 0x5c41583b30246048404a878100020024001801b005204ac00687690dba140428181f91ffe4a0c32b401bab0a0012000c00b003a000401040198022004c00b882b000a048cb86975f00e60ad400592fd1c25005e1c880812341004600282b5034d001615a80250bd6005c002801130ba009c0178034802f00b400240118bf20092002c011000a005c08c8143003207a401c4019802e00bc2fc8344802f00bc0138019002e13ea00cc0110232009c3c08005005e006414982e8803309dcb868011010204641a18781000a050c01782b50006262420781c500560b3451695ad08e229b418e4011856a00bc01980050032564435d973b01220adc01194bd2e1a002c008950302a6092c4664019805e006a008c005005e00fc00883bf003200dc70e80398f0203fc4c481c4806f00bc019c277055d006601780330032133a019c011000a0f041a5960f007e0efc3db8131009e26243c0800b2e1a56440e2965f0165001635286a3006600dc01c80050d3a1a5c01e81050b2900f6017803d010204641d7829f008a001434e86970b290116621832e807b001401e802f055e17b4002403d81fe5242002c02f000a006e13b8374800b00f4019869d0d4600bc08c8081075e0a8c1528045063a011c05e84d70036395c00287a30c62005c6694047805e09dc27d4045807a046414f86a50d3a1a8c34b802f2b5a61a4126813d09f500f601980370d4a1a8c01cc01306e2009c0f94033805e009c01c803d008a0a7c1da840f007e02ec1ba81850065011601380390d3a1a5c017840905420bdc09e8206807b1a943518013054d00e61d58409052a046201bc02f006e17ac2fc8a70806f1a7434b802f04ee29c48e280372ea2165408282bd1f7e046201bc02f04ee471453886a50d3a1a8c34b820f049a3812017c277005d00ae01386bb005500be15a8689006e000c013800b01a200bc07c85f70bf21c3c146800d14ea193c31d4037856a1a24005804501a1009615a827700160094001958f014100d61258052805f03e40e740259e5a00d2010d2eb2aed0056017803901ce009c054803d0016005408680470f5a250442580212ab20afa010c039005e009c054810f01ce011c3d68025127e2394250803d001602b43c086df053e012401b86b700b2008405f87cb335204fc32d80c1062e14247bd4025807a009c2f24021805e043c01c80e7008e012401b86df015a1e0414f804b01da009404a86b700b2009c01e800b01520aec9fe821b25b666a409f81fd062e008422e8242809700bc02480370d6e009c05487ad0dbe2514440893f11ca1b4ca04874531d60352024c027005e02a425087ad12821b7c4a28881127e239442c86d30eee005408686110d5e1d0c47d8049009a012c076940932c20352026c02f002a043403580be8097009c01780ad0152086cad480e8808f00f4005802f004e0fec0544039807a002c017802701520fec01e8047031200bc08780ad0016009c0548015021a147c2e882770092012c34b86a5053e0afc36a95411282013401b805101d2015401c80d480a3009c01e86dd015a1e040058015304607e4b7083410a0e3124075404da6d2147c36e80ad0f0200bc00a810d0c221abc3a18a0b01aa63cc161837a809700bc01380a9244a00bc0568781067a035408785d101e614e47ef4049805e03cc29c8027015200f40058015021a04743418285256224fc4a28863117e220407d94e30b1e16ac2d4997914020c7c190871707163c7c3208834808f00bc08785d1005e03cc0139921015100f605685d5005e043c01e8343037e009c0548015021a047406780f307ca011c15f86d5063224543d48247128224fc4a2884b117e239444093290836039409a85a90ee611dc1414047805e043c0798539004e02a4497818911a61764073403d802a0204017810d004e02a41c8891d07ca466c1ff82be807311b4346402f807a00bc0568039002601e2017c5d5015a004c017803d85ca00e601c80ad004e052c01e812f00de2ddc4808741126223943b68d910cb60afc36f98b32cd206242c08b4e807b009c01c80ad007a525c024840e807b002c01383e3005e266c4cb814b007208544808931126e239444080510e821dbc3b6855108b616942418417082a07f4102831f045e1f7c28f862a807302b4009814b0149005600980ac80130ad400494bf0029007e1dc852a802b17d410a4009856a002c2fa97910bee00243448c2c801302bc15a80030012007cbeb40098bea17dc0a04007807e009c00680110f020ee419e86dd0a3e09dc1d6803f258a001c0099803001246d400a85f90b2a29842bd948d0c5a00e2004c0110f020ee419e803f0026600c13b83d700160894467811f0079001e00883ad00ce002401f80110f025e2c13b8feb000e047cb7098010582029a003c00724f23822022c17b303d01066218a290e1d00f6cbb811a806b06fc06383631c89009e2ed8035017209dc00980af0ba6009c0fb8abf02de4682013c7c3008a00f401a8027008101163e180af297e085201ec03500261f0c05a85f7305e5d441a08aa3007a5c6496284ba807b1f0c01a80b50ba6563c13b85d702d6002a01ac5d30f8602bc36d877f04ee1ee401a85f7080e3ed402f4035834e02b401e85ef0022025409380ad001600d47048287016500f6307852d0a4e0fe472240278bae))) (q (ReplayFast.packedGroup 3 0x2040334003801200440098003010209dc8d040038022004c15a85f70bf21c3c0048007000a0d0c18e809900060ad401385f90d6e4e542f240098bee17e4003801104220d0c02094c4800f00140bd81e109ca09dc2fc800b000a003c4bf4001804e09dc15a800b000e0014000811f00360562003c40b0002001400f89b3023e0eb41db801300122624b8c81a500860e3c003826f0d6e0192004c0e1000900060088781000a004c00b80092b5a56ecbaf8feb044a048c1d98365056a002ca13800127ee00ec04980d70a3e0db400d813b258a1adc09695ef143608bc37d86f51bea07242304009856a004400c80050026) (q (ReplayFast.packedGroup 1 0x140f08011000a001c0048013001620ac1d985f70bf20d0c020831d0006041402280950dbe00440098781302e08f435b964925b6016401883148017) (ReplayFast.packedGroup 0 0x540008011000a000c1d680668007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39969 : (runProg 6 (evenMask 217) (s39969,get4 s39969 0) p39969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h46 h60 h64 h78 h91 h96 h109 h111 h112 h120 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s39969 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,(R Z6983 u28 28),(R u1 Z4 1)⟩,⟨Z760,Z4190,Z760,Z760⟩,⟨Z1594,Z5028,Z1594,Z1594⟩,⟨(R u112 Z2494 112),Z6002,(R u112 Z2494 112),(R u112 Z2494 112)⟩⟩,⟨⟨Z175,Z3619,(R Z7177 u28 28),Z175⟩,⟨(R u68 Z1016 68),Z4554,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),Z5207,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),(R Z6305 u28 28),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3805,(R Z7373 u46 46),(R u68 Z372 68)⟩,⟨Z1164,(R Z4766 u78 78),Z1164,Z1164⟩,⟨(R u111 Z2018 111),(R Z5395 u109 109),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u120 Z2903 120),Z6594,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4016 u78 78),(R Z7634 u28 28),(R u68 Z589 68)⟩,⟨(R u27 Z1353 27),(R Z4897 u78 78),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2187,Z5707,Z2187,Z2187⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6820,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3467,Z7048,(R u65 Z27 65)⟩,⟨Z864,Z4274,Z864,Z864⟩,⟨(R u65 Z1689 65),Z5072,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2573,(R Z6086 u46 46),Z2573,Z2573⟩⟩,⟨⟨Z237,Z3689,Z7197,Z237⟩,⟨(R u117 Z1065 117),(R Z4632 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),Z5266,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),Z6378,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3862,(R (R Z7440 u28 28) u46 46),(R u65 Z421 65)⟩,⟨(R u32 Z1196 32),(R Z4789 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u120 Z2066 120),Z5536,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2930 121),(R Z6685 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z639,Z4056,(R (R (R Z7693 u28 28) u30 30) u46 46),Z639⟩,⟨(R Z1470 u30 30),Z4925,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2234 111),Z5742,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3208,(R Z6859 u46 46),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3531,(R Z7078 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z915,Z4386,Z915,Z915⟩,⟨Z1749,(R Z5130 u109 109),Z1749,Z1749⟩,⟨Z2623,(R Z6166 u64 64),Z2623,Z2623⟩⟩,⟨⟨Z281,Z3721,(R Z7274 u46 46),Z281⟩,⟨Z1108,Z4702,Z1108,Z1108⟩,⟨Z1951,Z5301,Z1951,Z1951⟩,⟨(R u117 Z2785 117),Z6474,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z464,Z3884,Z7469,Z464⟩,⟨(R u57 Z1254 57),(R Z4838 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2102 57),(R Z5561 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z6738 u30 30),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z706,Z4086,(R (R (R Z7729 u28 28) u46 46) u64 64),Z706⟩,⟨Z1498,Z4950,Z1498,Z1498⟩,⟨(R (R Z2319 u46 46) u47 47),Z5788,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u112 Z3293 112),Z6902,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3574,(R (R Z7127 u28 28) u64 64),(R u68 Z159 68)⟩,⟨Z970,Z4489,Z970,Z970⟩,⟨Z1790,Z5159,Z1790,Z1790⟩,⟨(R u60 Z2675 60),(R Z6249 u28 28),(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨Z334,Z3775,(R Z7339 u46 46),Z334⟩,⟨Z1132,(R Z4742 u78 78),Z1132,Z1132⟩,⟨Z1974,Z5362,Z1974,Z1974⟩,⟨(R u117 Z2843 117),(R (R Z6518 u28 28) u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z3988 u78 78),(R (R Z7521 u28 28) u64 64),(R Z543 u91 91)⟩,⟨Z1320,(R Z4863 u78 78),Z1320,Z1320⟩,⟨(R Z2159 u46 46),Z5666,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2998 u124 124),Z6770,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u111 Z735 111),Z4134,(R (R Z7814 u46 46) u64 64),(R u111 Z735 111)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5002,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R u111 Z2446 111),Z5856,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3357,(R Z6928 u46 46),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3428,(R Z6992 u30 30),(R u1 Z11 1)⟩,⟨(R u32 Z772 32),Z4214,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5035 u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u112 Z2498 112),Z6022,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3641,Z7181,(R u1 Z186 1)⟩,⟨(R u53 Z1032 53),Z4570,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),Z5226,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2734 53),Z6314,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3830,(R Z7388 u46 46),(R u68 Z379 68)⟩,⟨Z1175,(R Z4772 u78 78),Z1175,Z1175⟩,⟨Z2030,Z5417,Z2030,Z2030⟩,⟨(R u120 Z2907 120),Z6630,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z599,(R Z4026 u78 78),(R (R Z7651 u30 30) u64 64),Z599⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z4907,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2198,Z5712,Z2198,Z2198⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6830 u28 28),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,(R Z7058 u30 30),(R u65 Z31 65)⟩,⟨Z882,Z4290,Z882,Z882⟩,⟨(R u65 Z1700 65),Z5079,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,Z6106,Z2582,Z2582⟩⟩,⟨⟨Z249,Z3694,(R Z7234 u46 46),Z249⟩,⟨Z1076,(R Z4644 u109 109),Z1076,Z1076⟩,⟨(R u117 Z1907 117),Z5271,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,Z6402,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z428 65),Z3868,(R Z7447 u30 30),(R u65 Z428 65)⟩,⟨(R u120 Z1218 120),(R Z4794 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u120 Z2072 120),Z5542,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2934 121),(R (R Z6698 u46 46) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4067,(R (R Z7701 u28 28) u46 46),(R (R Z649 u78 78) u109 109)⟩,⟨Z1474,(R Z4929 u109 109),Z1474,Z1474⟩,⟨(R u60 Z2250 60),(R Z5753 u109 109),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3233 u59 59) u64 64),(R Z6870 u46 46),(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3538,(R Z7094 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z924,Z4398,Z924,Z924⟩,⟨Z1761,Z5139,Z1761,Z1761⟩,⟨Z2645,Z6182,Z2645,Z2645⟩⟩,⟨⟨Z301,Z3727,Z7293,Z301⟩,⟨Z1116,Z4708,Z1116,Z1116⟩,⟨Z1959,Z5328,Z1959,Z1959⟩,⟨(R u117 Z2789 117),Z6486,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z482,Z3919,(R Z7475 u46 46),Z482⟩,⟨(R u121 Z1279 121),(R Z4843 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z5575,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2951 57),Z6743,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z711,Z4098,(R (R Z7744 u30 30) u46 46),Z711⟩,⟨Z1535,Z4970,Z1535,Z1535⟩,⟨(R u112 Z2386 112),Z5802,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3319,Z6909,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3589,(R Z7141 u46 46),(R u68 Z163 68)⟩,⟨(R u4 Z982 4),Z4510,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,(R Z5170 u109 109),Z1815,Z1815⟩,⟨(R u120 Z2693 120),Z6260,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3782,(R Z7348 u28 28),(R u4 Z341 4)⟩,⟨Z1146,(R Z4749 u78 78),Z1146,Z1146⟩,⟨Z1984,Z5367,Z1984,Z1984⟩,⟨(R u117 Z2848 117),(R (R Z6529 u28 28) u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3996 u78 78),(R Z7566 u64 64),(R u4 Z551 4)⟩,⟨Z1327,(R Z4870 u78 78),Z1327,Z1327⟩,⟨Z2169,(R Z5672 u109 109),Z2169,Z2169⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6778 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u111 Z741 111),Z4150,(R Z7823 u46 46),(R u111 Z741 111)⟩,⟨(R u32 Z1562 32),Z5007,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 (R u111 Z2482 111) 112),Z5958,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3376,(R Z6936 u30 30),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R Z7008 u64 64),(R u1 Z18 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4230,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 Z1614 32),Z5049,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6038,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3651,(R Z7187 u64 64),(R u65 Z208 65)⟩,⟨(R u53 Z1043 53),Z4587,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),Z5234,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),Z6330,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3839,(R Z7422 u64 64),(R u1 Z392 1)⟩,⟨Z1179,(R (R Z4776 u78 78) u109 109),Z1179,Z1179⟩,⟨(R Z2052 u48 48),(R Z5524 u109 109),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u120 Z2911 120),(R Z6650 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z607,(R Z4042 u78 78),(R Z7672 u64 64),Z607⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z4912,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2216 111),Z5719,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3197,(R (R Z6838 u28 28) u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3491,(R Z7064 u46 46),Z35⟩,⟨Z895,Z4309,Z895,Z895⟩,⟨Z1718,Z5105,Z1718,Z1718⟩,⟨Z2602,Z6142,Z2602,Z2602⟩⟩,⟨⟨Z254,Z3708,(R (R Z7244 u28 28) u46 46),Z254⟩,⟨(R Z1097 u30 30),(R Z4648 u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1924,Z5279,Z1924,Z1924⟩,⟨(R u53 Z2761 53),Z6422,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z440,Z3876,Z7455,Z440⟩,⟨Z1235,(R Z4815 u78 78),Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z5549,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2939 121),Z6714,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z654,Z4077,(R (R Z7711 u28 28) u64 64),Z654⟩,⟨Z1479,Z4936,Z1479,Z1479⟩,⟨(R Z2264 u48 48),(R Z5762 u109 109),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u111 Z3243 111),(R (R Z6880 u46 46) u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3548,(R Z7114 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z940,Z4420,Z940,Z940⟩,⟨Z1765,Z5147,Z1765,Z1765⟩,⟨Z2658,Z6214,Z2658,Z2658⟩⟩,⟨⟨Z306,Z3733,Z7298,Z306⟩,⟨Z1122,Z4732,Z1122,Z1122⟩,⟨Z1965,Z5334,Z1965,Z1965⟩,⟨(R u53 Z2819 53),(R (R Z6493 u28 28) u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z492 u78 78),(R Z3978 u78 78),(R Z7484 u46 46),(R Z492 u78 78)⟩,⟨Z1296,(R Z4849 u78 78),Z1296,Z1296⟩,⟨Z2136,Z5586,Z2136,Z2136⟩,⟨(R u57 Z2955 57),Z6748,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z719,Z4115,(R (R Z7759 u30 30) u46 46),Z719⟩,⟨(R (R Z1549 u78 78) u96 96),Z4977,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2432 111) 112),Z5810,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3333,(R Z6916 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3595,(R Z7154 u46 46),(R u68 Z167 68)⟩,⟨(R u68 Z1002 68),Z4518,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),Z5182,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2705 120),(R Z6278 u46 46),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3787,(R Z7354 u30 30),(R u4 Z351 4)⟩,⟨Z1154,(R Z4754 u78 78),Z1154,Z1154⟩,⟨(R Z2003 u47 47),(R Z5374 u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2894 120),(R Z6550 u30 30),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4004 u78 78),(R Z7580 u28 28),(R u4 Z564 4)⟩,⟨Z1332,(R (R Z4877 u78 78) u109 109),Z1332,Z1332⟩,⟨Z2179,Z5679,Z2179,Z2179⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),Z6784,(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩⟩,⟨⟨(R u111 Z747 111),(R Z4160 u109 109),(R Z7833 u46 46),(R u111 Z747 111)⟩,⟨(R u27 Z1566 27),(R Z5013 u109 109),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u112 (R u111 Z2486 111) 112),Z5974,(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,⟨Z3386,Z6940,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R (R Z7033 u46 46) u64 64),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z4258,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5064,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6058 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3677,Z7193,(R u65 Z218 65)⟩,⟨(R u117 Z1058 117),Z4604,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,Z5258,Z1871,Z1871⟩,⟨(R u117 Z2742 117),(R Z6346 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3858,(R (R Z7434 u28 28) u30 30),(R u1 Z404 1)⟩,⟨(R u32 Z1184 32),(R Z4783 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2056 u48 48) u56 56),Z5531,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2926 57),(R Z6670 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z619,(R Z4046 u78 78),(R (R Z7684 u46 46) u64 64),Z619⟩,⟨(R (R Z1446 u96 96) u124 124),Z4919,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u111 Z2226 111),(R Z5727 u109 109),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3204,(R (R Z6844 u30 30) u46 46),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3505,(R Z7072 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨Z908,Z4378,Z908,Z908⟩,⟨Z1734,Z5113,Z1734,Z1734⟩,⟨Z2609,(R Z6154 u46 46),Z2609,Z2609⟩⟩,⟨⟨(R Z276 u78 78),Z3715,(R (R Z7256 u30 30) u64 64),(R Z276 u78 78)⟩,⟨(R Z1102 u30 30),Z4689,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1945 u46 46),(R Z5287 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6442,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z456,Z3880,Z7463,Z456⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4820 u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u57 Z2095 57),Z5554,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),(R Z6727 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4081,(R (R Z7722 u28 28) u64 64),(R (R Z676 u30 30) u46 46)⟩,⟨Z1487,Z4942,Z1487,Z1487⟩,⟨(R u112 Z2281 112),Z5777,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u111 Z3256 111),Z6886,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3566,(R Z7120 u28 28),(R u4 Z153 4)⟩,⟨Z966,Z4480,Z966,Z966⟩,⟨Z1782,Z5152,Z1782,Z1782⟩,⟨Z2665,(R Z6230 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z329,Z3739,Z7302,Z329⟩,⟨Z1126,(R Z4737 u78 78),Z1126,Z1126⟩,⟨Z1970,Z5353,Z1970,Z1970⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6498 u28 28),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z515,(R Z3982 u78 78),(R Z7501 u28 28),Z515⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4858 u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2150,Z5661,Z2150,Z2150⟩,⟨(R u121 Z2979 121),(R Z6760 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z730 u47 47),Z4119,(R Z7787 u46 46),(R Z730 u47 47)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z4993,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z5827 u109 109),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3351,Z6923,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3615,(R Z7163 u46 46),(R u68 Z171 68)⟩,⟨(R u68 Z1010 68),(R Z4524 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z5196,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z6294,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3799,(R (R Z7361 u30 30) u64 64),(R u68 Z365 68)⟩,⟨Z1158,(R Z4759 u78 78),Z1158,Z1158⟩,⟨(R u111 Z2008 111),(R Z5382 u109 109),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u120 Z2899 120),(R (R Z6566 u30 30) u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4011 u78 78),(R Z7601 u46 46),(R u68 Z581 68)⟩,⟨Z1337,(R Z4889 u78 78),Z1337,Z1337⟩,⟨Z2183,(R Z5686 u109 109),Z2183,Z2183⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6792 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u111 Z751 111),Z4170,(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u27 Z1571 27),(R Z5021 u109 109),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u112 (R u111 Z2490 111) 112),(R Z5986 u28 28),(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,⟨Z3413,(R Z6970 u64 64),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R Z6986 u28 28),(R u1 Z5 1)⟩,⟨(R u32 Z761 32),Z4198,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1595,(R Z5030 u109 109),Z1595,Z1595⟩,⟨(R u112 Z2495 112),Z6006,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3620,(R Z7178 u30 30),(R u1 Z176 1)⟩,⟨Z1023,(R Z4558 u109 109),Z1023,Z1023⟩,⟨(R u4 Z1838 4),Z5223,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),(R Z6306 u28 28),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3806,(R Z7379 u46 46),(R u68 Z373 68)⟩,⟨Z1165,(R Z4767 u78 78),Z1165,Z1165⟩,⟨(R u111 Z2021 111),(R Z5396 u109 109),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u120 Z2904 120),(R Z6614 u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4018 u78 78) u109 109),(R (R Z7639 u28 28) u46 46),(R u68 Z590 68)⟩,⟨(R u27 Z1358 27),(R Z4903 u78 78),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2188,Z5708,Z2188,Z2188⟩,⟨Z3158,(R Z6825 u46 46),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3469,(R Z7049 u46 46),(R u65 Z28 65)⟩,⟨Z873,Z4275,Z873,Z873⟩,⟨(R u65 Z1692 65),Z5076,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6094,Z2576,Z2576⟩⟩,⟨⟨Z243,Z3690,(R Z7198 u46 46),Z243⟩,⟨(R u117 Z1067 117),(R Z4641 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1891 53),Z5267,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2750 117),(R Z6386 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3863,(R (R Z7443 u28 28) u64 64),(R u65 Z422 65)⟩,⟨(R Z1205 u56 56),(R Z4790 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u112 Z2067 112),Z5537,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2931 121),(R Z6686 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4060,(R (R Z7695 u28 28) u30 30),(R Z646 u78 78)⟩,⟨(R Z1471 u30 30),Z4926,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2239,Z5745,Z2239,Z2239⟩,⟨Z3209,(R Z6862 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z88,Z3533,(R Z7081 u64 64),Z88⟩,⟨Z916,Z4388,Z916,Z916⟩,⟨Z1750,Z5132,Z1750,Z1750⟩,⟨(R Z2634 u59 59),Z6170,(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨Z290,Z3722,(R Z7279 u46 46),Z290⟩,⟨Z1110,Z4705,Z1110,Z1110⟩,⟨Z1952,Z5302,Z1952,Z1952⟩,⟨(R u117 Z2786 117),(R Z6477 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z466,Z3885,(R Z7470 u46 46),Z466⟩,⟨(R u121 Z1268 121),(R Z4839 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2105,(R Z5564 u109 109),Z2105,Z2105⟩,⟨(R u60 (R u57 Z2948 57) 60),Z6739,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z707,Z4088,(R (R Z7732 u28 28) u64 64),Z707⟩,⟨Z1499,Z4951,Z1499,Z1499⟩,⟨(R Z2320 u46 46),(R Z5790 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z6906 u28 28),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3575,(R Z7128 u30 30),(R u68 Z160 68)⟩,⟨(R u4 Z973 4),Z4490,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,Z5163,Z1808,Z1808⟩,⟨(R u60 Z2680 60),(R Z6250 u28 28),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u4 Z335 4),Z3776,(R Z7342 u64 64),(R u4 Z335 4)⟩,⟨Z1134,(R (R Z4743 u78 78) u109 109),Z1134,Z1134⟩,⟨Z1975,Z5363,Z1975,Z1975⟩,⟨(R u117 Z2844 117),(R (R Z6519 u28 28) u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z544 u91 91),(R Z3993 u78 78),(R Z7535 u46 46),(R Z544 u91 91)⟩,⟨Z1322,(R Z4866 u78 78),Z1322,Z1322⟩,⟨(R Z2161 u46 46),Z5667,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3036 121),Z6773,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z737,Z4142,(R Z7817 u64 64),Z737⟩,⟨(R u32 (R u27 Z1559 27) 32),Z5003,(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩,⟨(R u111 Z2447 111),Z5862,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3359,(R Z6931 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3430,(R (R Z6997 u30 30) u46 46),(R u1 Z12 1)⟩,⟨(R Z780 u48 48),Z4218,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5042,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u112 Z2499 112),(R Z6026 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3642,Z7182,(R u65 Z202 65)⟩,⟨(R u53 Z1033 53),Z4582,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1854 68),(R Z5227 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),Z6316,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z384,Z3833,(R Z7391 u64 64),Z384⟩,⟨Z1176,(R Z4773 u78 78),Z1176,Z1176⟩,⟨Z2031,Z5521,Z2031,Z2031⟩,⟨(R u120 Z2908 120),Z6634,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z602,(R Z4028 u78 78),(R Z7656 u46 46),Z602⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z4909,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R (R Z2210 u47 47) u59 59),Z5715,(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6831 u28 28),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3475,Z7059,(R u65 Z32 65)⟩,⟨Z885,Z4294,Z885,Z885⟩,⟨(R u65 Z1703 65),(R Z5080 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6110,Z2585,Z2585⟩⟩,⟨⟨Z250,Z3696,(R Z7237 u64 64),Z250⟩,⟨Z1077,(R Z4645 u109 109),Z1077,Z1077⟩,⟨(R u117 Z1909 117),Z5275,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),(R Z6406 u28 28),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3873,(R Z7448 u30 30),(R u65 Z430 65)⟩,⟨(R u120 Z1221 120),(R Z4797 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z5543 u109 109),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u121 Z2936 121),(R (R Z6699 u46 46) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4068,(R (R Z7704 u28 28) u64 64),(R (R Z650 u78 78) u109 109)⟩,⟨Z1475,Z4931,Z1475,Z1475⟩,⟨(R u60 Z2252 60),Z5755,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R (R Z3234 u47 47) u59 59) u64 64),(R Z6873 u64 64),(R (R (R Z3234 u47 47) u59 59) u64 64),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3540,(R Z7106 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u27 Z926 27),Z4414,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1762,(R Z5140 u109 109),Z1762,Z1762⟩,⟨Z2647,(R Z6190 u28 28),Z2647,Z2647⟩⟩,⟨⟨Z302,Z3729,Z7294,Z302⟩,⟨Z1117,Z4729,Z1117,Z1117⟩,⟨Z1961,Z5329,Z1961,Z1961⟩,⟨Z2806,(R Z6489 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z487 u78 78),Z3967,(R Z7478 u64 64),(R Z487 u78 78)⟩,⟨(R u121 Z1280 121),(R Z4844 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z5576,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),(R Z6744 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z713,Z4104,(R (R Z7747 u30 30) u64 64),Z713⟩,⟨Z1544,(R Z4971 u109 109),Z1544,Z1544⟩,⟨(R u112 Z2388 112),Z5805,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3323,Z6910,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3591,(R Z7144 u64 64),(R u68 Z164 68)⟩,⟨(R u4 Z986 4),Z4511,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,(R Z5171 u109 109),Z1816,Z1816⟩,⟨(R u120 Z2698 120),Z6266,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z345 4),Z3783,(R (R Z7349 u28 28) u46 46),(R u4 Z345 4)⟩,⟨Z1150,(R Z4750 u78 78),Z1150,Z1150⟩,⟨Z1990,Z5371,Z1990,Z1990⟩,⟨(R u120 Z2890 120),(R (R Z6530 u28 28) u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4001 u78 78),(R Z7574 u46 46),(R u4 Z555 4)⟩,⟨Z1328,(R Z4871 u78 78),Z1328,Z1328⟩,⟨Z2173,Z5674,Z2173,Z2173⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),Z6781,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u111 Z744 111),Z4151,(R Z7826 u64 64),(R u111 Z744 111)⟩,⟨(R u32 Z1563 32),Z5010,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u112 (R u111 Z2483 111) 112),Z5962,(R u112 (R u111 Z2483 111) 112),(R u112 (R u111 Z2483 111) 112)⟩,⟨Z3378,Z6937,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R Z7021 u64 64),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z4246,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R (R Z1627 u28 28) u30 30) 32),Z5050,(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u32 (R (R Z1627 u28 28) u30 30) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6042,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3671,Z7189,(R u65 Z212 65)⟩,⟨Z1044,(R Z4590 u109 109),Z1044,Z1044⟩,⟨(R u68 Z1862 68),Z5248,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),(R Z6334 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3840,Z7425,(R u1 Z395 1)⟩,⟨Z1180,(R Z4778 u78 78),Z1180,Z1180⟩,⟨(R Z2053 u56 56),Z5526,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2916 57),Z6654,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z609,(R Z4043 u78 78),(R Z7677 u64 64),Z609⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z4913 u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2220 111),Z5723,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3200,(R Z6839 u30 30),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3495,(R Z7067 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z897,Z4310,Z897,Z897⟩,⟨Z1723,Z5106,Z1723,Z1723⟩,⟨Z2605,Z6146,Z2605,Z2605⟩⟩,⟨⟨Z264,Z3710,(R (R Z7247 u28 28) u64 64),Z264⟩,⟨(R Z1098 u30 30),Z4674,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1928,Z5283,Z1928,Z1928⟩,⟨(R u53 Z2762 53),Z6426,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z446,Z3877,(R Z7457 u46 46),Z446⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4816 u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u57 Z2089 57),Z5550,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2940 121),Z6715,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z657,Z4078,(R (R Z7714 u28 28) u46 46),Z657⟩,⟨Z1481,Z4938,Z1481,Z1481⟩,⟨(R u112 Z2269 112),(R Z5766 u109 109),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3244,(R Z6883 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3550,(R Z7117 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z950,Z4470,Z950,Z950⟩,⟨Z1770,Z5148,Z1770,Z1770⟩,⟨Z2660,(R Z6218 u46 46),Z2660,Z2660⟩⟩,⟨⟨Z321,Z3735,Z7299,Z321⟩,⟨Z1123,(R Z4733 u78 78),Z1123,Z1123⟩,⟨Z1966,Z5335,Z1966,Z1966⟩,⟨(R u53 Z2820 53),(R (R Z6494 u28 28) u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z493,(R Z3979 u78 78),(R (R Z7485 u46 46) u64 64),Z493⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4850 u78 78),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2138,Z5653,Z2138,Z2138⟩,⟨(R u57 Z2956 57),Z6749,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z722,Z4116,(R (R (R Z7765 u30 30) u46 46) u64 64),Z722⟩,⟨(R (R Z1550 u78 78) u96 96),Z4978,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2433 111) 112),Z5816,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3337,Z6917,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3596,(R Z7157 u64 64),(R u68 Z168 68)⟩,⟨(R u68 Z1004 68),Z4519,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),Z5186,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2716 u124 124),(R Z6280 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3789,(R Z7356 u30 30),(R u4 Z352 4)⟩,⟨Z1155,(R Z4756 u78 78),Z1155,Z1155⟩,⟨Z2004,Z5376,Z2004,Z2004⟩,⟨(R u120 Z2895 120),(R (R Z6554 u30 30) u46 46),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4008 u78 78),(R Z7586 u28 28),(R u68 Z574 68)⟩,⟨Z1333,(R (R Z4878 u78 78) u109 109),Z1333,Z1333⟩,⟨Z2180,(R Z5681 u109 109),Z2180,Z2180⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),Z6787,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z748,Z4165,(R Z7838 u46 46),Z748⟩,⟨Z1568,Z5015,Z1568,Z1568⟩,⟨(R u112 (R u111 Z2487 111) 112),Z5978,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3388,(R Z6942 u46 46),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R Z7036 u64 64),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),Z4266,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5065 u109 109),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6074,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3683,Z7194,(R u65 Z219 65)⟩,⟨(R u117 Z1059 117),Z4614,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1874 53),Z5259,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),Z6350,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3859,(R Z7435 u28 28),(R u1 Z405 1)⟩,⟨(R u32 Z1187 32),(R Z4785 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 Z2058 112),Z5532,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2927 57),(R Z6673 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z620,(R Z4047 u78 78),(R (R Z7688 u28 28) u30 30),Z620⟩,⟨Z1447,Z4920,Z1447,Z1447⟩,⟨(R u111 Z2228 111),(R Z5730 u109 109),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3205,(R (R Z6847 u30 30) u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3521,Z7073,(R u68 (R u65 Z62 65) 68)⟩,⟨Z911,Z4380,Z911,Z911⟩,⟨Z1743,Z5127,Z1743,Z1743⟩,⟨Z2610,(R Z6156 u46 46),Z2610,Z2610⟩⟩,⟨⟨Z277,Z3716,Z7259,Z277⟩,⟨Z1103,Z4690,Z1103,Z1103⟩,⟨(R Z1948 u46 46),(R Z5290 u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6446 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z459,Z3881,(R Z7464 u46 46),Z459⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z4821 u78 78),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u57 Z2097 57),Z5557,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2944 121),(R Z6730 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4082,(R (R Z7723 u28 28) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1495,Z4943,Z1495,Z1495⟩,⟨(R Z2292 u124 124),Z5778,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u111 Z3257 111),(R Z6897 u46 46),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3568,(R Z7122 u28 28),(R u4 Z154 4)⟩,⟨(R Z967 u91 91),(R Z4481 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,Z5155,Z1787,Z1787⟩,⟨Z2666,Z6234,Z2666,Z2666⟩⟩,⟨⟨Z330,Z3741,(R Z7303 u46 46),Z330⟩,⟨Z1127,(R Z4739 u78 78),Z1127,Z1127⟩,⟨Z1971,Z5354,Z1971,Z1971⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6510 u28 28),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z526,(R Z3983 u78 78),(R Z7511 u64 64),Z526⟩,⟨Z1315,(R Z4859 u78 78),Z1315,Z1315⟩,⟨Z2151,Z5662,Z2151,Z2151⟩,⟨(R u121 Z2980 121),Z6764,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z731 u47 47),Z4120,(R (R Z7793 u46 46) u64 64),(R Z731 u47 47)⟩,⟨(R u32 Z1555 32),(R Z4994 u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z5830 u109 109),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3352,Z6924,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3616,(R (R Z7169 u46 46) u64 64),(R u68 Z172 68)⟩,⟨(R u68 Z1012 68),Z4530,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z5197,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z6298,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3800,Z7364,(R u68 Z366 68)⟩,⟨Z1160,(R (R Z4760 u78 78) u109 109),Z1160,Z1160⟩,⟨Z2010,Z5388,Z2010,Z2010⟩,⟨(R u120 Z2900 120),(R Z6585 u46 46),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4012 u78 78),(R Z7604 u64 64),(R u68 Z583 68)⟩,⟨Z1338,(R Z4892 u78 78),Z1338,Z1338⟩,⟨Z2184,Z5697,Z2184,Z2184⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6795 u28 28),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z752,Z4181,Z752,Z752⟩,⟨(R u27 Z1572 27),Z5023,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u112 Z2491 112),(R Z5990 u30 30),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3415,(R Z6978 u46 46),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3425,(R (R Z6988 u28 28) u46 46),(R u1 Z7 1)⟩,⟨(R u32 Z766 32),Z4206,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1599,(R Z5031 u109 109),Z1599,Z1599⟩,⟨(R u112 Z2496 112),Z6010,(R u112 Z2496 112),(R u112 Z2496 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3635,Z7179,(R u1 Z180 1)⟩,⟨(R u53 Z1027 53),Z4565,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),Z5224,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),(R Z6310 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3809,(R Z7382 u64 64),(R u68 Z377 68)⟩,⟨Z1169,(R Z4768 u78 78),Z1169,Z1169⟩,⟨(R u111 Z2023 111),Z5407,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u120 Z2905 120),Z6622,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4019 u78 78) u109 109),(R (R Z7642 u28 28) u64 64),(R u68 Z592 68)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z4904,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2189,(R Z5709 u109 109),Z2189,Z2189⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6828 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3470,Z7053,(R u65 Z29 65)⟩,⟨Z877,Z4278,Z877,Z877⟩,⟨(R u65 Z1694 65),Z5077,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2579,(R Z6098 u64 64),Z2579,Z2579⟩⟩,⟨⟨Z244,Z3691,(R Z7201 u64 64),Z244⟩,⟨(R u117 Z1069 117),(R Z4642 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),Z5268,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),Z6394,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3864,(R Z7444 u30 30),(R u65 Z424 65)⟩,⟨(R u120 Z1212 120),(R (R Z4791 u78 78) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2068 120),Z5540,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2932 121),(R Z6688 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4065,(R (R (R Z7696 u28 28) u30 30) u64 64),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1472 u30 30),Z4927,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2242,Z5746,Z2242,Z2242⟩,⟨Z3211,(R Z6865 u46 46),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3534,(R Z7084 u28 28),(R u4 (R u1 Z89 1) 4)⟩,⟨Z917,(R Z4390 u109 109),Z917,Z917⟩,⟨Z1755,Z5137,Z1755,Z1755⟩,⟨(R Z2635 u59 59),Z6174,(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨Z291,Z3724,(R Z7283 u46 46),Z291⟩,⟨Z1113,Z4706,Z1113,Z1113⟩,⟨Z1954,Z5306,Z1954,Z1954⟩,⟨(R u117 Z2787 117),(R Z6478 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z470,Z3886,(R Z7473 u64 64),Z470⟩,⟨(R u121 Z1270 121),(R Z4840 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),(R Z5565 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6740,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨Z708,(R Z4090 u109 109),(R (R Z7737 u30 30) u46 46),Z708⟩,⟨Z1531,Z4967,Z1531,Z1531⟩,⟨(R Z2321 u47 47),(R Z5794 u109 109),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u120 (R u112 Z3304 112) 120),(R Z6907 u30 30),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3577,(R (R Z7133 u30 30) u46 46),(R u68 Z161 68)⟩,⟨(R u4 Z976 4),Z4506,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,Z5164,Z1813,Z1813⟩,⟨(R u60 Z2681 60),(R Z6254 u30 30),(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u4 Z339 4),Z3778,(R (R Z7343 u28 28) u30 30),(R u4 Z339 4)⟩,⟨Z1135,(R Z4745 u78 78),Z1135,Z1135⟩,⟨Z1976,Z5364,Z1976,Z1976⟩,⟨(R u117 Z2845 117),(R (R Z6520 u28 28) u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z545 u91 91),(R Z3994 u78 78),(R Z7542 u46 46),(R Z545 u91 91)⟩,⟨Z1325,(R Z4867 u78 78),Z1325,Z1325⟩,⟨Z2164,Z5670,Z2164,Z2164⟩,⟨(R u121 Z3037 121),Z6774,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z739,Z4146,(R Z7819 u46 46),Z739⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z5004 u109 109),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u111 (R Z2453 u109 109) 111),Z5868,(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3373,Z6933,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3441,(R (R Z7000 u30 30) u64 64),(R u1 Z14 1)⟩,⟨(R u112 Z791 112),Z4220,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1603 u96 96),Z5045,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u112 Z2500 112),Z6030,(R u112 Z2500 112),(R u112 Z2500 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3645,Z7183,(R u65 Z206 65)⟩,⟨(R u53 Z1038 53),Z4585,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),Z5229,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),Z6322,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z387,Z3835,(R (R Z7394 u46 46) u64 64),Z387⟩,⟨Z1177,(R Z4774 u78 78),Z1177,Z1177⟩,⟨Z2034,Z5522,Z2034,Z2034⟩,⟨(R u120 Z2909 120),(R Z6638 u46 46),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z603,(R Z4032 u78 78),(R Z7659 u64 64),Z603⟩,⟨(R (R u27 Z1367 27) u59 59),Z4910,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R (R Z2212 u47 47) u59 59),Z5716,(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6834 u28 28),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3488,Z7062,(R u65 Z33 65)⟩,⟨Z887,Z4305,Z887,Z887⟩,⟨Z1706,Z5082,Z1706,Z1706⟩,⟨Z2598,(R Z6125 u28 28),Z2598,Z2598⟩⟩,⟨⟨Z251,Z3697,(R (R Z7238 u28 28) u30 30),Z251⟩,⟨Z1082,(R Z4646 u109 109),Z1082,Z1082⟩,⟨(R u117 Z1913 117),Z5276,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),(R Z6410 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3874,(R (R Z7449 u30 30) u46 46),(R u65 Z431 65)⟩,⟨(R u120 Z1224 120),(R Z4798 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z5545,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u121 Z2937 121),(R (R Z6700 u46 46) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z651 u109 109),Z4074,(R Z7707 u28 28),(R Z651 u109 109)⟩,⟨Z1476,Z4932,Z1476,Z1476⟩,⟨(R u60 Z2256 60),Z5759,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6874 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3543,(R Z7107 u28 28),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u27 Z928 27),Z4416,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1763,Z5142,Z1763,Z1763⟩,⟨Z2648,Z6206,Z2648,Z2648⟩⟩,⟨⟨Z303,Z3730,(R Z7296 u28 28),Z303⟩,⟨Z1118,Z4730,Z1118,Z1118⟩,⟨Z1962,Z5331,Z1962,Z1962⟩,⟨(R u53 Z2817 53),(R Z6491 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z488 u78 78),(R Z3974 u78 78),(R Z7479 u46 46),(R Z488 u78 78)⟩,⟨(R Z1282 u91 91),(R Z4847 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2125 121),Z5579,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),Z6746,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z716,Z4113,(R (R Z7755 u30 30) u46 46),Z716⟩,⟨(R (R Z1547 u78 78) u96 96),Z4973,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2391,Z5806,Z2391,Z2391⟩,⟨Z3327,Z6911,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3593,Z7147,(R u68 Z165 68)⟩,⟨(R u4 Z989 4),Z4514,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,Z5178,Z1817,Z1817⟩,⟨(R u120 Z2699 120),Z6270,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3784,(R (R Z7352 u28 28) u64 64),(R u4 Z346 4)⟩,⟨Z1151,(R Z4751 u78 78),Z1151,Z1151⟩,⟨(R Z1998 u47 47),Z5372,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 Z2892 120),(R (R Z6531 u28 28) u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4002 u78 78),(R Z7577 u64 64),(R u4 Z557 4)⟩,⟨Z1330,(R Z4874 u78 78),Z1330,Z1330⟩,⟨Z2176,Z5675,Z2176,Z2176⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R Z6782 u28 28),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z745,Z4154,(R (R Z7829 u46 46) u64 64),Z745⟩,⟨(R u27 Z1564 27),Z5011,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u112 (R u111 Z2484 111) 112),Z5966,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3382,Z6938,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R Z7026 u64 64),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4250,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z5056,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6046,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3674,(R Z7191 u28 28),(R u65 Z213 65)⟩,⟨(R u117 Z1053 117),Z4598,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1863 68),Z5249,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R Z6336 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3841,(R Z7430 u46 46),(R u1 Z398 1)⟩,⟨Z1181,(R Z4779 u78 78),Z1181,Z1181⟩,⟨(R (R Z2054 u48 48) u56 56),Z5527,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2917 57),(R Z6658 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z614,(R Z4044 u78 78),(R Z7678 u46 46),Z614⟩,⟨(R (R Z1444 u91 91) u124 124),Z4915,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u111 Z2221 111),Z5724,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3201,(R Z6842 u30 30),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3498,Z7068,(R u4 (R u1 Z37 1) 4)⟩,⟨Z899,Z4311,Z899,Z899⟩,⟨Z1724,(R Z5107 u109 109),Z1724,Z1724⟩,⟨Z2607,Z6150,Z2607,Z2607⟩⟩,⟨⟨Z270,Z3712,(R Z7248 u30 30),Z270⟩,⟨(R Z1100 u30 30),Z4685,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1937,Z5284,Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z6430,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z452,Z3878,(R Z7460 u64 64),Z452⟩,⟨(R u57 Z1242 57),(R Z4817 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2091 57),(R Z5551 u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2941 121),Z6716,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z663,Z4079,(R (R Z7717 u28 28) u64 64),Z663⟩,⟨Z1484,Z4940,Z1484,Z1484⟩,⟨(R u112 Z2275 112),(R Z5767 u109 109),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3246,Z6884,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3563,(R (R Z7118 u28 28) u30 30),(R u4 Z144 4)⟩,⟨Z956,Z4474,Z956,Z956⟩,⟨Z1771,(R Z5149 u109 109),Z1771,Z1771⟩,⟨Z2661,Z6226,Z2661,Z2661⟩⟩,⟨⟨Z327,Z3737,Z7300,Z327⟩,⟨Z1124,(R Z4734 u78 78),Z1124,Z1124⟩,⟨Z1968,Z5339,Z1968,Z1968⟩,⟨(R u53 Z2821 53),(R (R Z6496 u28 28) u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u27 Z505 27),(R Z3980 u78 78),(R Z7488 u64 64),(R u27 Z505 27)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4851 u78 78) u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2140,Z5654,Z2140,Z2140⟩,⟨(R u121 Z2977 121),Z6755,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z728 u47 47),Z4117,(R Z7781 u64 64),(R Z728 u47 47)⟩,⟨(R (R Z1552 u78 78) u96 96),Z4991,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z5823 u109 109),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3339,(R Z6921 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3613,(R Z7159 u46 46),(R u68 Z169 68)⟩,⟨(R u68 Z1006 68),Z4520,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z5192,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),Z6286,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3791,(R Z7357 u30 30),(R u4 Z353 4)⟩,⟨Z1156,(R Z4757 u78 78),Z1156,Z1156⟩,⟨(R u111 Z2005 111),Z5377,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u120 Z2896 120),(R (R Z6556 u30 30) u46 46),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4009 u78 78),(R (R Z7587 u28 28) u64 64),(R u68 Z577 68)⟩,⟨Z1335,(R (R Z4881 u78 78) u109 109),Z1335,Z1335⟩,⟨Z2181,(R Z5682 u109 109),Z2181,Z2181⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6788,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u111 Z749 111),Z4166,(R (R Z7839 u46 46) u64 64),(R u111 Z749 111)⟩,⟨Z1569,Z5019,Z1569,Z1569⟩,⟨(R u112 (R u111 Z2488 111) 112),Z5982,(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,⟨Z3390,(R Z6945 u64 64),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,Z7037,(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z4270,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z5067,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6078,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z225,Z3684,Z7195,Z225⟩,⟨(R u117 Z1062 117),Z4616,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1877 53),(R Z5260 u109 109),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2745 117),(R Z6358 u28 28),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3860,(R Z7438 u28 28),(R u65 Z415 65)⟩,⟨(R u32 Z1190 32),(R Z4787 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u120 Z2059 120),Z5533,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2928 57),(R Z6674 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z621,(R Z4048 u78 78),(R (R Z7689 u28 28) u30 30),Z621⟩,⟨Z1464,Z4921,Z1464,Z1464⟩,⟨(R u111 Z2232 111),(R Z5731 u109 109),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3206,(R Z6852 u46 46),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3527,Z7076,(R u68 (R u65 Z63 65) 68)⟩,⟨Z913,Z4382,Z913,Z913⟩,⟨Z1744,Z5128,Z1744,Z1744⟩,⟨Z2611,Z6162,Z2611,Z2611⟩⟩,⟨⟨(R Z279 u78 78),Z3718,(R Z7261 u46 46),(R Z279 u78 78)⟩,⟨Z1104,Z4691,Z1104,Z1104⟩,⟨(R Z1949 u46 46),(R Z5291 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6450 u28 28),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z461,Z3882,(R Z7467 u64 64),Z461⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z4824 u78 78),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u57 Z2099 57),Z5558,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2945 121),Z6734,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4083,(R (R Z7726 u28 28) u64 64),(R (R Z678 u30 30) u46 46)⟩,⟨Z1496,(R Z4944 u109 109),Z1496,Z1496⟩,⟨(R (R Z2316 u46 46) u47 47),Z5781,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3259,(R Z6900 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3570,(R Z7123 u28 28),(R u4 Z156 4)⟩,⟨(R Z968 u91 91),(R Z4482 u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1788,Z5156,Z1788,Z1788⟩,⟨(R u60 Z2668 60),Z6238,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨Z332,Z3756,(R Z7306 u64 64),Z332⟩,⟨Z1128,(R Z4740 u78 78),Z1128,Z1128⟩,⟨Z1972,(R Z5355 u109 109),Z1972,Z1972⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6514 u28 28),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z540 u91 91),(R Z3984 u78 78),(R (R Z7512 u28 28) u30 30),(R Z540 u91 91)⟩,⟨Z1317,(R (R Z4860 u78 78) u109 109),Z1317,Z1317⟩,⟨Z2152,Z5663,Z2152,Z2152⟩,⟨(R u121 Z2981 121),(R Z6768 u28 28),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z732,Z4122,(R Z7804 u46 46),Z732⟩,⟨(R u32 Z1556 32),Z5000,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u111 Z2444 111),(R Z5831 u109 109),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3353,Z6925,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3617,(R Z7172 u64 64),(R u68 Z173 68)⟩,⟨(R u68 Z1013 68),Z4546,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z5198,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),Z6302,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3801,(R Z7366 u46 46),(R u68 Z367 68)⟩,⟨Z1161,(R Z4762 u78 78),Z1161,Z1161⟩,⟨(R u111 Z2012 111),Z5389,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u120 Z2901 120),(R Z6586 u46 46),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4013 u78 78),(R Z7632 u64 64),(R u68 Z586 68)⟩,⟨Z1339,(R Z4893 u78 78),Z1339,Z1339⟩,⟨Z2185,Z5700,Z2185,Z2185⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6796 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z758,Z4182,Z758,Z758⟩,⟨Z1573,Z5024,Z1573,Z1573⟩,⟨(R u112 Z2492 112),(R Z5992 u30 30),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3417,(R Z6981 u64 64),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3427,(R (R Z6991 u28 28) u64 64),(R u1 Z8 1)⟩,⟨(R u32 Z770 32),Z4210,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5034 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u112 Z2497 112),(R Z6014 u46 46),(R u112 Z2497 112),(R u112 Z2497 112)⟩⟩,⟨⟨(R u1 Z181 1),Z3637,Z7180,(R u1 Z181 1)⟩,⟨(R u53 Z1030 53),Z4566,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1851 68),Z5225,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),(R Z6312 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3823,(R Z7384 u46 46),(R u68 Z378 68)⟩,⟨Z1172,(R Z4770 u78 78),Z1172,Z1172⟩,⟨Z2026,Z5411,Z2026,Z2026⟩,⟨(R u120 Z2906 120),(R Z6626 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z595,(R (R Z4020 u78 78) u109 109),(R (R Z7648 u30 30) u46 46),Z595⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z4905,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2193,Z5711,Z2193,Z2193⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z6829 u28 28) u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3471,(R Z7057 u28 28),(R u65 Z30 65)⟩,⟨Z879,(R Z4282 u109 109),Z879,Z879⟩,⟨(R u65 Z1698 65),Z5078,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z6102,Z2581,Z2581⟩⟩,⟨⟨Z248,Z3692,(R Z7211 u46 46),Z248⟩,⟨Z1070,(R Z4643 u109 109),Z1070,Z1070⟩,⟨(R u117 Z1903 117),(R Z5269 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),(R Z6398 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3866,(R Z7445 u30 30),(R u65 Z427 65)⟩,⟨(R u120 Z1215 120),(R Z4793 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 (R u112 Z2070 112) 120),Z5541,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u121 Z2933 121),(R Z6694 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4066,(R Z7698 u28 28),(R (R Z648 u78 78) u109 109)⟩,⟨Z1473,Z4928,Z1473,Z1473⟩,⟨(R u60 Z2245 60),Z5752,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R Z3232 u47 47) u59 59) u64 64),(R Z6868 u64 64),(R (R (R Z3232 u47 47) u59 59) u64 64),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3536,(R Z7091 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u27 Z922 27),(R Z4392 u109 109),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1760,Z5138,Z1760,Z1760⟩,⟨(R Z2639 u59 59),Z6178,(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨Z297,Z3725,(R (R Z7289 u46 46) u64 64),Z297⟩,⟨Z1114,Z4707,Z1114,Z1114⟩,⟨Z1957,Z5312,Z1957,Z1957⟩,⟨(R u117 Z2788 117),(R Z6480 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z476,Z3907,Z7474,Z476⟩,⟨(R u121 Z1271 121),(R (R Z4841 u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z5572,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6742,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z710,(R Z4092 u109 109),(R (R Z7740 u30 30) u64 64),Z710⟩,⟨Z1533,Z4969,Z1533,Z1533⟩,⟨(R u112 Z2385 112),(R Z5795 u109 109),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3317,Z6908,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3579,(R (R Z7136 u30 30) u64 64),(R u68 Z162 68)⟩,⟨(R u4 Z980 4),Z4509,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,(R Z5166 u109 109),Z1814,Z1814⟩,⟨(R Z2689 u56 56),(R Z6256 u30 30),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u4 Z340 4),Z3780,(R Z7344 u28 28),(R u4 Z340 4)⟩,⟨Z1137,(R Z4746 u78 78),Z1137,Z1137⟩,⟨Z1977,(R Z5365 u109 109),Z1977,Z1977⟩,⟨(R u117 Z2847 117),(R Z6526 u28 28),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3995 u78 78),(R (R Z7563 u46 46) u64 64),(R u4 Z548 4)⟩,⟨Z1326,(R (R Z4868 u78 78) u109 109),Z1326,Z1326⟩,⟨Z2167,Z5671,Z2167,Z2167⟩,⟨(R u121 Z3039 121),(R Z6775 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u111 Z740 111),Z4149,(R Z7822 u64 64),(R u111 Z740 111)⟩,⟨(R u32 Z1561 32),Z5006,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u112 (R u111 Z2481 111) 112),Z5954,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3375,(R Z6935 u28 28),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3445,(R Z7005 u46 46),(R u1 Z16 1)⟩,⟨(R u112 Z793 112),(R Z4222 u109 109),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5046,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u112 Z2506 112),Z6034,(R u112 Z2506 112),(R u112 Z2506 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3647,(R Z7184 u46 46),(R u65 Z207 65)⟩,⟨(R u53 Z1041 53),Z4586,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1859 68),Z5233,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),Z6326,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3837,(R Z7407 u46 46),(R u1 Z389 1)⟩,⟨Z1178,(R Z4775 u78 78),Z1178,Z1178⟩,⟨(R (R Z2051 u48 48) u56 56),Z5523,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u120 Z2910 120),Z6646,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z605,(R Z4041 u78 78),(R Z7666 u64 64),Z605⟩,⟨(R (R Z1441 u91 91) u96 96),Z4911,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2215 u47 47) u59 59),(R Z5717 u109 109),(R (R Z2215 u47 47) u59 59),(R (R Z2215 u47 47) u59 59)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z6835 u28 28) u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z7063,(R u65 Z34 65)⟩,⟨Z890,Z4306,Z890,Z890⟩,⟨Z1712,Z5087,Z1712,Z1712⟩,⟨Z2601,(R Z6126 u28 28),Z2601,Z2601⟩⟩,⟨⟨Z253,Z3707,(R Z7239 u28 28),Z253⟩,⟨Z1088,(R Z4647 u109 109),Z1088,Z1088⟩,⟨(R Z1919 u109 109),(R Z5277 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2760 53),Z6414,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z436,Z3875,(R (R Z7452 u30 30) u64 64),Z436⟩,⟨(R Z1229 u96 96),(R Z4814 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2083,Z5546,Z2083,Z2083⟩,⟨(R u121 Z2938 121),(R Z6710 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z653,Z4076,(R (R Z7708 u28 28) u46 46),Z653⟩,⟨Z1478,Z4935,Z1478,Z1478⟩,⟨(R u60 Z2258 60),Z5760,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3237 u47 47) u59 59),(R Z6877 u64 64),(R (R Z3237 u47 47) u59 59),(R (R Z3237 u47 47) u59 59)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3547,Z7109,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u27 Z935 27),Z4418,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1764,Z5146,Z1764,Z1764⟩,⟨Z2649,Z6210,Z2649,Z2649⟩⟩,⟨⟨Z304,Z3732,(R Z7297 u30 30),Z304⟩,⟨Z1119,Z4731,Z1119,Z1119⟩,⟨Z1963,(R Z5332 u109 109),Z1963,Z1963⟩,⟨(R u53 Z2818 53),(R Z6492 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z491 u78 78),(R Z3976 u78 78),(R Z7482 u64 64),(R Z491 u78 78)⟩,⟨Z1288,(R Z4848 u78 78),Z1288,Z1288⟩,⟨(R Z2131 u109 109),Z5580,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2954 57),(R Z6747 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z717,Z4114,(R (R Z7758 u30 30) u64 64),Z717⟩,⟨(R Z1548 u96 96),Z4974,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2399 u78 78) u109 109),Z5809,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3331,(R Z6913 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3594,(R Z7148 u46 46),(R u68 Z166 68)⟩,⟨(R u68 Z999 68),Z4517,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,Z5181,Z1818,Z1818⟩,⟨(R u120 Z2704 120),Z6274,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3786,(R Z7353 u30 30),(R u4 Z347 4)⟩,⟨Z1153,(R Z4752 u78 78),Z1153,Z1153⟩,⟨(R Z2001 u47 47),Z5373,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 Z2893 120),(R Z6546 u30 30),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4003 u78 78),(R Z7579 u28 28),(R u4 Z561 4)⟩,⟨Z1331,(R Z4875 u78 78),Z1331,Z1331⟩,⟨Z2177,Z5678,Z2177,Z2177⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z6783 u30 30),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u111 Z746 111),(R Z4158 u109 109),(R Z7832 u64 64),(R u111 Z746 111)⟩,⟨(R u27 Z1565 27),Z5012,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u112 (R u111 Z2485 111) 112),Z5970,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3385,Z6939,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,(R Z7027 u46 46),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4252,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z5059,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6054,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3675,(R Z7192 u30 30),(R u65 Z214 65)⟩,⟨(R u117 Z1056 117),Z4602,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),Z5257,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),Z6342,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3854,(R Z7433 u64 64),(R u1 Z402 1)⟩,⟨Z1182,(R Z4782 u78 78),Z1182,Z1182⟩,⟨(R (R Z2055 u48 48) u56 56),Z5530,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2918 57),Z6666,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z615,(R Z4045 u78 78),(R Z7681 u64 64),Z615⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z4916,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2222 111),(R Z5726 u109 109),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3203,(R Z6843 u30 30),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3500,(R Z7071 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨Z901,Z4374,Z901,Z901⟩,⟨Z1729,Z5109,Z1729,Z1729⟩,⟨Z2608,(R Z6153 u46 46),Z2608,Z2608⟩⟩,⟨⟨(R Z275 u78 78),Z3713,(R (R Z7253 u30 30) u46 46),(R Z275 u78 78)⟩,⟨(R Z1101 u30 30),Z4686,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1940,(R Z5286 u109 109),Z1940,Z1940⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6434 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z453,Z3879,Z7462,Z453⟩,⟨(R u57 Z1245 57),(R (R Z4818 u78 78) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2093 57),Z5553,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2942 121),Z6725,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4080,(R (R Z7719 u28 28) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1485,Z4941,Z1485,Z1485⟩,⟨(R u112 Z2279 112),Z5774,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u111 Z3247 111),Z6885,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3564,(R Z7119 u28 28),(R u4 Z152 4)⟩,⟨(R Z964 u91 91),Z4478,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1776,Z5151,Z1776,Z1776⟩,⟨Z2662,(R Z6229 u64 64),Z2662,Z2662⟩⟩,⟨⟨Z328,Z3738,Z7301,Z328⟩,⟨Z1125,(R Z4735 u78 78),Z1125,Z1125⟩,⟨Z1969,Z5352,Z1969,Z1969⟩,⟨(R u53 Z2822 53),(R Z6497 u28 28),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u27 Z512 27),(R Z3981 u78 78),(R Z7490 u28 28),(R u27 Z512 27)⟩,⟨(R Z1313 u30 30),(R Z4857 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2145,(R Z5655 u109 109),Z2145,Z2145⟩,⟨(R u121 Z2978 121),Z6759,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z729 u47 47),Z4118,(R Z7786 u64 64),(R Z729 u47 47)⟩,⟨Z1553,Z4992,Z1553,Z1553⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z5826 u109 109),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3341,(R Z6922 u30 30),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3614,(R Z7162 u64 64),(R u68 Z170 68)⟩,⟨(R u68 Z1008 68),(R Z4522 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),Z5194,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),(R Z6290 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3792,(R (R Z7358 u30 30) u46 46),(R u68 Z361 68)⟩,⟨Z1157,(R Z4758 u78 78),Z1157,Z1157⟩,⟨Z2007,Z5381,Z2007,Z2007⟩,⟨(R u120 Z2898 120),(R Z6562 u30 30),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4010 u78 78),(R (R Z7593 u30 30) u46 46),(R u68 Z580 68)⟩,⟨Z1336,(R (R Z4882 u78 78) u109 109),Z1336,Z1336⟩,⟨Z2182,(R Z5685 u109 109),Z2182,Z2182⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6789 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u111 Z750 111),Z4167,(R (R Z7845 u46 46) u64 64),(R u111 Z750 111)⟩,⟨(R u27 Z1570 27),Z5020,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z5985 u28 28),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3412,(R Z6967 u46 46),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,Z7038,(R u65 Z26 65)⟩,⟨Z859,Z4273,Z859,Z859⟩,⟨(R u1 Z1663 1),Z5071,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6082,Z2560,Z2560⟩⟩,⟨⟨Z228,Z3686,Z7196,Z228⟩,⟨(R u117 Z1064 117),Z4620,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),Z5262,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),Z6374,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3861,(R Z7439 u28 28),(R u65 Z418 65)⟩,⟨(R u32 Z1193 32),(R Z4788 u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z5534 u109 109),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R (R u57 Z2929 57) u59 59),Z6682,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨Z637,Z4052,(R (R Z7691 u28 28) u30 30),Z637⟩,⟨(R Z1469 u30 30),Z4923,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 Z2233 111),Z5741,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3207,(R Z6855 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3530,Z7077,(R u68 (R u65 Z64 65) 68)⟩,⟨Z914,Z4384,Z914,Z914⟩,⟨Z1746,Z5129,Z1746,Z1746⟩,⟨Z2613,(R Z6165 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R Z280 u78 78),Z3719,(R Z7264 u64 64),(R Z280 u78 78)⟩,⟨Z1105,Z4692,Z1105,Z1105⟩,⟨(R Z1950 u46 46),Z5298,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2784 117),Z6470,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z462,Z3883,Z7468,Z462⟩,⟨(R u57 Z1253 57),(R Z4825 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2100 57),(R Z5560 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2946,(R Z6737 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z705,Z4084,(R (R Z7728 u28 28) u46 46),Z705⟩,⟨Z1497,Z4946,Z1497,Z1497⟩,⟨(R (R Z2318 u46 46) u47 47),Z5782,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u120 Z3292 120),Z6901,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3572,(R (R Z7124 u28 28) u46 46),(R u4 Z158 4)⟩,⟨(R Z969 u91 91),(R Z4483 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1789,(R Z5157 u109 109),Z1789,Z1789⟩,⟨Z2670,Z6246,Z2670,Z2670⟩⟩,⟨⟨Z333,Z3763,Z7334,Z333⟩,⟨Z1129,(R Z4741 u78 78),Z1129,Z1129⟩,⟨Z1973,Z5357,Z1973,Z1973⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z6517 u28 28) u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z541,(R Z3986 u78 78),(R (R Z7518 u28 28) u46 46),Z541⟩,⟨Z1319,(R Z4862 u78 78),Z1319,Z1319⟩,⟨(R Z2157 u46 46),(R Z5664 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2982 121),(R Z6769 u30 30),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z733,Z4126,(R Z7808 u46 46),Z733⟩,⟨(R u32 Z1557 32),Z5001,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2445 111),(R Z5837 u109 109),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3355,Z6926,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3618,Z7173,(R u68 Z174 68)⟩,⟨(R u68 Z1015 68),Z4550,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),(R Z5200 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2727 53),Z6303,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3803,(R Z7369 u64 64),(R u68 Z371 68)⟩,⟨Z1163,(R Z4763 u78 78),Z1163,Z1163⟩,⟨(R u111 Z2014 111),(R Z5391 u109 109),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u120 Z2902 120),(R Z6588 u46 46),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4014 u78 78),(R (R Z7633 u28 28) u30 30),(R u68 Z587 68)⟩,⟨Z1340,(R Z4896 u78 78),Z1340,Z1340⟩,⟨Z2186,Z5701,Z2186,Z2186⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6817 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z759,Z4186,Z759,Z759⟩,⟨Z1593,Z5027,Z1593,Z1593⟩,⟨(R u112 Z2493 112),Z5994,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3420,(R (R Z6982 u28 28) u30 30),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39969 ok39969)
