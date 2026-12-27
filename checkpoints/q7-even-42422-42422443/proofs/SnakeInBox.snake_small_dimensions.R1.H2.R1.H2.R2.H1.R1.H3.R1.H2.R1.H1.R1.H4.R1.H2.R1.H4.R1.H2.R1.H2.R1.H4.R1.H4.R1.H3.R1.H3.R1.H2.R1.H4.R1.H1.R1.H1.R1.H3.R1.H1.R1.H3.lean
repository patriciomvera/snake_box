import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s42022 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 6936714444521079078934) (lf 90117)) (node (lf 1351717) (lf 98964972666932) (lf 1351717) (lf 1351717)) (node (lf 139650796044462) (lf 8043618180232095678508) (lf 139650796044462) (lf 139650796044462)) (node (lf 122610245066907) (lf 8412724221582542372950) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1646725) (lf 3178809) (lf 101166210285606) (lf 1646725)) (node (lf 12550758563) (lf 1144026464464650316) (lf 12550758563) (lf 12550758563)) (node (lf 14564270279) (lf 1008901980485746734) (lf 14564270279) (lf 14564270279)) (node (lf 15906676933) (lf 1022431474689376278) (lf 15906676933) (lf 15906676933))) (node (node (lf 11879587985) (lf 3359079) (lf 999920077514719312) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 95669054717996) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 999913480043151502) (lf 8486511179185817124916) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7584194605) (lf 855787289937690684) (lf 7584194605) (lf 7584194605))) (node (node (lf 50031738707979) (lf 14362402902) (lf 50031738707979) (lf 50031738707979)) (node (lf 93696104703966975552176150) (lf 126457528238156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151174) (lf 9150566947541339553850) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 7231916387398939181068) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1204359) (lf 3211535) (lf 118757322850326) (lf 1204359)) (node (lf 125906229502117) (lf 1144013269854748679) (lf 125906229502117) (lf 125906229502117)) (node (lf 103366442483872) (lf 1080958476085788716) (lf 103366442483872) (lf 103366442483872)) (node (lf 69825364451415) (lf 8855464099248444571744) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 11476770955) (lf 3350935) (lf 103365904662576) (lf 11476770955)) (node (lf 103915728511141) (lf 981902375571374166) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794251) (lf 9150593962542034059310) (lf 1794251) (lf 1794251)) (node (lf 15504023753) (lf 1022413883174158368) (lf 15504023753) (lf 15504023753))) (node (node (lf 14161207443) (lf 3391859) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 112161863598126) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 1008918473160097846) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523751535) (lf 138003474792510) (lf 8523751535) (lf 8523751535))) (node (node (lf 14832378011) (lf 783720902088310828) (lf 14832378011) (lf 14832378011)) (node (lf 136901614280857) (lf 131955757547606) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076798002144061571270) (lf 1080976068271833164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 6493947546356924235790) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1220741) (lf 3162395) (lf 91270202834976) (lf 1220741)) (node (lf 1035920284480454790) (lf 136348368306230) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926090784102505085681668) (lf 8855446056262632734764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 1022431474018287628) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552835723) (lf 3260753) (lf 108863999754296) (lf 112711552835723)) (node (lf 26941189349415) (lf 1035947770123173978) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301381) (lf 7896044232040197341236) (lf 121510062301381) (lf 121510062301381)) (node (lf 1117024664419893416) (lf 1022420480512458788) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 10256777027746147745798) (lf 3473789) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538661720085) (lf 123157382692916) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353681) (lf 1008926169741606966) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722499121) (lf 124809335472216) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14832607373) (lf 1026915282100977708) (lf 14832607373) (lf 14832607373)) (node (lf 105015911211163) (lf 136354743648356) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865689) (lf 8486529206778466173004) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775325369) (lf 108861181181966) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 335877) (lf 3162407) (lf 14765260832) (lf 335877)) (node (lf 1384613) (lf 1116994971095728186) (lf 1384613) (lf 1384613)) (node (lf 12027736550504451858438) (lf 918829986595913774) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1013431976714764448) (lf 1022407285298987028) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 2214731791) (lf 3359067) (lf 122058407919676) (lf 2214731791)) (node (lf 131404458762415) (lf 1035953267547095140) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027415751) (lf 1008905279020630068) (lf 14027415751) (lf 14027415751)) (node (lf 1941707) (lf 1022424879364341808) (lf 1941707) (lf 1941707))) (node (node (lf 3825475609) (lf 11678048302) (lf 3825475609) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 17046683702) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 46734814781461) (lf 8412634134196832010298) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 6051198665889813790732) (lf 811059) (lf 811059))) (node (node (lf 1319057) (lf 981880385204600878) (lf 1319057) (lf 1319057)) (node (lf 12685107381) (lf 9371729710346070769708) (lf 12685107381) (lf 12685107381)) (node (lf 1117015867454570648) (lf 1117012562409111636) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1720444884563640414) (lf 91269397528596) (lf 1720444884563640414) (lf 1720444884563640414))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 91269531746326) (lf 548871)) (node (lf 55528894341157) (lf 1008905279020367877) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819308721) (lf 9371783753541599313964) (lf 12819308721) (lf 12819308721)) (node (lf 9224371956933029609626) (lf 8855464093750886432854) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1384601) (lf 3309881) (lf 104464745218086) (lf 1384601)) (node (lf 33538124898317) (lf 119855827861588) (lf 33538124898317) (lf 33538124898317)) (node (lf 1646789) (lf 1144009971320127534) (lf 1646789) (lf 1646789)) (node (lf 15369543845) (lf 1022405086678351898) (lf 15369543845) (lf 15369543845))) (node (node (lf 1204243) (lf 3359083) (lf 14765719640) (lf 1204243)) (node (lf 97318524526737) (lf 112161729380396) (lf 97318524526737) (lf 97318524526737)) (node (lf 1071978770662473870) (lf 8855464075059188760628) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 893005) (lf 1022435875286089788) (lf 893005) (lf 893005))) (node (node (lf 1270064576834265098) (lf 15033491552) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 66524279136309) (lf 14362001492) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748119) (lf 9150593969139103825978) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114357) (lf 101164465455116) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1335435) (lf 3178773) (lf 90170288537626) (lf 1335435)) (node (lf 8412526040113556504708) (lf 8926167094) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 8265105209906579554348) (lf 13356277955) (lf 13356277955)) (node (lf 15101321431) (lf 9150666047623862812768) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624270987) (lf 3260741) (lf 108863462883376) (lf 13624270987)) (node (lf 130304812916909) (lf 1035945571099918422) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679437) (lf 9150611976940543574062) (lf 1679437) (lf 1679437)) (node (lf 16711999657) (lf 1022425977802244128) (lf 16711999657) (lf 16711999657))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 3691405347) (lf 123156980039726) (lf 3691405347) (lf 3691405347)) (node (lf 14027432081) (lf 1144026463994478646) (lf 14027432081) (lf 14027432081)) (node (lf 8523735087) (lf 15235317828) (lf 8523735087) (lf 8523735087))) (node (node (lf 12684845197) (lf 837764097616855084) (lf 12684845197) (lf 12684845197)) (node (lf 1531963) (lf 125358956118106) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 8412679180088710447180) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 7674566188674247294990) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 122887) (lf 3178785) (lf 101165807632416) (lf 122887)) (node (lf 2751782949) (lf 102263507550266) (lf 2751782949) (lf 2751782949)) (node (lf 125907571876035) (lf 9371972904725949218860) (lf 125907571876035) (lf 125907571876035)) (node (lf 1585320401054597152) (lf 1022398488803180558) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 13758734477) (lf 3424597) (lf 999920075904106552) (lf 13758734477)) (node (lf 34637904994319) (lf 1117012563415990362) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301325) (lf 8855274923874838855732) (lf 121510062301325) (lf 121510062301325)) (node (lf 893003) (lf 124809335046180) (lf 893003) (lf 893003))) (node (node (lf 83573018345606) (lf 3383707) (lf 83573018345606) (lf 83573018345606)) (node (lf 101716973740181) (lf 136351522422836) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107603027) (lf 1035951066443415606) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792527724592) (lf 15235481688) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 990895282853200012) (lf 1080958477629521964) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9224218816401005428890) (lf 139653412798566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103972048106303450790821912) (lf 9371981929517390020684) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16711884985) (lf 122055320911886) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 335897) (lf 3457325) (lf 96768029491236) (lf 335897)) (node (lf 1400875) (lf 963882479503720524) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 1116988373153005614) (lf 127008023044291) (lf 127008023044291)) (node (lf 827491) (lf 1022421578950361108) (lf 827491) (lf 827491))) (node (node (lf 3288473613) (lf 3490139) (lf 990910678028714046) (lf 3288473613)) (node (lf 105015105872015) (lf 1117018060839911524) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040730823) (lf 1116991671688134708) (lf 16040730823) (lf 16040730823)) (node (lf 1958091) (lf 124809335144496) (lf 1958091) (lf 1958091))) (node (node (lf 10805780631) (lf 442375) (lf 10805780631) (lf 10805780631)) (node (lf 31339772796951) (lf 119859250413626) (lf 31339772796951) (lf 31339772796951)) (node (lf 1531270608053633044) (lf 963872580610719802) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056437) (lf 8191029985643268849676) (lf 2056437) (lf 2056437))) (node (node (lf 15100813457) (lf 1026916381612605486) (lf 15100813457) (lf 15100813457)) (node (lf 1548461) (lf 7896017206044386557996) (lf 1548461) (lf 1548461)) (node (lf 1794139) (lf 1080987063388209236) (lf 1794139) (lf 1794139)) (node (lf 14093884494345342271550) (lf 101165002326036) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 103364159832086) (lf 286739)) (node (lf 88255274414894044026257412) (lf 1026919680147488820) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685090977) (lf 8265060173910305767468) (lf 12685090977) (lf 12685090977)) (node (lf 15101305051) (lf 9372026971011221946454) (lf 15101305051) (lf 15101305051))) (node (node (lf 1138699) (lf 3473723) (lf 114360350015526) (lf 1138699)) (node (lf 33538124849165) (lf 125353251864660) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 8265123225404600696878) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219110) (lf 1022421579353014298) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5570207763) (lf 3506539) (lf 5570207763) (lf 5570207763)) (node (lf 16174686383) (lf 123156845821996) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192781) (lf 9372026952319524274228) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177933) (lf 12617277500) (lf 16175177933) (lf 16175177933))) (node (node (lf 14698111115) (lf 16107217008) (lf 14698111115) (lf 14698111115)) (node (lf 11511025036863824265240) (lf 15435874388) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804250415303) (lf 9150611983537613340730) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 107761535320076) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597603) (lf 3293461) (lf 103364428267546) (lf 1597603)) (node (lf 30239724216359) (lf 123151745204229) (lf 30239724216359) (lf 30239724216359)) (node (lf 14161600707) (lf 9150548925446248644652) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612375) (lf 9372026979807314968678) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1155085) (lf 3227975) (lf 14765391920) (lf 1155085)) (node (lf 130304812884109) (lf 1117010364392734806) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688531386380) (lf 9371981913024715604014) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16711983305) (lf 124809335013408) (lf 16711983305) (lf 16711983305))) (node (node (lf 10182981059645284720644) (lf 3449251) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12550824099) (lf 136351119769646) (lf 12550824099) (lf 12550824099)) (node (lf 15101206673) (lf 131948912214070) (lf 15101206673) (lf 15101206673)) (node (lf 16175194287) (lf 16845946950) (lf 16175194287) (lf 16175194287))) (node (node (lf 12684894357) (lf 981879282806915077) (lf 12684894357) (lf 12684894357)) (node (lf 34638576115739) (lf 139652607492186) (lf 34638576115739) (lf 34638576115739)) (node (lf 48934106603593) (lf 8265123241897275113548) (lf 48934106603593) (lf 48934106603593)) (node (lf 2039929) (lf 7969741115451901263886) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1171591) (lf 3293473) (lf 7969876233336327274528) (lf 1171591)) (node (lf 3825541157) (lf 1008908580038639674) (lf 3825541157) (lf 3825541157)) (node (lf 8412634141899923931268) (lf 6862999539014284247086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025179345) (lf 1022420479036063758) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9961448974183116652550) (lf 3408215) (lf 104466221613116) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 1035951068523839584) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 8043699249423435006004) (lf 130305886822541) (lf 130305886822541)) (node (lf 909355) (lf 1022425978204897318) (lf 909355) (lf 909355))) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 688182) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698602707) (lf 1035953265466703926) (lf 14698602707) (lf 14698602707)) (node (lf 16175177905) (lf 2056412) (lf 16175177905) (lf 16175177905))) (node (node (lf 158331889188880) (lf 810743599364210734) (lf 158331889188880) (lf 158331889188880)) (node (lf 4094124085) (lf 6641611587432091074604) (lf 4094124085) (lf 4094124085)) (node (lf 136904298930391) (lf 1026938369496236116) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056379) (lf 84672327663636) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1106053) (lf 3457327) (lf 104464611000356) (lf 1106053)) (node (lf 3154468875) (lf 1008918475643289676) (lf 3154468875) (lf 3154468875)) (node (lf 4899528773) (lf 918829987132964910) (lf 4899528773) (lf 4899528773)) (node (lf 1876195) (lf 1022435872601735188) (lf 1876195) (lf 1876195))) (node (node (lf 5436219409) (lf 3440993) (lf 990900782826569796) (lf 5436219409)) (node (lf 8781505959783715651726) (lf 1080990363466727526) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730767) (lf 8486466143189543338036) (lf 16040730767) (lf 16040730767)) (node (lf 2056395) (lf 1022420481854636088) (lf 2056395) (lf 2056395))) (node (node (lf 12416393365) (lf 13691297868) (lf 12416393365) (lf 12416393365)) (node (lf 31339772698647) (lf 131953878499386) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587159) (lf 1116994970223018042) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056439) (lf 6051252709085342334988) (lf 2056439) (lf 2056439))) (node (node (lf 87650737709102135901454371) (lf 1116988374160179246) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216705591) (lf 8855247897879028072492) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558297154224275530) (lf 1080990361923141716) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1148555360443678910) (lf 114359142055956) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 107762206408726) (lf 1204357)) (node (lf 125906229436579) (lf 1080962875676033076) (lf 125906229436579) (lf 125906229436579)) (node (lf 104466222612656) (lf 963864884029325356) (lf 104466222612656) (lf 104466222612656)) (node (lf 1826911) (lf 8486529214475047567450) (lf 1826911) (lf 1826911))) (node (node (lf 5033287691) (lf 3244349) (lf 999920074696146982) (lf 5033287691)) (node (lf 103915728511147) (lf 131950455947348) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980291) (lf 9150566940944269787182) (lf 13758980291) (lf 13758980291)) (node (lf 15503777959) (lf 15234973722) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 3441009) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 139649520484396) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192721) (lf 1026922976333217846) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906480301) (lf 972881979761164350) (lf 15906480301) (lf 15906480301))) (node (node (lf 981886983751221386) (lf 17046683653) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416622761) (lf 119861129461846) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 981896874993287244) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 14765096972) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 172037) (lf 3227927) (lf 14765211674) (lf 172037)) (node (lf 88858040197222780681601030) (lf 125353386082358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412128323) (lf 8486484153190006341676) (lf 46734412128323) (lf 46734412128323)) (node (lf 1843297) (lf 1022413881831981068) (lf 1843297) (lf 1843297))) (node (node (lf 9887797121270128132100) (lf 3490125) (lf 990896383974686776) (lf 9887797121270128132100)) (node (lf 8707709976289488486540) (lf 1008926172358901850) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 981883680853508148) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664420122824) (lf 16845635616) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 810731505810817156) (lf 3375485) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638579221) (lf 112162266251316) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353741) (lf 1035945568885194806) (lf 132506252353741) (lf 132506252353741)) (node (lf 2089199) (lf 13959454800) (lf 2089199) (lf 2089199))) (node (node (lf 14832607393) (lf 1008900880973791237) (lf 14832607393) (lf 14832607393)) (node (lf 105016045559963) (lf 136354475212896) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287332425) (lf 8412724216084984234060) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693419988264353848) (lf 101164599672846) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 204807) (lf 3195173) (lf 114359947362336) (lf 204807)) (node (lf 12416524455) (lf 1035930177802911802) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 8043591159733843034158) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 124809334865934) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11745222795) (lf 3211609) (lf 114361826410556) (lf 11745222795)) (node (lf 105015240155303) (lf 1117015861816655968) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 8855355988668131672116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13355938164704931299370) (lf 15235072038) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 5972893719) (lf 139646903238663) (lf 5972893719) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 15301640246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569875) (lf 1144040757645852726) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 6493893502061884063756) (lf 974947) (lf 974947))) (node (node (lf 1297089471455625232) (lf 918829990421299246) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685107381) (lf 8043564137036567134252) (lf 12685107381) (lf 12685107381)) (node (lf 136904298930377) (lf 1008926169741606996) (lf 136904298930377) (lf 136904298930377)) (node (lf 25502253116) (lf 7231862348601457147924) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1646727) (lf 3473717) (lf 14765293604) (lf 1646727)) (node (lf 11611234443) (lf 1035940073541779532) (lf 11611234443) (lf 11611234443)) (node (lf 5973286981) (lf 9150503890549486485550) (lf 5973286981) (lf 5973286981)) (node (lf 1876069) (lf 1022405086409916438) (lf 1876069) (lf 1876069))) (node (node (lf 14026940559) (lf 3391845) (lf 118760544075846) (lf 14026940559)) (node (lf 62125695688749) (lf 1144040757645852679) (lf 62125695688749) (lf 62125695688749)) (node (lf 14966907023) (lf 8412697181293080428596) (lf 14966907023) (lf 14966907023)) (node (lf 1941613) (lf 124809335210040) (lf 1941613) (lf 1941613))) (node (node (lf 14564139161) (lf 1106004) (lf 14564139161) (lf 14564139161)) (node (lf 34638307581975) (lf 117661435084876) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 9371909862027747311674) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 90169349013516) (lf 2056419) (lf 2056419))) (node (node (lf 11476983971) (lf 98965106638900) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 1026915279751790636) (lf 12819325103) (lf 12819325103)) (node (lf 122610379350227) (lf 8265123247394833252438) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162371) (lf 6125039690877872898070) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 90170020102166) (lf 155653)) (node (lf 24741763391523) (lf 98961684070407) (lf 24741763391523) (lf 24741763391523)) (node (lf 12819341497) (lf 8264979109117012951084) (lf 12819341497) (lf 12819341497)) (node (lf 122610245001371) (lf 8486511197877514797142) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1253521) (lf 3211577) (lf 7231970444888118886438) (lf 1253521)) (node (lf 12550758539) (lf 1144026464598868044) (lf 12550758539) (lf 12550758539)) (node (lf 1646791) (lf 1026916379263664174) (lf 1646791) (lf 1646791)) (node (lf 15906676901) (lf 1022435872735952918) (lf 15906676901) (lf 15906676901))) (node (node (lf 14027071633) (lf 3408231) (lf 14765654096) (lf 14027071633)) (node (lf 11216124826914660876304) (lf 98967589650476) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1071971074081079438) (lf 8855446060660679245876) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 893029) (lf 1022424880169648188) (lf 893029) (lf 893029))) (node (node (lf 1270046982567772170) (lf 14630821978) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 93696104730988573316399126) (lf 131955086458956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 8412724206189379584058) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 7674638245168773726220) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335431) (lf 3244303) (lf 14765178902) (lf 1335431)) (node (lf 6641602578041397330052) (lf 102263507337270) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1597507) (lf 1116987273641623596) (lf 1597507) (lf 1597507)) (node (lf 123710025195735) (lf 9371972933313251541088) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 13624254603) (lf 3547567) (lf 104465416306736) (lf 13624254603)) (node (lf 97318390243469) (lf 1008923970718318597) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663115) (lf 9371954891426951331886) (lf 1663115) (lf 1663115)) (node (lf 16712081639) (lf 1022420480244023328) (lf 16712081639) (lf 16712081639))) (node (node (lf 12013756563) (lf 3424627) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 11677630510) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 1026932871938015286) (lf 14027432137) (lf 14027432137)) (node (lf 7584210991) (lf 12751495230) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094669) (lf 810742499852582956) (lf 10403094669) (lf 10403094669)) (node (lf 16711622825) (lf 136353804124246) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 1144026463994544204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114800375) (lf 84671925010446) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1351813) (lf 3195163) (lf 7674638256163890004000) (lf 1351813)) (node (lf 1035923583082487942) (lf 139646903238710) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 97926681079912863791333380) (lf 9150593961442522431532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 124809334849548) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11611021453) (lf 3342673) (lf 114361557975096) (lf 11611021453)) (node (lf 26941189349391) (lf 1080983766262743130) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323589) (lf 8043618184630142189620) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117024664285675688) (lf 1022424878559035428) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 84023517546404981246148614) (lf 3506557) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11363464596172608782372) (lf 125356405981236) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8855446076609772716176) (lf 1026940568519524406) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1657386792662171728) (lf 138003475005528) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 846764701211852940) (lf 1035922481221517356) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150620029098) (lf 139653278580836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526963769417) (lf 8855464088253328293964) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114393) (lf 114358739402766) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 204817) (lf 3227943) (lf 122056528871456) (lf 204817)) (node (lf 12416589993) (lf 1144016568860000314) (lf 12416589993) (lf 12416589993)) (node (lf 14430052551) (lf 963865983540707374) (lf 14430052551) (lf 14430052551)) (node (lf 1013431976714698912) (lf 1022413882368851988) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 3288473615) (lf 3391835) (lf 107764890763326) (lf 3288473615)) (node (lf 131403519221903) (lf 1035953267681312868) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966989003) (lf 1026919677798547508) (lf 14966989003) (lf 14966989003)) (node (lf 1941675) (lf 1022425978875985968) (lf 1941675) (lf 1941675))) (node (node (lf 5972959257) (lf 12080685108) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 112162668904506) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 8855355991966666555450) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 7231790286609372577804) (lf 679987) (lf 679987))) (node (node (lf 15100813457) (lf 1008901982968873006) (lf 15100813457) (lf 15100813457)) (node (lf 12685107373) (lf 810742494550982700) (lf 12685107373) (lf 12685107373)) (node (lf 1117012018962432152) (lf 1144034160575987796) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1720444884563640382) (lf 96766955749396) (lf 1720444884563640382) (lf 1720444884563640382))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 96767089967126) (lf 155659)) (node (lf 88253503491431971867082756) (lf 1008905281503756340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819308705) (lf 918828887621337132) (lf 12819308705) (lf 12819308705)) (node (lf 9224362949183415074970) (lf 9371972927815693402198) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 1646745) (lf 3359035) (lf 990899681301659686) (lf 1646745)) (node (lf 33538393350181) (lf 123154228576340) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564335817) (lf 8043744282121173909550) (lf 14564335817) (lf 14564335817)) (node (lf 134705543946405) (lf 1022408385213284378) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1543675923) (lf 3391851) (lf 122060286967896) (lf 1543675923)) (node (lf 132503030849709) (lf 11543412780) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 9371972909123995729972) (lf 1712209) (lf 1712209)) (node (lf 892973) (lf 1130522266342981692) (lf 892973) (lf 892973))) (node (node (lf 12550627475) (lf 15301910628) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136297) (lf 14630469716) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610110881991) (lf 9371954898024021098554) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547829) (lf 8191201122429109239820) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597579) (lf 3195157) (lf 91269800181786) (lf 1597579)) (node (lf 8412526040113757855876) (lf 117656670355510) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624713411) (lf 8412679162496524402732) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862871) (lf 9372026976508780085344) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 11476885643) (lf 3342661) (lf 990906279042613296) (lf 11476885643)) (node (lf 130304007577741) (lf 1080981567239487574) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 9371972905825460846638) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712081637) (lf 1022431475360464928) (lf 16712081637) (lf 16712081637))) (node (node (lf 10182836929063844724740) (lf 3375481) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550840499) (lf 125356003328046) (lf 12550840499) (lf 12550840499)) (node (lf 15101206729) (lf 117653516222518) (lf 15101206729) (lf 15101206729)) (node (lf 16175194343) (lf 16845930564) (lf 16175194343) (lf 16175194343))) (node (node (lf 14832328845) (lf 918828890909671468) (lf 14832328845) (lf 14832328845)) (node (lf 34638710399027) (lf 126458467762266) (lf 34638710399027) (lf 34638710399027)) (node (lf 9076798001593970114710) (lf 8486466156383682871372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 8191075022739054264334) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 188423) (lf 3211553) (lf 990895282852429856) (lf 188423)) (node (lf 3288670247) (lf 963872583764852794) (lf 3288670247) (lf 3288670247)) (node (lf 125907840311491) (lf 9372026947921477763116) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212121) (lf 1022405085873045518) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 7527046280383705464964) (lf 3473749) (lf 14765457464) (lf 7527046280383705464964)) (node (lf 25841409253391) (lf 1144034161046044762) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 9371783757939645825076) (lf 130306155323533) (lf 130306155323533)) (node (lf 892971) (lf 15235055652) (lf 892971) (lf 892971))) (node (node (lf 963853893275631750) (lf 3408255) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996995749) (lf 139650057355316) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107619411) (lf 1080987063388209206) (lf 6107619411) (lf 6107619411)) (node (lf 16175194289) (lf 16846094424) (lf 16175194289) (lf 16175194289))) (node (node (lf 990895282450497676) (lf 1116987274514333740) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9224227823600260169882) (lf 136355548954736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048137830297584074776) (lf 9372026965513663807564) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521802424) (lf 5903633724897170210836) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 598041) (lf 3522861) (lf 6936804524210208047140) (lf 598041)) (node (lf 3154485291) (lf 981896877879017548) (lf 3154485291) (lf 3154485291)) (node (lf 15503909063) (lf 8264979110216524578862) (lf 15503909063) (lf 15503909063)) (node (lf 843875) (lf 1130507970007253012) (lf 843875) (lf 843875))) (node (node (lf 5435957261) (lf 3318163) (lf 118760007204926) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 1144039658604183652) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027382927) (lf 1144013269855010868) (lf 14027382927) (lf 14027382927)) (node (lf 1958059) (lf 11811971120) (lf 1958059) (lf 1958059))) (node (node (lf 12416393367) (lf 1105974) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930791) (lf 123157785346106) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531272257522401300) (lf 981886979388637242) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007267) (lf 82472767504396) (lf 2007267) (lf 2007267))) (node (node (lf 1335331) (lf 1035923580733145134) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 8043591158634331406380) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905947) (lf 1144037459110920276) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204310257855) (lf 103364025614356) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 548883) (lf 3178765) (lf 990896381692985366) (lf 548883)) (node (lf 88255274414894044227608580) (lf 1035926879268028468) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12685025441) (lf 8412634126500250615852) (lf 12685025441) (lf 12685025441)) (node (lf 14832853197) (lf 8412724223781565628506) (lf 14832853197) (lf 14832853197))) (node (node (lf 1006739467) (lf 3506491) (lf 990910676418101286) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 126452763508820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107537483) (lf 8412697177994545545262) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 1022431474957811738) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (node (lf 11879686313) (lf 125355869110316) (lf 11879686313) (lf 11879686313)) (node (lf 53331750395921) (lf 918836583665713206) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177901) (lf 15235252284) (lf 16175177901) (lf 16175177901))) (node (node (lf 14698373275) (lf 16107233392) (lf 14698373275) (lf 14698373275)) (node (lf 11511308765289750364184) (lf 16107044948) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 119311441649815) (lf 9371972912422530613306) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 108861046964236) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 104463939911706) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 123154228576310) (lf 56628540153895) (lf 56628540153895)) (node (lf 14161633475) (lf 9371909854331165917228) (lf 14161633475) (lf 14161633475)) (node (lf 17114587355) (lf 1022405085738827788) (lf 17114587355) (lf 17114587355))) (node (node (lf 42334217707533) (lf 3260743) (lf 122057602613296) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 1144031961552699399) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124496039062568972) (lf 837768490630168628) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16711983273) (lf 1022439171941974048) (lf 16711983273) (lf 16711983273))) (node (node (lf 10268876947) (lf 3473785) (lf 10268876947) (lf 10268876947)) (node (lf 12550824083) (lf 139649654702126) (lf 12550824083) (lf 12550824083)) (node (lf 16174948497) (lf 136347495596086) (lf 16174948497) (lf 16174948497)) (node (lf 17114718439) (lf 1022435876628267088) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832378005) (lf 981879285692973100) (lf 14832378005) (lf 14832378005)) (node (lf 11584834534455804051498) (lf 125359358771296) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526426882133) (lf 8412697194487219961932) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161176) (lf 91268994875406) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1237127) (lf 3326241) (lf 107762877497376) (lf 1237127)) (node (lf 3825606697) (lf 1008908580172857402) (lf 3825606697) (lf 3825606697)) (node (lf 1026930679425286276) (lf 7527082325669036064814) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025179297) (lf 1022425976594284558) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1215997189231337478) (lf 3424599) (lf 990899682778054716) (lf 1215997189231337478)) (node (lf 97318524510375) (lf 1035951068658057312) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629901) (lf 8265060178308352278580) (lf 130306960629901) (lf 130306960629901)) (node (lf 811083) (lf 1022431475763118118) (lf 811083) (lf 811083))) (node (node (lf 1677910037) (lf 9060139013) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025317) (lf 14362001462) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134467) (lf 1117018059967332406) (lf 14430134467) (lf 14430134467)) (node (lf 132507057660081) (lf 15235530846) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1297089471455625232) (lf 810743599498428462) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4094124077) (lf 783720896786710572) (lf 4094124077) (lf 4094124077)) (node (lf 123709622509721) (lf 1035945568885194836) (lf 123709622509721) (lf 123709622509721)) (node (lf 3113068) (lf 6789122476433113088020) (lf 3113068) (lf 3113068)))) (node (node (node (lf 1187975) (lf 3260721) (lf 114360215797796) (lf 1187975)) (node (lf 11745468587) (lf 1008918475777507404) (lf 11745468587) (lf 11745468587)) (node (lf 5436416071) (lf 8043699246124900122670) (lf 5436416071) (lf 5436416071)) (node (lf 1892579) (lf 124809334915092) (lf 1892579) (lf 1892579))) (node (node (lf 9731956877) (lf 3490145) (lf 14765555780) (lf 9731956877)) (node (lf 8781505959783715618958) (lf 1117019160351539302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966939847) (lf 8855401024664405458996) (lf 14966939847) (lf 14966939847)) (node (lf 2056363) (lf 882806688678707256) (lf 2056363) (lf 2056363))) (node (node (lf 14563877013) (lf 13691314252) (lf 14563877013) (lf 14563877013)) (node (lf 65424767508503) (lf 136351925076026) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232775721031) (lf 1144016568389894202) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 6493974566855176880140) (lf 2023651) (lf 2023651))) (node (node (lf 11208532131) (lf 1144009971790233646) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 9371756731943835041836) (lf 69823216705583) (lf 69823216705583)) (node (lf 1558297154224275482) (lf 1144040757645852756) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1148555360443547838) (lf 14765162516) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 990900779739562006) (lf 1335429)) (node (lf 99517413531813) (lf 1116991672560844852) (lf 99517413531813) (lf 99517413531813)) (node (lf 104466222612640) (lf 981879282807242796) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332690034775) (lf 8855464095949909688410) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 5033385995) (lf 3277117) (lf 14765309990) (lf 5033385995)) (node (lf 97318390292621) (lf 136348368306260) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698520779) (lf 8412724199592309817390) (lf 14698520779) (lf 14698520779)) (node (lf 9076870067985174806694) (lf 16845586458) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161191059) (lf 3457393) (lf 14161191059) (lf 14161191059)) (node (lf 16174686377) (lf 98967723868206) (lf 16174686377) (lf 16174686377)) (node (lf 12396644407632368042000) (lf 1116994970222805046) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1080994217999302828) (lf 1022435875420307518) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10805797013) (lf 17046741118) (lf 10805797013) (lf 10805797013)) (node (lf 12416622745) (lf 123159664394326) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 1008918473160163404) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 122055186694156) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 303109) (lf 3277079) (lf 90170691190816) (lf 303109)) (node (lf 127005338427555) (lf 126452763508790) (lf 127005338427555) (lf 127005338427555)) (node (lf 46734412161093) (lf 8855419034664868462636) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018385) (lf 1022418279878557708) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9887797121270329483268) (lf 3178833) (lf 104465953177656) (lf 9887797121270329483268)) (node (lf 8707709974640019669132) (lf 1026940570734198874) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849541) (lf 1008905279020384308) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117024664420122792) (lf 1022408385884373028) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 12080283700) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556881) (lf 1080981565829988406) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718383) (lf 15235416144) (lf 17114718383) (lf 17114718383))) (node (node (lf 12684796045) (lf 1008900883457245228) (lf 12684796045) (lf 12684796045)) (node (lf 103916399648939) (lf 139653010145376) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526963769429) (lf 8486511192379956658252) (lf 66526963769429) (lf 66526963769429)) (node (lf 206716306915384) (lf 103363622961166) (lf 206716306915384) (lf 206716306915384)))) (node (node (node (lf 598023) (lf 3227941) (lf 990910676015448096) (lf 598023)) (node (lf 1384615) (lf 1035930177937129530) (lf 1384615) (lf 1384615)) (node (lf 12027664485213765386246) (lf 8264952088618760306734) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123709622460577) (lf 15234875406) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 783705509597364358) (lf 3227993) (lf 118759872987196) (lf 783705509597364358)) (node (lf 97318524477583) (lf 1117015861950873696) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 9371864822732938641460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958125) (lf 16845684774) (lf 1958125) (lf 1958125))) (node (node (lf 2214797333) (lf 11543814188) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 15435874358) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 981902380672499858) (lf 1117024657037197366) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974931) (lf 7674485122781442850828) (lf 974931) (lf 974931))) (node (node (lf 1297089471455625232) (lf 95666437783598) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685107373) (lf 8264925065921484406828) (lf 12685107373) (lf 12685107373)) (node (lf 136904298930329) (lf 1026940568519524436) (lf 136904298930329) (lf 136904298930329)) (node (lf 25502253116) (lf 990882087907393556) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1187973) (lf 3408183) (lf 96768163708966) (lf 1187973)) (node (lf 11745452195) (lf 1080976069681348684) (lf 11745452195) (lf 11745452195)) (node (lf 5973352521) (lf 9371864819434403758126) (lf 5973352521) (lf 5973352521)) (node (lf 1603340847750594628) (lf 1022413882503069718) (lf 1603340847750594628) (lf 1603340847750594628))) (node (node (lf 10805715085) (lf 3424613) (lf 14765572166) (lf 10805715085)) (node (lf 62125695672361) (lf 1144046255673950320) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040648847) (lf 8855419039062914973748) (lf 16040648847) (lf 16040648847)) (node (lf 7584194661) (lf 12348842040) (lf 7584194661) (lf 7584194661))) (node (node (lf 7969822190145161576596) (lf 14362001413) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 65424633159703) (lf 119860458373196) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470487) (lf 8265123232001670463546) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056403) (lf 6936723446222775697420) (lf 2056403) (lf 2056403))) (node (node (lf 12013854883) (lf 837768495663366196) (lf 12013854883) (lf 12013854883)) (node (lf 17114325179) (lf 1080958476085542956) (lf 17114325179) (lf 17114325179)) (node (lf 122610379350219) (lf 8412697199984778100822) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195139) (lf 6789122477532624715798) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 7305658333195195957270) (lf 90119)) (node (lf 29140078338083) (lf 963869282075574279) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819341489) (lf 8412553061706957799468) (lf 12819341489) (lf 12819341489)) (node (lf 9224371956933029675210) (lf 8855446079352376918102) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 1384593) (lf 3227961) (lf 103365233573926) (lf 1384593)) (node (lf 6862972516324592599178) (lf 117656804573268) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 1080959575597416494) (lf 14027399365) (lf 14027399365)) (node (lf 16443547845) (lf 124809334931478) (lf 16443547845) (lf 16443547845))) (node (node (lf 14027202705) (lf 3424615) (lf 122059750096976) (lf 14027202705)) (node (lf 97318524526761) (lf 11543167020) (lf 97318524526761) (lf 97318524526761)) (node (lf 1071978771065159822) (lf 9371954894725486215220) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7315693645) (lf 1022425979681292348) (lf 7315693645) (lf 7315693645))) (node (node (lf 1270064574753816586) (lf 14630838362) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1515577) (lf 136353133035596) (lf 1515577) (lf 1515577)) (node (lf 122610110882003) (lf 8486511182484352008250) (lf 122610110882003) (lf 122610110882003)) (node (lf 9224480056518695862450) (lf 96766418878476) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1597575) (lf 3260687) (lf 122055857782806) (lf 1597575)) (node (lf 8412490009117514285188) (lf 112159112134710) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4765294659) (lf 1144008871808499756) (lf 4765294659) (lf 4765294659)) (node (lf 15101321435) (lf 8855473106447699329120) (lf 15101321435) (lf 15101321435))) (node (node (lf 10403045515) (lf 3195205) (lf 7969876242132420296752) (lf 10403045515)) (node (lf 130304007577765) (lf 1008923973335646294) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698504387) (lf 8486529190285791756334) (lf 14698504387) (lf 14698504387)) (node (lf 16175128745) (lf 1022421579755667488) (lf 16175128745) (lf 16175128745))) (node (node (lf 14161240211) (lf 3473779) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 117659421818926) (lf 3959857203) (lf 3959857203)) (node (lf 15101206733) (lf 1035940071326974006) (lf 15101206733) (lf 15101206733)) (node (lf 8523735143) (lf 15235268670) (lf 8523735143) (lf 8523735143))) (node (node (lf 12684845205) (lf 810742499986800684) (lf 12684845205) (lf 12684845205)) (node (lf 16711622809) (lf 139652339056726) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 8043744298613848326220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 6125039686479826386958) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1613957) (lf 3244315) (lf 96767761055776) (lf 1613957)) (node (lf 1035923583015338118) (lf 139646432886791) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115941660810297348) (lf 9371954890327439704108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315872) (lf 15234859020) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 13758505101) (lf 3375445) (lf 990910677626060856) (lf 13758505101)) (node (lf 34637904994343) (lf 1080983766396960858) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 8264979113515059462196) (lf 114912724033677) (lf 114912724033677)) (node (lf 909421) (lf 1130511269615927332) (lf 909421) (lf 909421))) (node (node (lf 10256777044238889312262) (lf 3539325) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11363464596172608782356) (lf 126455917625396) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1728595) (lf 1117012562409111606) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171696) (lf 1022439175700070488) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 990879889287708812) (lf 1035922481355735084) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9224227824150620029082) (lf 131956831289446) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769369) (lf 9371972922318135263308) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114361) (lf 118756785979406) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 335889) (lf 3375405) (lf 6936723459416915230756) (lf 335889)) (node (lf 1450153) (lf 112159112200268) (lf 1450153) (lf 1450153)) (node (lf 14430036163) (lf 1008901980485500974) (lf 14430036163) (lf 14430036163)) (node (lf 1013431976446263456) (lf 1022418280415428628) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 5435957263) (lf 3440987) (lf 108864402407486) (lf 5435957263)) (node (lf 96218744414351) (lf 1080989263820882020) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027415695) (lf 1035926877187506228) (lf 14027415695) (lf 14027415695)) (node (lf 1958115) (lf 1022431476434206768) (lf 1958115) (lf 1958115))) (node (node (lf 5973155865) (lf 442373) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930803) (lf 12482936890) (lf 34638441930803) (lf 34638441930803)) (node (lf 1531272257522516036) (lf 9150503897146556252218) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1666396739890462770) (lf 8191020978444014092300) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1843361) (lf 1008901983103090734) (lf 1843361) (lf 1843361)) (node (lf 12685058221) (lf 6862999537914772619308) (lf 12685058221) (lf 12685058221)) (node (lf 9150593986187843141784) (lf 1026943867054456916) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1720444884563509310) (lf 7969822183543728963604) (lf 1720444884563509310) (lf 1720444884563509310))))) (node (node (node (node (lf 286731) (lf 3260681) (lf 990893083158052886) (lf 286731)) (node (lf 88255274378863047984037892) (lf 1008905281637974068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819243169) (lf 7896125292435443646508) (lf 12819243169) (lf 12819243169)) (node (lf 9224371956382669815962) (lf 8855473100950141190230) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1646761) (lf 3391803) (lf 107763280150566) (lf 1646761)) (node (lf 26941055082509) (lf 123151745449991) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712329) (lf 8265105211006091182126) (lf 1712329) (lf 1712329)) (node (lf 9003074083391570215076) (lf 1022413882771505178) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812111379) (lf 3441003) (lf 14899970142) (lf 1812111379)) (node (lf 11879702697) (lf 117659287601196) (lf 11879702697) (lf 11879702697)) (node (lf 53331750395977) (lf 8855473082258443518004) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315497005) (lf 120958896332860) (lf 7315497005) (lf 7315497005))) (node (node (lf 14698111123) (lf 15436128358) (lf 14698111123) (lf 14698111123)) (node (lf 66524279119913) (lf 15033172052) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804653084887) (lf 8486529196882861523002) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 103363488743436) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3227925) (lf 96767358402586) (lf 1335443)) (node (lf 1368103) (lf 117656804573238) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 8486466138791496826924) (lf 14161584323) (lf 14161584323)) (node (lf 17114603743) (lf 9371981942711529554020) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624369291) (lf 3162439) (lf 114361021104176) (lf 13624369291)) (node (lf 103915460010125) (lf 1080981567373705302) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 8855473078959908634670) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175112393) (lf 1022435873407041568) (lf 16175112393) (lf 16175112393))) (node (node (lf 10182981044251920580612) (lf 3408249) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12148170915) (lf 126455514972206) (lf 12148170915) (lf 12148170915)) (node (lf 16174948553) (lf 119852807913526) (lf 16174948553) (lf 16174948553)) (node (lf 17114734831) (lf 1022435875957178438) (lf 17114734831) (lf 17114734831))) (node (node (lf 14832607387) (lf 94566926155820) (lf 14832607387) (lf 14832607387)) (node (lf 34638710399003) (lf 131956025983066) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 8855401037858544992332) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 87970459942926) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 319495) (lf 3244321) (lf 103364830920736) (lf 319495)) (node (lf 3825541159) (lf 981886982274367546) (lf 3825541159) (lf 3825541159)) (node (lf 125907840344261) (lf 9372062976718496792620) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212113) (lf 1022408384407977998) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1171471) (lf 3490133) (lf 122058139484216) (lf 1171471)) (node (lf 34637770711055) (lf 1026943869269082208) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629957) (lf 918833285667848244) (lf 130306960629957) (lf 130306960629957)) (node (lf 909411) (lf 16845668388) (lf 909411) (lf 909411))) (node (node (lf 117657945956486) (lf 3441023) (lf 117657945956486) (lf 117657945956486)) (node (lf 99517816152213) (lf 12482723894) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586627) (lf 1117015860944044086) (lf 6107586627) (lf 6107586627)) (node (lf 132507191877809) (lf 1802339) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 990895282853150860) (lf 1116987274648551468) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1548349) (lf 139654083887216) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297449857048) (lf 981902372551442516) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2089211) (lf 6789077440436839301140) (lf 2089211) (lf 2089211)))) (node (node (node (lf 598057) (lf 3408175) (lf 101166076067876) (lf 598057)) (node (lf 3959791659) (lf 981896878013235276) (lf 3959791659) (lf 3959791659)) (node (lf 8486466154191170060422) (lf 8412553062806469427246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811075) (lf 1130511268542185492) (lf 811075) (lf 811075))) (node (node (lf 3288604689) (lf 3375457) (lf 14765506622) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 1144039658738401380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845521) (lf 8265105214304626065460) (lf 16040845521) (lf 16040845521)) (node (lf 1859787) (lf 15235153968) (lf 1859787) (lf 1859787))) (node (node (lf 14563877015) (lf 12483338298) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930775) (lf 125356808634426) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 1008908577555513402) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 6493947545257412608012) (lf 2007251) (lf 2007251))) (node (node (lf 2617548835) (lf 1080959577006932014) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 8264952087519248678956) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1080989262411497556) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 104463537258516) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 104463671476246) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 1035926879402246196) (lf 99517413499043) (lf 99517413499043)) (node (lf 12416589985) (lf 8855355984270085161004) (lf 12416589985) (lf 12416589985)) (node (lf 15101305037) (lf 8855446081551400173658) (lf 15101305037) (lf 15101305037))) (node (node (lf 1812045835) (lf 3522875) (lf 8191327237512327004198) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 126452897726548) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107521035) (lf 8486484154289517969454) (lf 6107521035) (lf 6107521035)) (node (lf 16040911015) (lf 1130522264061280282) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3375473) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 131952938975276) (lf 11879686289) (lf 11879686289)) (node (lf 62127843418129) (lf 981886979388424246) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906676941) (lf 16845865020) (lf 15906676941) (lf 15906676941))) (node (node (lf 120409073868947) (lf 16644087928) (lf 120409073868947) (lf 120409073868947)) (node (lf 11511308765289750265880) (lf 16643981396) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804250415255) (lf 9372026955618059157562) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 114358605185036) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1089541) (lf 3162391) (lf 114359544709146) (lf 1089541)) (node (lf 56628540137507) (lf 123154362794038) (lf 56628540137507) (lf 56628540137507)) (node (lf 8338874188302428700867) (lf 8265123224305089069100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587351) (lf 1022407284762116108) (lf 17114587351) (lf 17114587351))) (node (node (lf 9887652990688889487364) (lf 3342663) (lf 990895284463042616) (lf 9887652990688889487364)) (node (lf 8707709976289488486564) (lf 1008926169741606917) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 918833285130797108) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712081609) (lf 10738229280) (lf 16712081609) (lf 16712081609))) (node (node (lf 12147925139) (lf 3187075) (lf 12147925139) (lf 12147925139)) (node (lf 837768498751226002) (lf 12080037940) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709085556937) (lf 139646433132598) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958119) (lf 124809335406672) (lf 1958119) (lf 1958119))) (node (node (lf 12684894349) (lf 981879282806915079) (lf 12684894349) (lf 12684894349)) (node (lf 11584825526706189451290) (lf 126458870415456) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332287348809) (lf 8486484170782192386124) (lf 53332287348809) (lf 53332287348809)) (node (lf 206716307161144) (lf 7674638246268285353998) (lf 206716307161144) (lf 206716307161144)))) (node (node (node (lf 1368199) (lf 3506467) (lf 108862389141536) (lf 1368199)) (node (lf 11342766245) (lf 1026922978548154426) (lf 11342766245) (lf 11342766245)) (node (lf 1026932878448541828) (lf 810743596075876398) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890961617) (lf 1022431474152505358) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9731956875) (lf 3490135) (lf 107764756545596) (lf 9731956875)) (node (lf 105015240155307) (lf 1080987064797626464) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854109071898132676) (lf 8412634130898297126964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811051) (lf 124809335062566) (lf 811051) (lf 811051))) (node (node (lf 2214797335) (lf 8925921287) (lf 2214797335) (lf 2214797335)) (node (lf 134702591025301) (lf 14630469686) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 1144039658134208566) (lf 14430134419) (lf 14430134419)) (node (lf 16174948529) (lf 16846143582) (lf 16174948529) (lf 16174948529))) (node (node (lf 158336117121048) (lf 95666437537838) (lf 158336117121048) (lf 158336117121048)) (node (lf 4094074925) (lf 6862972516317008347180) (lf 4094074925) (lf 4094074925)) (node (lf 136903762043081) (lf 1080981565829988436) (lf 136903762043081) (lf 136903762043081)) (node (lf 25502253116) (lf 7969714097152671875092) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1253511) (lf 3309873) (lf 118758262374436) (lf 1253511)) (node (lf 11611234467) (lf 1026932874152804428) (lf 11611234467) (lf 11611234467)) (node (lf 5973286983) (lf 8265060175009817395246) (lf 5973286983) (lf 5973286983)) (node (lf 1859779) (lf 15234924564) (lf 1859779) (lf 1859779))) (node (node (lf 10805715087) (lf 3514795) (lf 122058944790596) (lf 10805715087)) (node (lf 8781505959233624260750) (lf 1117019160485757030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966939791) (lf 9150548929844295155764) (lf 14966939791) (lf 14966939791)) (node (lf 1663147) (lf 1022424879901212728) (lf 1663147) (lf 1663147))) (node (node (lf 12416458905) (lf 688133) (lf 12416458905) (lf 12416458905)) (node (lf 34638307680279) (lf 139650460008506) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232775720983) (lf 8043744288718243676218) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 7674566187574735667212) (lf 2023635) (lf 2023635))) (node (node (lf 11476967587) (lf 1144009971924451374) (lf 11476967587) (lf 11476967587)) (node (lf 69823216672815) (lf 837764092583657516) (lf 69823216672815) (lf 69823216672815)) (node (lf 1558297154224209946) (lf 1117024657037197396) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1148555359906676926) (lf 122055723565076) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 108861718052886) (lf 1597573)) (node (lf 125905692598437) (lf 1116991672695062580) (lf 125905692598437) (lf 125905692598437)) (node (lf 104466222547104) (lf 1008900880974118956) (lf 104466222547104) (lf 104466222547104)) (node (lf 69825498701915) (lf 9150666044325327929434) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 9597722763) (lf 3309885) (lf 122056931524646) (lf 9597722763)) (node (lf 95119232770189) (lf 136348502523988) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 8486511175887282241582) (lf 13758980235) (lf 13758980235)) (node (lf 16175128805) (lf 1022407286104293408) (lf 16175128805) (lf 16175128805))) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 11677384750) (lf 16174686353) (lf 16174686353)) (node (lf 12396716465226405969936) (lf 112155823800374) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1957999) (lf 1130522266477199422) (lf 1957999) (lf 1957999))) (node (node (lf 10805797005) (lf 17046683655) (lf 10805797005) (lf 10805797005)) (node (lf 16711622837) (lf 125358687682646) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068439) (lf 1026932871938080844) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 81373390077966) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 565253) (lf 3293463) (lf 6789149504627947126816) (lf 565253)) (node (lf 783718705347707014) (lf 131950321729590) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 55531042054213) (lf 9371927868729675431980) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018337) (lf 1022420478901846028) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 11610988683) (lf 3211601) (lf 990899682509619256) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 1026940570868416602) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 1144013269854765108) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080990369708572840) (lf 1022413883442593828) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 47832446984211) (lf 3416479) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538930286613) (lf 117659824472116) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579089) (lf 1117010363385823286) (lf 132505178579089) (lf 132505178579089)) (node (lf 1958063) (lf 16846028880) (lf 1958063) (lf 1958063))) (node (node (lf 14832279693) (lf 1008900883591462956) (lf 14832279693) (lf 14832279693)) (node (lf 105015911276715) (lf 126459138850916) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332377) (lf 8855446073854818779212) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130777) (lf 104463134605326) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 139269) (lf 3260709) (lf 118757993938976) (lf 139269)) (node (lf 11879653541) (lf 1080966174076698682) (lf 11879653541) (lf 11879653541)) (node (lf 12027736542807803314182) (lf 8855247898978539700270) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1013431976714764496) (lf 16845488142) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1187857) (lf 3277145) (lf 999920076172542012) (lf 1187857)) (node (lf 131403519221927) (lf 1144037459580928096) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 963869282075836468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941731) (lf 1022418282294476848) (lf 1941731) (lf 1941731))) (node (node (lf 3825410069) (lf 11543830572) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 16107044918) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369477) (lf 8043699252721969889338) (lf 48933972369477) (lf 48933972369477)) (node (lf 974899) (lf 78074720927756) (lf 974899) (lf 974899))) (node (node (lf 1319065) (lf 95666572001326) (lf 1319065) (lf 1319065)) (node (lf 1548475) (lf 8855220876281263800364) (lf 1548475) (lf 1548475)) (node (lf 1117015867454570696) (lf 1035947767908483156) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2089087) (lf 90169885884436) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1253509) (lf 3424567) (lf 6936804525309719674918) (lf 1253509)) (node (lf 12550791339) (lf 1117004866700378188) (lf 12550791339) (lf 12550791339)) (node (lf 13490512069) (lf 963865983540953134) (lf 13490512069) (lf 13490512069)) (node (lf 1603340847750594596) (lf 1022420479572934678) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 11879456909) (lf 3457381) (lf 990910679236673616) (lf 11879456909)) (node (lf 62125695672337) (lf 1144046255808168048) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040845455) (lf 9371927873127721943092) (lf 16040845455) (lf 16040845455)) (node (lf 925805) (lf 15235219512) (lf 925805) (lf 925805))) (node (node (lf 1269787) (lf 14362386518) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855654) (lf 123158993305676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641372183) (lf 8412697184591615311930) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 8191102043237306908684) (lf 2056371) (lf 2056371))) (node (node (lf 12013887651) (lf 918833288956182580) (lf 12013887651) (lf 12013887651)) (node (lf 17114325167) (lf 1144008871808253996) (lf 17114325167) (lf 17114325167)) (node (lf 122610379350171) (lf 8855419057754612645974) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227907) (lf 7969714098252183502870) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155655) (lf 3178761) (lf 990883187553255446) (lf 155655)) (node (lf 29140078370853) (lf 981883683739484212) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819341473) (lf 9150422824656682041388) (lf 12819341473) (lf 12819341473)) (node (lf 9224371956933029675162) (lf 9371954913417183887446) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 1646737) (lf 3277113) (lf 990896382766727206) (lf 1646737)) (node (lf 1417261) (lf 119855693643860) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 1116988373153251374) (lf 14564270277) (lf 14564270277)) (node (lf 16443547813) (lf 16845553686) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674638256168252850316) (lf 3457383) (lf 999920078051590232) (lf 7674638256168252850316)) (node (lf 11879702701) (lf 102266124582956) (lf 11879702701) (lf 11879702701)) (node (lf 1071978771065127054) (lf 8486529193584326639668) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7315693613) (lf 1022431477239513148) (lf 7315693613) (lf 7315693613))) (node (node (lf 1270064576834265106) (lf 15033475168) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 31339772813353) (lf 139651667968076) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748167) (lf 8855446063959214129210) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114405) (lf 8191183108030599725068) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1204363) (lf 3326223) (lf 87971265249306) (lf 1204363)) (node (lf 8412526037914533249156) (lf 112159246352438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5033746499) (lf 8043744281021662281772) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862875) (lf 9371981940512506298464) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 11476787339) (lf 3227973) (lf 107763951239216) (lf 11476787339)) (node (lf 103915728511117) (lf 1026938371845161046) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504331) (lf 8855464071760653877294) (lf 14698504331) (lf 14698504331)) (node (lf 16711999689) (lf 1022424878290599968) (lf 16711999689) (lf 16711999689))) (node (node (lf 7748434236364146507923) (lf 3506547) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 119858445107246) (lf 3959873587) (lf 3959873587)) (node (lf 16174948557) (lf 1117004865827602486) (lf 16174948557) (lf 16174948557)) (node (lf 7449927727) (lf 16845881406) (lf 7449927727) (lf 7449927727))) (node (node (lf 14832328853) (lf 94566925910060) (lf 14832328853) (lf 14832328853)) (node (lf 1116994424494424216) (lf 123159932829786) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076770979996205891734) (lf 8265105227498765598796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 6493974567954688507918) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1105927) (lf 3277083) (lf 7969822190140798730272) (lf 1105927)) (node (lf 1384489) (lf 918836587491065914) (lf 1384489) (lf 1384489)) (node (lf 97926681115943860034904068) (lf 8855464070661142249516) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1585320401457250336) (lf 16845471756) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112711552868493) (lf 3391829) (lf 118759604551736) (lf 112711552868493)) (node (lf 26941189316623) (lf 1117012563281772634) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960662733) (lf 8412553066105004310580) (lf 130306960662733) (lf 130306960662733)) (node (lf 893027) (lf 1022431475628900388) (lf 893027) (lf 893027))) (node (node (lf 118207768879251) (lf 3359103) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740197) (lf 131953475846196) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 1026943867054456886) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510795824) (lf 14496325720) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 990895282853200020) (lf 1080958477495304236) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9224227824150619963546) (lf 136354877866086) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103971162662587912732344344) (lf 8855473095452583051340) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641107641) (lf 14765113358) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 598033) (lf 3440941) (lf 91270471270436) (lf 598033)) (node (lf 1515689) (lf 112159246417996) (lf 1515689) (lf 1515689)) (node (lf 15503777987) (lf 1026916379263418414) (lf 15503777987) (lf 15503777987)) (node (lf 1013430876934635680) (lf 1022420479438716948) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 2214731789) (lf 3473755) (lf 114361960628286) (lf 2214731789)) (node (lf 105015105904783) (lf 1080989263955099748) (lf 105015105904783) (lf 105015105904783)) (node (lf 14966988999) (lf 1080962874132299828) (lf 14966988999) (lf 14966988999)) (node (lf 2056431) (lf 1022435874480783408) (lf 2056431) (lf 2056431))) (node (node (lf 10268893333) (lf 1089590) (lf 10268893333) (lf 10268893333)) (node (lf 31339772796967) (lf 117660227125306) (lf 31339772796967) (lf 31339772796967)) (node (lf 1531272257522515988) (lf 9371864826031473524794) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023669) (lf 81373255860236) (lf 2023669) (lf 2023669))) (node (node (lf 15100813465) (lf 1026916381478387758) (lf 15100813465) (lf 15100813465)) (node (lf 1548469) (lf 7527082324569524437036) (lf 1548469) (lf 1548469)) (node (lf 1117015867454455960) (lf 1035951066443415636) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1720444884026638398) (lf 990893083023835156) (lf 1720444884026638398) (lf 1720444884026638398))))) (node (node (node (node (lf 548875) (lf 3293449) (lf 101165136543766) (lf 548875)) (node (lf 88255274414891845003001860) (lf 1026919680013271092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685090993) (lf 8043699245025388494892) (lf 12685090993) (lf 12685090993)) (node (lf 123709890977997) (lf 9150666042126304673878) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 7379454317793767374980) (lf 3440955) (lf 108862791794726) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 123154362794068) (lf 33538393350157) (lf 33538393350157)) (node (lf 1777865) (lf 9371909855430677545006) (lf 1777865) (lf 1777865)) (node (lf 13208400242012121219142) (lf 1022420479841370138) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 3422724115) (lf 3457387) (lf 3422724115) (lf 3422724115)) (node (lf 11879702673) (lf 119858310889516) (lf 11879702673) (lf 11879702673)) (node (lf 62127843418185) (lf 9371981916323250487348) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177957) (lf 124809335242812) (lf 16175177957) (lf 16175177957))) (node (node (lf 12550627467) (lf 15436144742) (lf 12550627467) (lf 12550627467)) (node (lf 66524279119897) (lf 15301640276) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610110881943) (lf 8855464078357723643962) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523817079) (lf 104463000387596) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597587) (lf 3277077) (lf 101165404979226) (lf 1597587)) (node (lf 30239321546787) (lf 119855693643830) (lf 30239321546787) (lf 30239321546787)) (node (lf 13624729795) (lf 8855401020266358947884) (lf 13624729795) (lf 13624729795)) (node (lf 14967070935) (lf 9372026978707803340900) (lf 14967070935) (lf 14967070935))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 118759067680816) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 1117010364258517078) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124497688531386436) (lf 9150620984139798331438) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175112361) (lf 120957017284640) (lf 16175112361) (lf 16175112361))) (node (node (lf 83418980840614172431630340) (lf 3424633) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 131953073193006) (lf 12148170899) (lf 12148170899)) (node (lf 16175079633) (lf 123151745450038) (lf 16175079633) (lf 16175079633)) (node (lf 1974511) (lf 124809335324742) (lf 1974511) (lf 1974511))) (node (node (lf 10805747853) (lf 963864887317676076) (lf 10805747853) (lf 10805747853)) (node (lf 33539064487963) (lf 136354072559706) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332287348821) (lf 9371909871923351961676) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050661371723990) (lf 90169483231246) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 581639) (lf 3277089) (lf 104464342564896) (lf 581639)) (node (lf 3288670245) (lf 1008908577555300357) (lf 3288670245) (lf 3288670245)) (node (lf 918844288368394372) (lf 810743594062610478) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025212065) (lf 1022413881966198798) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1215980696489771014) (lf 3359063) (lf 990896384243122236) (lf 1215980696489771014)) (node (lf 61026049777679) (lf 1026943869403299936) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 7896125296833490157620) (lf 121509793800333) (lf 121509793800333)) (node (lf 909387) (lf 1022420480646676518) (lf 909387) (lf 909387))) (node (node (lf 117657878806662) (lf 3473791) (lf 117657878806662) (lf 117657878806662)) (node (lf 103916265447573) (lf 13690830902) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107586579) (lf 1144037459110920246) (lf 6107586579) (lf 6107586579)) (node (lf 16175177937) (lf 1859804) (lf 16175177937) (lf 16175177937))) (node (node (lf 1318945) (lf 1144008872278605868) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 139654620758136) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709622509769) (lf 1008923970718318676) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056411) (lf 82473304375316) (lf 2056411) (lf 2056411)))) (node (node (node (lf 79791760605869320014184452) (lf 3440943) (lf 103365099356196) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 1008918473160097797) (lf 3959808043) (lf 3959808043)) (node (lf 1646665) (lf 9371783754641110941742) (lf 1646665) (lf 1646665)) (node (lf 811043) (lf 1022431474555158548) (lf 811043) (lf 811043))) (node (node (lf 5436088337) (lf 3408225) (lf 122058542137406) (lf 5436088337)) (node (lf 8781442908838841073806) (lf 1080990363332509798) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966988943) (lf 8412679166894570913844) (lf 14966988943) (lf 14966988943)) (node (lf 1859755) (lf 16845766704) (lf 1859755) (lf 1859755))) (node (node (lf 10805780629) (lf 12483354682) (lf 10805780629) (lf 10805780629)) (node (lf 65425170178103) (lf 126456320278586) (lf 65425170178103) (lf 65425170178103)) (node (lf 48934106587207) (lf 1080966172667183162) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007219) (lf 84671790792716) (lf 2007219) (lf 2007219))) (node (node (lf 2886000675) (lf 1116988374025961518) (lf 2886000675) (lf 2886000675)) (node (lf 34638576148527) (lf 8412526040109193527340) (lf 34638576148527) (lf 34638576148527)) (node (lf 50033349713947) (lf 1144039658134208596) (lf 50033349713947) (lf 50033349713947)) (node (lf 1148555360443678942) (lf 107762072190996) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 990899680227917846) (lf 1138821)) (node (lf 125905692565667) (lf 1080962875541815348) (lf 125905692565667) (lf 125905692565667)) (node (lf 855787295642878112) (lf 9371864818334892130348) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123160135155916) (lf 9371954915616207143002) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 1812062219) (lf 3195197) (lf 118758396592166) (lf 1812062219)) (node (lf 97318390292645) (lf 131950321729620) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679563) (lf 8855419035764380090414) (lf 1679563) (lf 1679563)) (node (lf 16577781959) (lf 124809334964250) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403094675) (lf 3408241) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 136350985551916) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192777) (lf 1008908577555300406) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676909) (lf 1022431477373730878) (lf 15906676909) (lf 15906676909))) (node (node (lf 120409073868939) (lf 16644104312) (lf 120409073868939) (lf 120409073868939)) (node (lf 11511308765289616048152) (lf 17046683732) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976631447) (lf 963882476215369804) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800679) (lf 118756651761676) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 106501) (lf 3211543) (lf 118757591285786) (lf 106501)) (node (lf 56628540203047) (lf 125353251864630) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 8412697176895033917484) (lf 1613893) (lf 1613893)) (node (lf 1144037465621479638) (lf 1022408384273760268) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 9887797105876965343236) (lf 3457357) (lf 103366441533496) (lf 9887797105876965343236)) (node (lf 8707655931444491223180) (lf 1008926172224684122) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301387) (lf 963869282075590708) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712081577) (lf 15235022880) (lf 16712081577) (lf 16712081577))) (node (node (lf 12147957909) (lf 3219847) (lf 12147957909) (lf 12147957909)) (node (lf 1482805) (lf 102266661453876) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 1008923970718318646) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911023) (lf 1022439175163199568) (lf 16040911023) (lf 16040911023))) (node (node (lf 14832377997) (lf 981879285827190828) (lf 14832377997) (lf 14832377997)) (node (lf 11584834533905444192282) (lf 131956428636256) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526963769431) (lf 8855419052257054507084) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264353848) (lf 96766553096206) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 1630343) (lf 3178789) (lf 990906277968871456) (lf 1630343)) (node (lf 11879653543) (lf 1026922978682372154) (lf 11879653543) (lf 11879653543)) (node (lf 1026932878649892996) (lf 7896017207143898185774) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709890961569) (lf 1022435872199081998) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11745239183) (lf 3178841) (lf 108864268189756) (lf 11745239183)) (node (lf 97318524510351) (lf 1080987064931844192) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 8486421107193269551156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 614443) (lf 11140882470) (lf 614443) (lf 614443))) (node (node (lf 3825410071) (lf 8926167047) (lf 3825410071) (lf 3825410071)) (node (lf 103915996881045) (lf 15033172022) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569923) (lf 1117019159478976566) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919390896) (lf 5903597691702104670220) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 158336117121040) (lf 837765197128482862) (lf 158336117121040) (lf 158336117121040)) (node (lf 1423171021246464044) (lf 7895990184446622285868) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 136903762043033) (lf 1117010363385823316) (lf 136903762043033) (lf 136903762043033)) (node (lf 3113020) (lf 87970862596116) (lf 3113020) (lf 3113020)))) (node (node (node (lf 1384583) (lf 3424565) (lf 999920074561929252) (lf 1384583)) (node (lf 12550774955) (lf 1035940073407561804) (lf 12550774955) (lf 12550774955)) (node (lf 5436416069) (lf 8855355985369596788782) (lf 5436416069) (lf 5436416069)) (node (lf 1859747) (lf 16845537300) (lf 1859747) (lf 1859747))) (node (node (lf 11879456911) (lf 3375461) (lf 114362497499206) (lf 11879456911)) (node (lf 1450033) (lf 1144040758115811430) (lf 1450033) (lf 1450033)) (node (lf 16040845511) (lf 8265123228703135580212) (lf 16040845511) (lf 16040845511)) (node (lf 9224444023323630321834) (lf 1022431476971077688) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14563942553) (lf 1089620) (lf 14563942553) (lf 14563942553)) (node (lf 30239992635415) (lf 13690896460) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 8265105217603160948794) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023603) (lf 87970325725196) (lf 2023603) (lf 2023603))) (node (node (lf 12013838499) (lf 98964972421172) (lf 12013838499) (lf 12013838499)) (node (lf 1432213954964668462) (lf 1008900880973873196) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1558295504352788506) (lf 1144046255204073556) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 9408965512754617893054) (lf 84672461881366) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 114359276273686) (lf 1138823)) (node (lf 125906229469349) (lf 1144013270325116980) (lf 125906229469349) (lf 125906229469349)) (node (lf 104465954111648) (lf 1026915279752036396) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825498701911) (lf 8486529217773582450784) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 10403029131) (lf 3309887) (lf 101166881374256) (lf 10403029131)) (node (lf 103915460059277) (lf 139646903238740) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663171) (lf 8855446057362144362542) (lf 1663171) (lf 1663171)) (node (lf 16711999717) (lf 1022408385615937568) (lf 16711999717) (lf 16711999717))) (node (node (lf 12013723795) (lf 3359091) (lf 12013723795) (lf 12013723795)) (node (lf 8855234388183685070992) (lf 102266258800686) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12396716473473078722576) (lf 981896874993221686) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584211047) (lf 120959030550590) (lf 7584211047) (lf 7584211047))) (node (node (lf 12684894363) (lf 17046757502) (lf 12684894363) (lf 12684894363)) (node (lf 136901614280873) (lf 126458199326806) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804116066455) (lf 1035940071327039564) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 82472901722126) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1155205) (lf 3326231) (lf 7969741125347505913888) (lf 1155205)) (node (lf 8486285992611741450374) (lf 131950455947318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042086981) (lf 8486511174787770613804) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 1130511268005314572) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 13758472331) (lf 3244369) (lf 107764488110136) (lf 13758472331)) (node (lf 1433647) (lf 1035947769988956250) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 837768492375031860) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117019166727536808) (lf 1022418281489170468) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 10256632912558071889926) (lf 3441021) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339638464533) (lf 119858847760436) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353737) (lf 1144031961552699446) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 120960775381080) (lf 1974385) (lf 1974385))) (node (node (lf 14832607381) (lf 1026915281966759980) (lf 14832607381) (lf 14832607381)) (node (lf 105015911276699) (lf 131956697071716) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865737) (lf 9371954907919625748556) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130745) (lf 107761669537806) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 204805) (lf 3309861) (lf 999920074293493792) (lf 204805)) (node (lf 12416524453) (lf 1080966174210916410) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 9371756733043346669614) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8302034753247350751392) (lf 1022405086275698708) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1140973581) (lf 3342681) (lf 14765490236) (lf 1140973581)) (node (lf 105015240155279) (lf 1144037459715145824) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 981883680853753908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056429) (lf 1022420481317765168) (lf 2056429) (lf 2056429))) (node (node (lf 5972893717) (lf 11678031918) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 16643981366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369429) (lf 8265060181606887161914) (lf 48933972369429) (lf 48933972369429)) (node (lf 811091) (lf 5682263784414951669772) (lf 811091) (lf 811091))) (node (node (lf 15100813465) (lf 963865986829303854) (lf 15100813465) (lf 15100813465)) (node (lf 103916399665325) (lf 9150368781461153497132) (lf 103916399665325) (lf 103916399665325)) (node (lf 1008925627905540248) (lf 1080983764853276756) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 69826975096895) (lf 6936723450620822208532) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1384581) (lf 3473719) (lf 990893084231794726) (lf 1384581)) (node (lf 11745452171) (lf 1117004866834595916) (lf 11745452171) (lf 11745452171)) (node (lf 14027399367) (lf 981880382318870574) (lf 14027399367) (lf 14027399367)) (node (lf 13134568224772871192612) (lf 1130507970141470742) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 14026940557) (lf 3506533) (lf 118761215164496) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 1144050653720461432) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071978771065159878) (lf 8412724202890844700724) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7584194637) (lf 16845832248) (lf 7584194637) (lf 7584194637))) (node (node (lf 50031738707987) (lf 14362001415) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730989123407855638) (lf 125358016593996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317907479) (lf 8855419042361449857082) (lf 65427317907479) (lf 65427317907479)) (node (lf 1859795) (lf 91268860657676) (lf 1859795) (lf 1859795))) (node (node (lf 8338730055520019054755) (lf 918833289090400308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866543) (lf 837764094328520748) (lf 140200551866543) (lf 140200551866543)) (node (lf 121510733439131) (lf 9371927891819419615318) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260675) (lf 87970996813846) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p42022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144281528d902a24dc41b528b8f9e3d4432a85270c2d37ee30e8dfaa50f1da43b889e90d6a1f2c35587cf0e7e01f42ed81731cee00e494392898a4e185c7a852879e7a03bc7a88f3d0f9e1bc430b81ad0952070474d8e4709b2025422980b708522054798893708e622f428e52858a661d5a55dcabd1576023a93eca5714aa49d28b6c859101127a635186b504ce1aac37986e70806103c1d28f270eae3bbc299916d13d23b6c17682c513cd27a63e683a515da1f448b1927d14ae0fcc4f4480d901a04b4489882e8d2b01bc34a88dca5034a04405528391b64a0649488bea4ff0c640474a759e7a1bc4022803f09b23cac72384ad14e949f637986e72312023c02882f490b724a442d4aed95d62bb4047527b81f2023a93cc179011d49de188841ea4eb0c7418d808ea4e71cc41785271a41e4462937d24d0c161bdc2ac855704f249b613a8032a4d70ccc19891dea3df1f3439d91eea4d31f343d487330fe1499e1f888f2a46748cc3f848d39262234a44ac8a31129499618382f0a4c721fc930c91d120d46de1f891b6928f251c44587e324bf1d741d9525d91de191292dd159127149662a5861b0be1495e49e88eea4ab0f740c99222a4a7064c8a7525187ba488a927c7970e4a1f82926c6ed0efe182a925c4a10ded476e47191daa4931cf437b52478a4e140a922c49709a9490e244808ea2231f4488783c922220cc419991e2908324d44205241909e48fe34a806ea21f1f4437a82810506443a91ec84d110b24a4442523b8dfa1d1a444c8eb111148e62a58582a46f1f441ff87f4a46b1a6435f52338eee0f0a918c7210fc148be3988756921f243c36c522d8e5a1fba915c713094247fa914c7ab0fdd47863e8878306620ccc8f0860c9003200449d52278e12470a402c805244b24e43ea52238fa209f41fc83c6a44309f437b521f91c623848ed521d8a4a197a90dc7d104fa0ffc39d83c30eee1fda8e0c7192381486613b83e32383032415c48e1a382238290bc94911c1476e2fa85f30d9e476a8a8c7d1032e129c8a892158fa20a0c0cb83c8a4271cb43fa52118e5e4642479c79b0fc9238e4a3894b100a200449c88e32421200e40188f2a42317d4907c6c90fa5483608e814ea4171c843cd87e0a2471c2c89152098b5e160a903c2f7082d481638585e1a3e21f822eec5dd01161782901c70b0fb116a638491fa8b4716a43ba85a2a4031ca43cd83f50fc547fe39786f6a3fb128c24f8032a3f71f4c8fcd1c723ef1e5c39287e28d2719ac34951f58ce61cd423587ad0d3547ce24b91cea3e3471c3ec51ef87fe1fc28f6c6730cee08fa484c80512121b62485c6d905a2242c49e886ca3d71f6c8f4c6d91272252448451e784b6446a474c80311d1479649e88e2a3c7129c8f0c4a50065477e24e849900654776482894ca3b71d6c3f051d98cea19dc01951d7928222de48e88b6a3ab1d148e9c93b127a245a8e8d1151229473e38c9190a39b1c843f151cb8e2a1bda8e4c6710e2e46428e3d1b1128d47163f191c3928e470640289390fa546fe4378905926224128dec26b05f20b42890d1210db146ee3f491afa35e0b428dcc0c9057546de19383b2a36b09bc19383b6a36723848d8c949127121c648e8870a35f21c448e894ea35b045409c51ab872a01bc44386959226203216ec0550d2a0b7411f51a9808a028c25e80ca86c7010c12a81f3044d0d661ac876f06c5469e02a825705b208f28d2c15b021a04ac0ea91a39056062649b884a830f062400581868237039c0e84119823604643c251a180ca018404a80b4a33f0cac1e1519d8eee1e0c2d0458d8b0a16343c2519b808205c4047517f8d32120c8bf519983e608928cbd1910dee1f3c0cc51958e2a1c4435e519389e6464c23684e7085213528c9c47d08fe13528c8c7d104ee1bda8c7c735231b125c37b518b807e0abc26580caa2ff01548bf518980aa0964047518784a60e428c2c00d00020944105518384e61c648c0c49b0ded45fe120803108d945f602b8483011d45ee2049044a2f319cc3e687a90f0945de0cd819f06c145d60d781b506c145ce20584152145216649b8858a2e3095402a81f3048145be16c916aa2db015412c82410036023a8b5c05504ae090a8b4c00f000a0004037845b100e22b649a88aca2cf1f343d191648a6b14d404751658e760ff43f8516387460e940475161891a023a8afd15f0fb624e4402888b123e0ecc36a8764a2bf1b1c36587650766248c498888ea2bb020c2ef515b8e7a14228acc9491115455e193879b076e455689987e2a2a744fc32151518f06183235dc6bb0c19453e3e8827707b60f1a897c6690e0e44ba8a6c32b06c1452e2d78642a29320e44948822a28f1f3c24d860aa24b1f3c89251458fc2450e36785f0a2830e741ae513fa22a23b289ec1dd0436023a89dc7cf0aa218bc2508604a2731f3c2a8862f0942183289bc70b07aa1f5289ac7e70d8a1f52899c94b111b24f44465131864a0eca897c2090cfd44b61ee83c2a25723844718805100224e44a591298fa61b143f05127903e24d445d51258942154430651238e5209ac3f186d91296448649e890aa23f1c243ea511d864e0ed288dc331048144662a485f0a22f10a423e878708a544564a48946a2271c2c3e951118c161e0c1e4510f8c161aee2ab855900651ae635c808d0d75) (q (ReplayFast.packedGroup 6 0x268e1378a589123205444592f3131a4c1c35589a30e1622444f38a5515d64b161358a5987e64c12448c815131a4c1c44589a325e608244488a5913ae27cc1f892f894b329649624891902a2634983888b1346275440a92f3258a224451152c58086495e104907093471aac4d192c7137d268e979898d007e010c38189a30d46495c4d089d713e627ac18b82b707e21c941348946a4af263497f8a5987de0fd453149a3807e010c4d192c49277495c49d49a3a5e6263497f930911230fcc521488b931a4c1c35583ed13461a8c44589d1141e27ec509866904de0c9c44883b29117263498389a30d460fb4355888b13ce29545709131120f19ac448c2370f3e1c9c448891d120e1a42445c98d260e268c980832307da222c98189d69117263498389a32602082400d870b00e201fc11e83ed14b244c4445894925e1296610486a300864b3452c52c5a58a2682985c2370d214c2601f8043258a26a2983c03f00860f3497789e913f60f544d452ef862e0af24d1c98d13464bbc4fb53058e52251a977c70b07da1aac5118a3713aa44c4334820911162524977530384da4bf697e83b2934700fc0219301258a268a980c3ed25ff263401f8043258a1aac4d089a9137e44c497ec70310094ba63b685890f952636974898ca5f7251489b52f9808641c24c6c043007e4bd44b3898d12b60f544b1498d8d56262c03f801b00e2010c01f92f5047a1a8c4ad896304122632912c70324492636021895f131a08dc1ee9064a5ef1c0c3ea52f5862e09dc15b52f38f462a1a43ec93110fa0dfa978c66925df23dc33e51ef8f4647ba800d06b20020dc4832487986860a4c43c8869923a21a2976d06f1fd60cfc85b52eb841241b2974c3e10082010c3c4914ca5cf1cbc2978506a5cb21040c1513184de44c214cc2990ded4b8e17b82d0a5c3082483751b18e5e14bc3ab49478faa46c44a352df8c421f8296ec041007e006400b81cd038617f40cc4805900a222a95ac56325694b6e2c38784a5b309bc1f783b2a58b0c5c96252d78082010c96852d58082010c19583e106c123f61a188fd123a21e2969c03f00860c2c13982b6a5a30e74967c3e706b14b3611b9066a5970a4c433c8fb1262219a963c317258d4b263488cc707654b1e021803f258b0fa415e52c38dd61d5a955c871112147ae31486649cdb4aac0374e3f80de4aac05d4a878e5a1fc24e0c94911160eca40ac815007e010c4e086f31cda1d5415b85270d461f3c3e687d123d61c1433487cf0f9a1f4471f8a86a513247447e52819dde3b341468e46a3d72a0453b8a47135629ac3cb872507a63b142978a709cdb205401f80450d46270433487cf0f9a1bc437387d10eae13643818317062239b45434ec58c3a4812543ca49135a299454f8a93150e0f4c1368725092647aa736c7cf0f9a1f4471f8a8114ee291c4d58a6b13b21e5c1e9854907e6457c1938a249c7f1c0c020803f00860114334877d0ed210fc33d8e3f1cda3b1447d8931127e1f6c1e6829106820d844d1481f809224d440f80ce9e63213c0ec4f2b8e4a1a3a405c929101601ba429c8c303a622844294a118a3e236e940806e902b1da43b886b50d6e1b9c94487571382284452b86a30cf21df43bc86f30e7e1ec479e8eb901de20543e4831d011e175c0b681731cee00e47958f3108e64b0c18b83110456236c8b581fea2db01bc8b6820aa5871c0c334835f06ba08041e692c18cfa4afe3ea91ab91f624c449f4f2b9cee00e4077846d006210a479584770622236e743804b1dfe058411f8edb06e209348d548159e7a1da43b88a571d7203bc3d887cb1e9611ec0b186410a3e22fc45e8929126e236c40a85cd0b9615b495f846d08523cac01e843f0ac639dc7a8919b037a03dc7238e5d012602da95fc6f10dce3cc42bc8e8702d6023c07b8502a57b05ac04752bb85b208fa52bca7514ae1f2a95cc8d7106b24d441a4a5b8bb6023a52bc17514ad248649e89210ec9285652d83d114292036406806ea56f074c947d28f10714ad6956812d25672364415c93710554ac61e88c02a55f2fcc1e88c08a55b11e42e652ab97de2022954c84d03b54a2629787cf25114a9e0858140a54b0afc18052a382da0522950c1d10313062440a529f8a82023a94ec94d253724c443e52998c2e0732491c93112461d9294bc92911b54a564249293926a207a948c1d311b64a3e494884ca50f1e5c39285050a06186422c87e923ba1a3a663d2611121284637886e714212fbe49b881494eb05dc52bc101011d284602880570a0527a61e983d11345270635586b50d6e27044f48a570fa23c5418e8a1094af270494389e90de61b9c3e887571e2a284407f82b9073a295c53a8cc694af0f445f74a11873a28448b18a5507a2283a508ca5707a22842945c103011d270694389e90d6e1ad44e0527d839e10824e0cf1524fa0f444e0527d8dce1f4452b8a5524fa4a2c04749c18efa1bcc3b48bef13820d72945c757020610824e0c3d300824a2c4e0808f24ea0784210528b8de60c5c21081af05712fbe5088a0f07a6023c93a8bef01860ae2943c9e90efa1dc43e887690d563c541d287cb1dfe05dc0b9835d1cee0cf4663842107a60c5c5f74a7587aa30124f4c9e91d7206e47a849e98ed21dc44f487cb0d561b9c943928b0eae29d435a86b70de21b9c18e808f22fa) (ReplayFast.packedGroup 6 0x4d860b58148a6bf14c4332535d83d2458a9adc2670d794d6613b83c8a6af099c360525d8b5e4d1c92e535587c20f229a9c2f105e609ec120535184fa0f0a180c80910ea0c02937c70524dd4bbe977917aa69f252c8f2917aa69b46cc3ed534b8c2a199a9a4c61309a94d1e8f2880124e14d1601580daa68720d43ff52858f4e02242eb92850f954d06292849709fd4cfe187830d011d4cf61fe933b8e761fd299cc67b0aca4cde46688fea66b1c243e953338f564592998c4a126414cbe38488e126554cb62dd8642a657152c994c4930be14c9e22c868ea64b183c30253238e7218b43f753218c22181298fc7ab0c6a46d298ec25d04554c1e13286bca5eb0c54189808ea5df159446488e4a5d304740a452d18b761eca2fac4930be94aee404887506054a9e2d185a10aaa0522942c7870d7949be21f867aa46716dc3d951e784ca1b028dec7a3236914063748500a37310a423651b58e721fba165c2cb1219464e2d987b2a2f7124c88c4891a58e224271fc0371c7d455e3e7926e814f014405346bb8f9e1aea795c7cd2465252637e91c2927b015c8c9493787e2455a49ac66b260d24c60a392d0925f1dd4974492980964a9a493c66b1e55249638992ee923f1c4c97a491d80aa4aea48dc7a72509244e02a91e692231c8c8de490f8e3246e2480c3ef236923e6205917a8cf719a433d412b807204aa347c66b0d1d084601d8210841b00ec106420f8076083a105c03b0415110e01e8442888300f42204445807a111205cc037017102d601b80b4816f00dc05b40bb806e02ea0a1c04b028505060258140828b012c0a2413f809604fa097c039025d034602480d0819f012406740d38092034a11cc04d047104c601c8130888f00f422342138076084a096c03902591176027845c88bf013c22f445b809e116a230c04f08c1231e49e88c691eb24f447c481192922042467c949120123064a488ce802b244c00a48a9922622a242ec91310b92066489881890e7244c439482592262092459c913118122c648988b28ffb24a43fe48a79252229a431c92910c520e64948838905b24a441648a3925222c2435c8a310d5235647a88d4919b23d446648b991ea22e2486c91d121d23ee48e891a91d724c44974877926221da464c931119122ae49888fa9143228445548df9142237a461c8a1118522d645088b4913f23ac44f489d91d6227243ac8eb10e9217e475885e8ff724dc3fd48a5926e229244bc937112d210e49b88428ff324d43fc4861926a21823b2c9270ec9215649287649023247c3b246d992221b62407c90d0db107c642a81f080df20440374809901e01ba403c80900dd1ffe403806e802b1ffc00a47fd8ffa00523fdc7fb00294c6e21f8705096602c415d82010cfd4c6638f86918cd61a4233ec6690cf919fe334867e86331c4c18c52cd8cea4b32951c05325454bce3e692f2950f1f3454352578a4e495a88dc7112235486638c9218a4271f34909522d8f9a48b291bc73b246d48a63e6922885bb095c16e51ad808246b2906c0532419467e3e8919ea33309548cc517f84b645fa8c5c0ff231545963e69164847b015411e423f80aa08fa120c0550481091602a824488db015c23647f38f9a1fca3f8c7cd0fe11fd63e687f48fdf1f343f747f78f9a1fda121c0550485089602182248c131f3c30446078f9e181a1e5c7d1079518363e7860c8c0b1f3c302460b8f9e182a0ffc67703fd10d633a84348d3719cc34d414b80a6052a0a7c053029d0536029814c81b7014406d40cb807e032a09cc0410271052602981488447010c111422b808608aa113c043044d08a6021822888a30114228444f808a113a22ac04508a9114e022845288af011422b43c38fa20f0a1e2c7d107890f1e3e883c687931f441e4468d8ce21a32896c04322594b4e38992d2a49b1f3c92651ed80aa47b288bc045222d4c5e147828b1ef11fe63fc8014814f036c05380a90ded4c562db9020a62711b433a84310f094c2e3c2812726154c46377828305021e14987c5530aaa00ca986d04d21b2190486d530b8dde4c2a95ac15f007a4ad2985c6ed015e4762984c1cd038e027c06553078e4a1a42982c05100aa0bba981c70704120a4a4e1c0570b450c6618c89c2a6033ef41639088a5ff1e9c2d2876d0f954be63e287c302f54bc652d8666a5a3155494252cd8902121c21a4a5b8bb2296a960c16d02d61f2a942c5d70b4d495e39784970a0947e62eb85a2a25b01dc0118226a2371cbc293875693871cbc942488b902a01fc02180710082222c351911b13860f349838a13873a0d624e1c04100864b4440a807f00e2222c351911b22ce1aac4e1870b1426295451b8ae115d609b41f89256942701fc35180712236459c509896d258247e44fb83f1225947e6334870b23f14b06334870b143e47e610492c094271c2c351916707da284c4b6512d8e1644b4509c26d23f2287c50992578e4a251a8fcc26d04120c944e092f0a25b010c92b89fa9387205403f807111161a8c88d916725a6270c4d489cf134e0fc48fc86ab25ee26fa88dc3110e6209f41fc82ed223644b2445c04100864b4444552c987e60fbc52152c7934e26841f789a8931b19ac393879f261522464e189a7134226a433587270f3e08dc13792c8911720544c686ab260e222c979889113a2283c4fd8a1f0e06))) (q (ReplayFast.packedGroup 6 0x1e120a3c02d004e051ca3c552981c20742a93c33f041554960a595238242047c3c25521892e1cf4a1d551f88b6209e45a8826aa3b00b49e3551b8ac6042c09744df8db61ba426c44d78d7a505436144d389be1b8426b44bf89a612fc37b485381de214c28d551986620a041e4551782560e44a8ac8891061544e2388425025a53942205511917e146aa87c16b04b20e9a8c6c453089e1c548c6550d906a04faa04c5dd0bce0224a0486c08d031a042618450aa17039c01b804b02162032a84c6e30dea136aa83c17501ea490a034c06d00d2019494885c6aa0b0d4409c55038f92538c38786beaa0319543ab54ff8f161a32283c563084a1102280c5010a0d53f639987f6a9f7190488554f988822286450881ca9ef02242f254f5820a150aa79c0830bc953c62648542a9df53742a154ed827e004411c54eba9ca04b2a74c6132771539e36d86e909b5308e61185bb0b6e3062611cc230b5e30c2a1dc719287553964508832a9c71f24360481f812e207aa4fc6fd293d5386859863f2159537e37086f50569537625c84cb0ded536e128803b0096055c91f54d982be042c2bc8142a9af125c26d54d588ae113c2ef85e3004a1acc52d54d3a4c22152a4bc0f3292d53463448452a99f0a1c112412382461e12a66c10b025952e608594b8a99707dc11354c98caa177aa63c687044d531612a823ca9871a24361485f80d6019c036820b10be20c440d94c18256002c05a54bf90be206aa5ec4c1089d52ee086812ca97324a4a5bc837296b20ac09654b3801602daa58c85f106152be21491b90d3e114aa52c093294952b65f78820a8d704aca358140a95710a42d554a981260342a52c0cf294a2082a53c113030a050441c8844a94b2fbc05b48139082204a3acc7590ec2528e3f191330765528612e8226a93f47543e9549da3fa51a2471c61d11c5526e0aa94830226208c41c8140a48701149214a1188f619040778a10a9331a2422b5497813a032aa4ac4970c2a4e5aa49c8eb0f69524631093aca91f1e3c3da893312564a2488a867b291b1b143f1548b902224aaa44c32722bd521e089813ea90b038c0709042a907025c067548181de03947d350a588f611dc852547f907204fa4a3c72904de251aa3ec6130c6d51ee9b387d6a8f34c3c2d251dd8f2e47dc8ee8926a8ef185426a51b988fa46e2a3ac1ed0415382e15182249bf7382c6fd8e0098571c0c3858c2aa8e71e6ca1454718a8e159aa37c169029951b6095946b905620daa34c7350ded519e39487e8a8cb21dc1a2546390061912a30c3fb07ba517e1e283c70eee1bac3f8545d8e0a50d2a2dc819105d12ce24984b2a8b31e3c3f253d187fe4f42707d4591baa16ec70754598b6e16bc6fa5457823a052a8a1c75b22850dfe191837ea8ab25444a194538fce1b143e954518dd60f2aa27c78f285146ee39491baa89b123c361544b841219f2a24c3231245511e1ee841aa88b19a4491544387a244c2a20c7290fcd50fe1ed93b4a87b1e44491543b84e61bdaa1cc0e7017530563848c14988f1c0c3858c46a86f15242f95435887e19faa19c22106c150c61f093f2a85f0cac988919ea85b1ce43fa542ba3fa1bdaa14c7d3238e1f92a13d311079150962a493aca8471744a0553d38fe61fd43bb93d2a8431494a0fc49727471cd49d1541d8da617c2a0dc7a30fe5506604e8032a78b1cec9e2541787f60f643fa86eb233d50563d2869a995b1ca465654138f4a476aa08c3f927dd503e1fc940d860e1072a05c7a723b550263d6869aa80f0c8c9fb54058f46476aa01c5b30b055006384934ca3b71e241ce87caa25744ac8ed53ff82ce052260ac70b18294ff68ee898ca7f71e7c931c237131a498c1be53f98f364e429fbc66b0f3e248a9fac3dd0fa21e9c3c4839d06564c441ae81a707914fce19583c491c7238c3f253f185060f1a9f7c27d273d4fb647587b6a7d7032438c8273060e0ae29f4c6c70fa54f9e44c882d02554f960a7920d023e0f129f1c8111271490692081d0a7c3023404485e6a7bf08dc84453dd8e721fc2904c547241145063c49140a7b71bd415c53d982da05329ebc25904854f563b3876f0fe24f4e37583c2a7a31cec13e8f2aa79f1b343f053cd8106150a9e5c32b06b94f262508604a6b30f8c9ac53c782d205229e2c3fd0fed4f0e4158806a78308849dfc7170d194ef699a91b322f54eee0c99110a773126c9cb53b783264eca9dac27707854ece24d86130c154ec619587848673232447589230ace0ce43db48db91b614729d7c3dd02fa488a9d6c78f27294eae40087d2a7531c0c3e953a784ee4e7a9d2c21505694e462a49390a64b126c99253a388d613fa9d0c7990b5e4e4c322539f87b2467a9cec42d089d4e6e3d487330fdd4e661fc9350a72f1c6406484daa72b44ac2f886c90d9e1f4c8e387e0a7234d1c89585f112964e429c9c8ef11da200488a9128a28b44548a253918d9e1f829c7c43f0e0a151c99c538d8b5a1eca9c5c1f704454e260c983dd22214e1e4668942a6d7152c2d9936aa70b1ccc3d4869b04b61b0a9c1c1490b4d4e0612d823ca6ff250c3e9537d8ac63fd29bdd1e50be14de60f28664a6ef1104450806ea6eb029c2815373919e24aa9b8c94b23ca4caa9b7c38506b54db64748764a6d710fc9775369814a036a9b3c80112594d962d29363823a) (q (ReplayFast.packedGroup 6 0x59ae2448452acd3120c236566782f21f24b32c48f0bc55786af081d0aca359440955663885211f42275661890e177ab2fc0eb095a02dab2ec095016d59360ad964cacb71eac31a87f2acb311cc22d52b782aa4adc0a05603911220f2a5bc153296e580aa52c0df2949595e3708508acab024c06f80ceaca7074491e8394aca320acb27c84b03a159360859610ac9709848be5649a292520a4cdc99f1336023ab23c017003e023a1a9c353068e1e12a60cbef29815456a8a8130ac8b10ac2284355868e089a1a4c13906920d543c2564382b652ea050c0a101461bdab20c58f2c6d58fe245816d0b1e177ab1ec68908a1534624494d0ab670954ad9563b909a0742406c039101958e601c815f08f62032b1bc16d28ad58d601f80fb011d58ce27284f10ded58c6238842508b6110445288aeac5f1cf4afe562d885a1152b15c2d705c61bdaa5fc579028112e607f84b90146032a05cc0b9297e51d2b14c10d067e04aaa61c4892985589e0268809901258964448390ac47114c0178138ac4300c40168453011604e2b0fc031044d58760aa8113256e04fa959c12d2566171ab0dc5970242052ab0cc11d25454576043915cac2f00a406d5615849207b410754b982a652e2b09c0ed2ad958460e991a30259583e0829160a97b1214a5e560d812e03421c9c1610725526e070949a9ccb1bbcb064e619cc23afc77883411cc939560708e54ac1b0aecafa82b8ac17397c0af8eacac1312b407580baac0f0cf40ae812aac0b054cb01c10b027d58061a094749ce3058c0ad8e70abff03ccafec09d01b557ee021803f057557e607395f7812a02d2afac6710cee5282af9c1730bcd57c607880e31ca93986af88e6706763982af8c33d067e3b028b6c1ed22d95746ae888069c83039c0778e40abdf202c4038817298320aca6055d1905604c27a2c3511de9393602680491c993cde24095d09d673cdc7568eb30c763aaa79bcf451e6618f479b4f458c8218fc7a255ed82f212042f355eb90760502af4c10d2569579e0a092b90b8d57960738095016a578e0c481d2abc354344244ef58ce219dcae14e3b9dee3bd42568e3aabbf05540a055dd8ee61dfc2d384e70b49576e75895d99e6a19047a053398e0a10fc99c55d79e52158c7a44ea79d4e158c75655d58c36152c2f955d38ce219d422955d18ce619d42c5846cab9f2fbc05a55cd9e923cec3208eb6ab7f0104adf55cb890a114aae4c48501fe13142a155c78ce219ccae2c07900ee1af2a78c0ff29e1570e12f8226ab7f045c04f91d8ab7b19c433995b78116022435e52358322063401951898e421e3c3f151258c4218746bb4d759aea187c6bd4059809601647cf46958d2a171a72ec6db0dc60bc24abc4830d7d1a160b6859300b712042f140599cba013c7e095bf00b23efc34295c080b348d47ce95bf009e3f04adb85931f8a166c7e4856d1cba01347d9856312ae0164501805b2b7a19e41b18faf067e3ee43e2950e80b7014c31e863b1f5a3f0c0b48103011e462412a8fb9067e3eba02cc5631f9215b4004800700b2016c19b812f105e20cc45488df0882171c25486390c7a3f1c7d686170342449291ad5bf009e3f0472e804d1f6646b43c4878b04b648d2ae0c42908a556fe02784831f8156f6004805900b6171c22288a911b956eea918148ab7312842824e5d809a3ecc0278fc11cba396cadb85990b3e1e14a9181fb2b7209040448148ab73013c2358fc083b30764425882b02554aa644292a8ab6f01347d9804f22fe3f0212cc259048156d608a8167029546b60b391acab6707cc11155b186620a041e15381a7021a6aad7c2610d1956b638a844b0d1956ae38c82baa7e3065c9f8558b8f46562aad4c103020a1072ad3c0fd020a1362888c1930c264442ad2c0f526d1568e3a9874d0ded47863c191e0ab431bd414082830d75567e1fd9212ab3b19940f381e92b371ad435b808eab3310fcaac55978f361f8aacac4970a4e4e8aac9c49b0c0956463d6942eab1f00b4113536f8e064dba423c825108d56363cc854b27295006a00932aa21f1e0c2fc8601221e0f2aac5c3fb0fe1562699384feab0f1e4c2db95858fa6560e9b387b2ab030c8c3d08810a6ff23a437e937eaaff11acab785ab0d364a8c12d957d805a08f2abdc4590a1613faabcc16b029955de4678938aaeb2504ab9c8fb0e85506e1fd941aa3c3183425391e0aae315442d0556f88d61eb42d052df8f324b7aab6c80b255155ae38b82b8a6fb142c3a1518f8ce6463a87ad0f526fa442aab4c6232649559eaa087b2aacb1f8c36883b2aac721dc4758923068a157c3db49198f6a23ac48c55618ba61992aafc72d245155761f683b290ab243442a555b8c5a4e6a9ced39d089e10a42d055598cf612bc45cc8b911fd555e31387eeaaab098411555538912115aaa8c3231021553e4788642aa9b1c8437f85110e85552e13683b2aa930bdc3a255478a4a49129b7c94f129a4a24475867d0f6a08049b755458eee0d6aa9ad535129d550e1108717056923d647a8916a927524c4a6554191ea24b2a9fc7210c3a25243f0553d865e04d41ae553b8e2a135426e80ff0d661ac40475539826e4bd2a9bc2bd0572085413c8032aa6b23ec3a2553387a21f52a98c551276550be3e8942eaa5f54ac951552d8d6e222c047552b823e0484a3cc7c30f7a) (ReplayFast.packedGroup 6 0x10fc1bd442b88561bda845c6db0dd2135280bc42b08a90dee2499017211617dc1bd837726d95db62438452aed71c8c3a2576984320d6abb3c1cd01fa4c22bb2c21900655d8e215844eaec31e4c2d987b6ae7305cc09c491580ae11a401948cf919e24529bac6eb0dde1bd49ba50c5ae72181285ed0c51fce158c85e575f8a9217da219c4330ab55d768ce92a30b5556bead786c0aeb71224ba957598056156ababc54912415d56ad091e107955d4e34695af04454dee96f854b0c424dec4a55751862e5d3e3898756ae3709bc193823710ff0df4168887110fd551683882911f1d54d63b39544a74b09d49d25493aa6a5c6ca49574d87e22d42ba5c7372a920bb2ba4d579029a059c1ae57478da21f8aba2c78f0f3634caba1c7030cf9478e3c1832f23c61832ba0d73f246a181c3048559094e00cab9fc557094a1812b9ec49b01921c6426e4431806210c4b83573b842a07fab9cc77f0ded14ee19593588a6b14ec29a5735ae6a1e0c302573786b2537c15981a30c155cd630486050eda155c1ad821524695cce38982770569524ea499188ae6354649ac8224ae5f099c36155358e421beca9a9188ae5b09ac98149c18e060f4419292f72e3e24e436889c0ae5709cc38986f6a92b1494a4a57298c224eea908c71309424842ab4c5512ad1528638c95ab29420ae2b93c6190fdd5c9620e841b05ee0e1448cc9190e895c8e38397192a82512ab90d30310d721ac4a2571fa3e21f8a94fc53f253d5c76a99925b2885552e19283cf2a955c6e17b838508315c661c497178f2a1ed2a77c0ff29dd50262479408aa5b1ad4a9654d5890e5352a4ec6732939509e3e89426a50f19ac94340ad8de202b2b82c6fd2e095c0e37e9702ace7057cb3940b9849202e21a4c171069158460ad9610aa2f0574a8b4a1182c62842988c7d126214c4e02b9312a2ab1e6c8aa427987d609e2450c47711414ade08992b6ae2b1e3c2f0512582aa074a6bad1251ae9051e03e8146aa170554a85552982c254a23acc6cd0eb1497630d925ca5df1524977528581164a128d2c03923495c261939708ae0f1cccb8355978e42565ab78c1592de15bb613296ecadb70574b6d56d3890a5b4a945c053251558a60ae9628ae270394a41571181ca033aa5fc159297d58061249600ae1f0554af2570d82b604b2a83c2672a0d141e23a8506aa370564a8d552784a2549aa81c48f2a05538e13394e2a95f1224a57540f87b6503ab85c7910f6907c633781f0ace30984b3856e784c25b9a340c48d0d01531e13094c6ad471274b51435584be0d52b1fc6512c7d530e13094c2ac7b1224b1e566f84b659baa3ac24928e9399636e8e64aa0b05c4a8254a981be52a2705c25d1c1552160729484a90303c4a404c158dfa3052623c6fd188d4fae1f493ea926b1e5c49a49318f4e24c2494c1531251249e3cb8926923b095c48e562f81e658ba02cc04900b1570623e95c0a9fb1ea4a7e53c18f164f0240ac6df102946660219198a2ab0fc48aa91b6ae1309b41f883b2ae0f1ea49c040ad824602b40cc5705a386565ab63c32f2d8d49ae8ef926b03160f22b81d1f12b2d50eea1d84bd056d4ace0af92b2a4db0324338849b22ae137437b818d0322112c936570182fa455aad6c895128a1f5a13cc78b0442243cad6827904ea00cc197813506c15bfeb7f870b18395bfe37e8de9062e1c2488d8d9aa9471b1436594a2adfb123c2f3527984c649e2b7dc4510056032ab7cc25d04455bde246875504ca1b0ab7ac47b01e21ffab79c48b0bc559c62449670914303ac2568447114202eab78c5790226050ab77c04b02b2202a106c1ed04195bb63a882a5063d5bae03680650176228422156e98e7a140aa4cc48929315b9e3448226adcb059440556e3807a229c405800908815b8607b9368a24f037c049863f019e449c28d56df8dd61bd428456dd8312046ab6dc33f02615b665f79698adaf089401894d0adab1b6c37582b4ada7011407f84c5011e009422856d190e6213ab67c7a70b555a6e07f969aac1f0994b0756cd815a02ac37b44e189c21bdab65c10504ca1d5418f56c98206150ab63c32d00655b160188224a98b07cca6256c38e5e125c38886f6ad83065401956bf8e12124c257528b82d24a2ab5ec7ab150d4ec63e893b0ad770cb419791fcad734d648c896b7831e062c8ec56b58e22125c92b96b3ac565ac607b80a6ad5f474c3a356ad8eda1dd43e5492f8b461e9c49785a0aceb520c0899674a9e74a4c41a80cf001604fa179c08729e50bae17986eb05d52426335871f12115aae19583d922815aa637d867aad4f15443188604a4e70c4493956a58dfa54cab51c0c104f202bab50c26f126d52de08594b6a99b054ca66569f8b36052ab4ec44f2cc610ac27f569b898a032a092c8232905048e0928122ad33024c06f80b6853b0a7437b5697884a5962b4ac03d08ee48fa40fc1d3103e2122af1d5e3016d5a4e240808ead232074461851aad1f22d403744618ffe22b4230568d895202dab45c0952cbd5a2640b80b72d0f12a42275685812a03ac736965ead07123438b874f0d855a0619f8396acff12b4429567d906222241cb567b8cae59e60bb85e6857b123cb1a42b385661b8c15e5677915a116ab3ad149027d58d60bb9634ace71724a5a88d8ace31a2435f566f8d320902b36c42508b5)))) (q (q (ReplayFast.packedGroup 6 0x3c0470983d304f230d2c44c3271b0e1bf43e9965b3111639ea7e98873009639689983b6b1c71eb4235956f31c358642d558df8da20edac6ec25b0485636e11b97c8b1b32484491894b127e5232c6bc8eb0f3a0d94bb058d5a26e634ea458938b1a31e3c91858cf8eca16b44668566b19b1c8496f58cb862e446ac1bc7e1129a60dc4a558c988d6168a99bc547266d631e33986b890cf219c98158c591d61ecac61c2f7070a107a917c311245d63061c888871166146aa1ac705286962fe8c98e00b17b248c47285f0b17719a43c7894f129a4a2447598b9afae248ac5bc66b0e4a215247ac43f05f223d2c5ad15911ed4dae64d8c7526d63232c59c1cf083d62c61f498af862e1072c56c31105d562ae1ee9398b1534a3c0a258a7b09a0edac52d13b034244e2c51c6132275628637582b8ab27184cac9589f8f3a2532c4ec70b2e29626e49f88c90acd5236a4687d2b13316cc8755897889610d21c7c5c1071e1eda253c191094e1832c4ad38d2add624e38982b8b12349b418b988f8dd64702c46c7250d2560bec178d8a94b30f4c136870b14b1622e3108b9ab11324fc5cd988791d6464ac42c63329f9620e309973cb1030f4c901582b87a260aac3fce05265e36f2c3ec32527c654cac3dd1b3286d61e60869516b0ef5d84b858e02b0eb1e7449f58738e165c72c38c1c7039a027c0cc575baeb61b02c37c257063d478662387d2941b28346698d0523c261b6384985ab0d7064c9ac586984e6492ac33c36305dd231e6d38db91b7a16cc46358658c62557ac31c7ab0f0961866088c450e12513abb2d7f12ec90d2e1a58784b0bf121427f585d8c0a06b4306585b8c3250a2c2cc5510c621832c2bc6f50c1561560c99138b0a7010c0208360b0a318cc3f9584fa2b2552ac26c17d2271612e455926eb09311ac3d687352701611e2359380b08b1ca4b8f58438eee1fdac20d7cb127d60fe3d69426921719ac39382371215604ec09917ab07b2df421f8bb2b0773fcc884856321e560e63d8856d0b6617748635837924660d68f2941cb06718849c85831a526034ac17cd7530495ed639487e2a49b4934bda860ab05b24e488a9188af2b1c8437e971eaacb223c4a695648eb347dcbca894a8dab1b543ac582bab5a44c2c14c1ad0352136a910c7312441609e86d90d50ac63faac12cd7b284a362ab95c7312e55608e24385e6b043120c2d1581f81920722c0ed6b52235606e3888045007e600ac0cc1932861605e3d586310fe5605631991b4b02718649cd5811aac624fac07c5b3185160361f09110b01709e4709580987d65ffabdac5570ab25ed437b58078e22149ca6b58058c6a2e6abccc939242e24fc4648941116e15249b6843f02fa5e6425958038a4e600624b84d8afff0c2c13991c0affb149c24b9396ad730fac19582772d72243c10a926aaff7121422b57f98fa64ea43848db8a41f15248f28801241e17dabdfc10b02a65efa1bbc3771245245648a9380afef50ec26e579b85ee554610082b2a6a35bf4247979a87ff0ffc9a8548b8f2a554299bc7931267522c8c948c78df6231c3dd838506b64cdc1ae48c7926624b494488c70cfa159c100812906c15fd62438456afe716342ee57f1808a010c3465337825208042b393370cf95d96bb29788afdf0acc0de8358afdb10fc6be57eb8ab24ecabc9c5472f255fa624d84daafcf05c409c44af928210fc45b84aea87b19aca1e57a1844253fcbd09432a3c7478cbf2c6ed0f095f6619397d8afc71e9c3c4832b26224d528f1c32d23c55ede30897b68f3b151c3ce460989421822becc5472fb150d61009434afc31e1cba9535586564d52befc73d0a095f76341871aafb705742b357ad8cbe071c2d697acafb31e848af57d78f661574b5457d580aa015c34d57d38e3e1d12a44c79529115f46be5893f0fad5f2e3ca97caaf870f8cbe157cf8e125f3624984b0af970c8cab14911846e244211fc1f3047d5f2638f87910d215f1e94497a2af8b1eacab857c38c22064cbb757c1a52a074aaf1c09501ce578abdfd46d027d5ef6086812a83b304340ad81d8af77468c0e957b9807200f42b4479d8cd61e72bdbc4a10c4a1822bdac27f04f600cabd9c0b103855ec6944926eaf5f129c25296c7006608541ad57ad8252159a09ac13506b15eae0649509238122e645c84b2af5315944668764af4f15443c257a58062112cba9524b8e7a492abd1c43f2d515e8621b81290ad15e7e39e84fea3271e4c8c9579d81165e6e04486c2af3315a4058812903951e763ce8922af2f0b448dfd1bf0d2157ee30a80c92eea57eabcac66b0f225d5ab9dc32d2e755e4e2d98566af23045c09c578f890e113abbac3eb03be04dcbba55fb8e321baca7395ab2bf6086c29a573b84ea5ceaa1dc6e10dea0aea215c27308561c64139867127820884a1d442b8ce21c5c9e0842b2f095d66bac8198af1b010c01f82b2af17031405f80daaf135e0ca7f5787885a5e0aa01c79328055da6b639768af0b4f04bc1c489089d5e0629294d6aeff00bc0cc577d82460662a19c78b286546063889180a8931e54a24577b81fa032abbcc1a305755dde0d1835105655dd630a80c903995dce13e83c6aee356848f083c8aedf181c30487830dea0f22268c7750c1912f625e84d10ded4db62a484930bed23d637d96a911ea1d121bdc5490cd2) (q (ReplayFast.packedGroup 6 0xe2464e83f52d1e2adcc074c9d991a32742a3866b1265283662d83f5141933b65d381d707ba60640c9914f078e0f1491186f50f0618349db861919da388c6828c451c0e19a42a398d499db1e5467683892f8a0fd4b478d47301f61844a683d52f955f1664d8c8d2e4a31d2676cced19fe334cb92c5b3271d5a3e1fa97b4aacb4cd466954938326615c1e3541d860e60baa01c0b109611b561c483f1064e1e3cab286d52f954f5eb4796589e330fc419386050c1618640be98e50fc937e6c5d91889a9315242a38df89a8f1ec42ee86691e3216cc7004ad38f2a241447597c906d61ed23aec16d2df9075e3ae8b56802b00540eb475d8eba2dac6a48d4715a60c9c5d38bb70a921bf43e9893f27ee639c5da4d4987de0c9c6a38ad324262e9c93496bd0a9235245cd5161927e24e449192172839352630c8b29176a0c449fb911b11ca4cac5be4d37802a3ad40ebc84f03ab075403181d695a735248b093d71a6e1e4cc448ad2a7af45846a493d69c0b24fc475894124c2380c70297c906d661da9ebd8891736151c9eb893f11a623acc6b9761176a0db4a7e861928054f5e5db93538dfa1f4a8b0cb570f6235242ee832707e2381c2d98f47266d433ec409335188a4fac6df4e25b10e24fa6a4d8171a8d26f64a0893f24c223ac4de4d4796ae0fc45dd4d41aa46053a529c3650f690bc639e846b22b65b7c280849705e2123418894f4937b5c2c1b597c8920f241c480475d8eba60943ae8a53302e362c4de8d8523ee252c40093353146357a175c2eb04b64d4a56fd3ab12592a9630997fc937b61d4529475d94a635043ae87cf0f6226f42ee8e25154a43ac2d98e0515a2381a552cd470e562b7c1f4831731625d4420c978d03ba078424682670d3a023c5678aa50cd24cda6a3ce2515be0fa418b84190f62177479290eb2f8a16cc64693d727be380a56fc7b10bba63acc0790ea937b35043ae8adf30ea26f43ca8d471a9243b43098ad1178a16a46de4d4987d238ac71386fd0e3e6294b924d47b1d631046228c3f17ef1bf48fd49bd8f2a26f439587ad2faa2fdc1f4831731625d4420c978d22c12fdec759840937b63ac2a889bd314a62c256fcd410eba28cc51a8d4f0f1e63ac5fb83e921a20f4465d8adf1a96524c8c48d47129609e440093351a412b7e6a08d4f0eba63ac5fb83e921a20f4465d8f250aa21f3c56f8317316243b46a48419036e1eb41a989249a831d746a090cf311318cc9094d418f62605c6a05885b09a24dac3ac5510c5e638c89c5841988a61042a88c110c5e564ac20d335127244548ac87e30da2629abe2c7312e5609cca6f93b3a2e20bb24decc45187e16a43e78c45137a26ec61f8c110e4a47dc9d9894b02fa06440c6888d126e24048ec826917b61cc48c050cfb10a63ac58883e90f2a596c55b90cf0c265f146dd8e03266a151c9f157c5af8a1bf438f87d3266e527c4a0893f1b4e0bdc944926111d65e8c4c69719317e3234676982f84e6550abe2cdbd1c0a5e86c3a9334a19f1ec42ee90cf21d20f442d98e051c0633b437e871f0fa6527c4a082f70d724984aa1898d04e6323256fc78f15be47ec65d83d129451d763b183210eba0c9c1928cbb07ce5f14c0b8d4f21a20f4c5fb982f1a96524c8c48d47129a1c5c46497a0b05f0c9c1928cbb07ce43441d7903307a62fdcc5881a121d95f161938e258f6235062ee98991a6d2b7e8fd8adf0e12348256fc3e7146a28cc8fb894f12964a24400988117ee032413c89251a8e0804ba14ad39a961bf43e98941127e49844758ad31a9253f431898871a6d2b4e38f91930d1e1ecc69b84590b5a18c4be24a5394a62daa55bc7b10bba19ac78c85b31c05294e7918d410f2a294cc758ab715a615248af98d907a22b746828adf18892b4e55b8d411c2e389470a8ad18e425c1255bca5331d63c8c6a08795156e15243b2892311d224fc938861924262b445694ab79a822ae455b8c3530820fa4389831731621cb420c875722c307740f08d7b84ce45826a0ca531a2e35042a48a3514663c8c87698eb0c2e2fdc1f490d107a232ec13c8d47275224fc491943d0f1e35249348d4e94a735ec1938323198a294c3e98939222a60bcc448d872b2e362ac17cd7b064e6094b5e8ad4b04b1ec42ee98991aed35ee6bd8d17064a32ec1f3875d21da43441d79033241e0684496841b30170e143da4d7b9af60c9c6a05799839205f449b4f01a4ce60dc4a686cd12452b7ec6c892315be24fc9d493351c4609e46df4e2595aa1e546bd8e1731d630d41f48e2519ee0e241e895651e025f2a712c713062e0fa471287d3128224e494488b7222a1f8c367872919224fac1398db12a864c6c7094e25956e2ae43848703301636c256ac327064660946bd8d8b305e331430c83e714a647ec3e98d852b2a357c30b869d2f32360a529ca5114a61c24381870b1abe360c13c8c0295a715248af83d11a061bf43e9893f287a639c6804ad18a9263ac56a86fd0fa624fc491943d0cd23c7cc7386171c3e30fc5688ad304f12b562a48c4115aa24fca1e98e71c492b5656a8ad727524cd471082791b796106c4487951af6385437e98eb186a63a41f48cf707120f44a998f01308163a670a86fd07ce1f4c49f98e91246151cb2d8df8b1d33c7cc748616b1d709b41e9988124b60ecaab3d5672d5163a655b8ab90cd2) (ReplayFast.packedGroup 6 0x471cb474c9b993a075c3d88acd1bf6177470083fd1c0e34042a385b323263d1c496892b2916326a703c3170c2603248e0973d124a381613a96e69c03075c1f68e011c0e34146c583d12fb138067008b6a9bf7619456683170e2632740eb840104e65ffc15a82011bf60c9c70090cf1a0a24fc1c483d11c0721dc1a14e0196821b561e886d49bf7357c66293351b4f24fc5edc8eb2e312b360eb83ed06ed282e1f698a314161c24566986517b52b368fd987515990dde5b5837716213616309981e993b075c1f68b6b064e63ac5888aa516fa1c2499a893f11d632748c98b9a993b0fb464e91fb30ea2ed2680cc8d1b4e4cd44a0928924c249bc4c68e010d3a380a64ec7cf193a619418b87131b1610046df90cf0e6209cc2158941056a388c9449434993b184c24d98092d4e10025edcd8b06ee3112566cd8506ee30fa505cd5f18220dde19398ea83af2d5c0eb83dd06ed244e39d926486ef244c0eb8377287e1ddc3f981d712260ddca1f87770f022a1c566861906421e54b2d87391a9247cc5d3987f12af45849a9490380ea04e21bbc1d706ee240c1e386eb12260f143bb87f70c320c8450589570f2a30543e98e050a9245821bbc1d712262b34505861712ae0ddc90d92230c3205f460a87d3127e24e490b943719ee30d41c48dfb07aa1d7cbe54a0b92ae0ddc0eb87b11e56327448187152b620f1c1e286eb05061dbc3bb83331415240e0be895706ee244c7028549241e240c5ed8bb70dfa1f4c49f8939242e50dcbaf86190da653f4a2498db1a012f6e2a48c5b17b644dcc6a89390da6485cbaf4e05959a2e9a64ecf2b159a255c1bb81d712261e5464e83c7078a1bac19087771e3e1fdc30c854922c2478264ec17d1226381430c94fd23c2250449f893924c223ac90b8c9d0a925d7c369944918b626346804f2b959a255c1bb81d72b62244c3d883ff2436488c3b78777066618640be818f30ee38168f0893f127223ac90b9437193b5c6467b4acd83ae244c0c983c50eee61424abc37703ae56c4489959f0e5a5af4a30926927a24f5430c8f2b02fa064c12286e31a9248344ab9753086e2e9ca1b88e5119215942d9980486f7446c29396e10a050dde0eb9819286205f4be28acd06ee0dec60a87d31272485cc44437b83ae60645d3437786f6075cc0c943102fa5f14566818b233e1bd43718913282256c43ca8f1f0a92424c9078903125a4dac9068377034e602c9e5437783ae0caca0889130f2a1ec4c209179048a3274889893f1c0a0ddac20c55b089610c426a848d2b5d4dae19598530f562624a17509383ae5044907892d2326596c64648f585f2231e391949e86f7075cc0c943102fa5f14566818b2b62424c0d381a3026e05249b581d702fa5f14195941111ea15249078b2912060dec4dd88c686f7075c1959853233e0a0c37786eb282256c448987ab122a4ec4a1782452c5a0dec56748f59c2a23d4648536b83ae56c40be97c5212604a48cf86f50dde1b8c489950909ba121421b8453085a4ec43d5936aafe7098c8cd536b9a9247849c38568a1274f2c8a683990449381649f8e0531ae2ed278fce1531323242566c1d70656614ca18817d233e1bbcc0c8913282256c43e887b12b3e5af493497f3241a09144ab8acd0c2e2ca4c028bb50b6608dc84943779e3e404c1bb9086959b1bac371911b0a4e1ab418e8acd00ae4dd24abc1d71226567cb5e8d490c3249a43e887b112ae185caa9936b174e17cc473926117660dee1bd898d1b754dae9b58c9092af1b8c88d852706360c744ab9374af8b075c8cf86eb2822244c3b3878b150e1fdc30c97c530c123d63918c351c2623d46d857c5b0825f14c4cc723186a0be4a4f5861af8a3242c20ce152f8b61ec8f057a581060c7a505d7f12f4a282abadc317243137ee1ea91371e1a634a566cab70832106c0ee9274956f0e6c1cc9275011e14f43ab491392262eea506c66927c64ea24ddd33523664db2489ca0d122617a44dd86172f8a43b24ddc913308228346fd89bb03ae0f74ad887150f2a1ec4c4c8ced0ede1ddc199914f078e5fc4bd286eb0506282ec30975a9377244cc208a0d0f2a075c6768ab7229e282c4dd9723159937ee3888a0d3036244cc20879503ae0f74ad88ab7313233b43b78333229e0f1cbd28283131200ca55bc3dd2b6215242f493910c4262641908777066633b41e386eb05062adc334866b1bf6245470f4ab7b1b2248c1fa893f156d62661ee83c519db05f4c0b4913b08228342a485e90f2a075c3d883dd2b62488c9cc817d031e062c3b783210eee33b448998770c2e3d3449188e531134db45be5877a7d61c54bd2975b2fe21cdcc30d7d50065244e0eb83dd273209f4188873105da1a744894cedb082615c9f58cecb0af5fe44a08bb32f622df2c20ca0d03ae0f6419583c502fa50443ca9816b04b119421a5817a41e2ca44a5968eb01f0ccc0ca83c4aeb71c54bf8975b2f4a01dc01957c587ea2ca2713c28d1f3133b65d98b112e462d02506cced174e075c1ee95b13032064c8a783c7078a488c37186eb0dea1dbc3bb87832ea64edcb3193810642075c8a78795141a34146228e27071244dc1ea866b302128363c1860d0c3244e45064ced974e075c0c9913919d9351ea32893e993b263461f4c9b9002559255bd3a9193528363b797f10642075c8a78795141a))) (q (ReplayFast.packedGroup 6 0x4dae1cd9488a5bb0e6c94f526583ae37a291dc273056938ae29c97029a931bd41774c9d879a326e3ca887e935f18444d74ab78c3a4ca24f2c46b0b5526be312866290ff0c9c1f894a30faa279455b46d590fe3234680832707e263ac36a87dd0f6218440f289af15a24dacbb784212ed21864933894d129623ac400933503ca108420e83852ec22fa464e8cce935f079430887dd0f2a1ec44d79489070a0e6c1cc97690c324b74933894d129623ac40097610f6e4cd42d686670a7229a494f49af8c220fc44d78c9b081243b264dc9af05ee1ec40f28611064e0fc4c7587dd08361004183830d24ca126c64d8e2b0c324b74933894f129623ec40097a92476199c2f180791a9148ee285853513921c8491d57a98936184403a813702f619446a4cd4923c149963d8861107e21e5460a926530b65bca932c07d026e5d9a4d7c7b103ca184419383f131d61f743ca8421083a0e141cd83992ed2100430c92dd24ce253c4a6894b11f623ac40097610f6e4cd42d6866724ca4fac4d78534a4cb0c9c1f898eb0f2a36b437e8df924c95dbe18d83170c2252241d3807d02f205c433385392ecd5da6b7981790cc15d9627a86f6ae8f021404183a69c57183c99296f30cc21db43c18e2aae6f079420d57038e2248bab79c6612de6198ab53c297054a1bdab50c35103995686200841caad75d1c1db487f90fe2da2ab3c1e50c525592a47c1e5084136de130929e97b310848d3841a90ff323419383f110fe1b54c758beb136a508467d49b7822e5ce24dac3170e2646c243fd421191a21fc6db49b1925a24ac4009115266a5a3c639487f991a559c0f2832707e263ac3ee8795291210041c2839b0732413c20e98b1291e0bdc4db89b1136626d45ec87b7253e1ca413785bf0b82439c43f80ef046255b2ab3c1e50f2a0c4421083850f6a523e1f8892d1256200488a93350fca1864ab28b7a9b6f079419383f131d61e5461d948f192e1ca4137968f126e252c0be8801266a36dc30a981ea91f0794183982f27d6108470d8db7070a10fca4754d38cd6534c4c655658c2a554629c8662a913108420d943586221002a10c3f115a1500e0be921aa6d70fc419387950daa33cc2a38acca6af19a421f97a8a4cb1c846068da92f0a155c2528f190e8a09a417b9542a4371ca4b5051c5b0922cb28dbc629284145e6bd681c90a16500a194c66f0652204289ec0bf093a136a891c2772ad53cfe0c997b69c570e6c70bc17306b935263c5953d0e2a136c26a80bf08965da40194d018c2244ea676c941293e4a2417b95512e85327e64887e2993b4fac2004c9192960ebe400920f075e1f5a646c1d716ad0dfe1c4837e98eb1c3c3c5976498b723ac33498b8956f528cb8f49e592721b448ac91b693c704a41ac4761a38e4ea21bec7352a32278a1bbc72f3039075e1bb81d707f62eec1be837703ae0fe43ca83ed19da1524566876106424d624f1c7ad308d1d862a4981727222b342f68b110ec2448c594437d86fa2adc0eb837707f62eec1bb81d707f20fec3ca83ed15a2327a1bec1d706ee0fe41fd8795156e32341bb81d707f62eec0eb89e5081610341bb83dd0326075c1fc879507da316c1be89e298b731d43848c5a86fb0e24191837c98eb064c1ee985b2edd316e5398a71271127964f281d706ee0fec5dd49e586ee075c1fc83dd18ea064c3ca83ed159a0df42a383850712316c210968f062e252c4f2880126aa5592646cdb11c2e3274648437d959a151c62d968f129a252c94d880106fa5fe499a82370d3a36ea62dd1391919278e3ca81d707da278cb47894b10025fe4ab29113266a388c60849e38326316c4f1935498eb064c3ca81d707da0c84c3583c913cb278cb47894b1002444c99a8c1093c727944f18c7530da5682481c02112052ade1bb83dd174e261c4c49110802b19b433780151d5d282e18b91c10dd62ada268c63309421344c0a4759900a0eca1bbc7b10eb217746a485491a022dac19381d714161e541f68377291228341e88bb31c56185c5db86fd0fa624fc4918f3f0b662e6a715c3e9176e38ac37e82f70fa624fc49186cd293d1d6698f8758a19f1bf43e98f1f927e3d344914e2b81920acc1108b409a93282c5d34d019416075c3ac8b6b07da0ff498f8d490f621774396948907a238ac30b91090b663402715c377130e26245a08ab78e260c5cba8848d07d2032429e8ab7124a44f42104e2384425fba3acc75914161e540eb83ed16d60c9c5dd8ad1159a152470a4ad58a922b36c6c86c70d9a47123acc1d707da282c56a8acd08024fac5dd81d707da2e9c3ac98570d3a2ed2700c17d120136fe3b39814993f38ac64f8c9d1b79282e50581d707da1ec456683e91b7e0ff45b583271c022edc37e8f1f1c46424e110978527821224018855708525c1c9ab91e71e575fbcb9b4f1f8f2a381c5d94e2396525c745a04e078dfa1f4c5068941127e4a2447597d69c03075c1fe879507da126c309973d2d4e011421b8bb70dfa26245948b9b2e3a16cc5a0956704f22eca6fdd88f24d936fe5668a0b0f9e075c1f6840104e64fac6fd8e011c5636fc867894125125e8c71186710e2e492a700cbb703ae0fb45684dfb9b162b446c34d778e425c0a64dc14f241a5faa505cc9b07ce0fa40eb8403079a0fb45058d772fb22e6a6bbcd77198a0e24c1c4c9da66a) (q (ReplayFast.packedGroup 6 0x17acbeb83f10f2a0c9c3038acd0daa184c33e86cb0d8a1c2449b8c0b02fa151c89c8c0c8dab181c36a86391362185a303cc390f2a1284303467d894219f261ccc970bd65f5c36a83f10f2a333c5688c5318721c2460797c5181530e66ef91fb0d3a30e2667cc970bd65f5c36a83f10f2a333c38487031825333e6ef87d3181e30dc60d8c9db09624fa64bc7951362126c303c3f1064e181a4d8c5eb2fae1b541f8879513621b143f1894d192e306c64dc5bb3189325e36a85eb2fae5f145854c5398423c0461d49b187e22b446ef87d3187624e488a83f124ce47dc30c861f18725654613467d959a1514a1487d30c3224e4306911522b250aa303cacd0a8a3c6430286cb30b517aea108c9b07a21b5464e83f10f2a0c9c33e8607159a151462a8c5313621c242f5933519f250a2629c7170f165fc43d987b52a7216ec1c28e23062e2a624d8c79507e2181c1938acd0cfa1c5c3388c9b07a226c43098ccd0a8e333c64b8c53309a486a64bc7cf30d131669c9864298ab24b44958801222a52324d8c7950c0e326c1e886d50c72185c9f589b12d1e25344758c5525a2337a62ac7952d1e253c930867d2842326c1e886d52f8a339c34e898d19c926c662a8f0118b1181e33e942119360f4464e83f10f2a0c9c4d887090bd64cd42d48acd285224e42a28619222a45643f1968f0da20edc0be8607167e2eb4a0e869d192926c633e9421193a1e544d88c9719a24f04a0e9785085a129478c826904de550c18b8c7699a3325c4d88c9b07a20fc43ca8327199a2b342a3913b199d325e4d8867d2842326c1e886d50c7232743ca87b101925cf40228c97044209e4487892500aa015c3758a99281216ec8844c978936032464b826f24363c640be8559039636140b78138992f5cf402293eb0f9e1c5c62e89d3312126c633e942119360f4436a8c9d0f2a325c66a8d9919a216eca0e89b10f65335638b80c91bda1e2c11097f1124a2b1413c4c978cfa508464d83d10daa32741f8879511c61874be2817d24ce253c9308c97199a3684a0e869d18e226346cf4c978192072c020897904f22cea645d6d103a127061cd97a88cfb508436a8c9d07e21e541938cd513821c0c6ef8c97266a16a45669429128224e42a286190c3e4a2488a91590fc61b441db817d19c65a3c5d683170e264e9433e8c8b3092325233ec273056a080433e4c978f2a0fc436a89c10e06377ca108327192e2b349d4942923f6151449c86190c3e44548ac87e30da20edc0be940319c64992a01d68f0c264fac64a8bad2b2a322a64bc9c10e06508436a83f10f2a0c9c64b9265280618643e98acd1272151488a91590c0e50ae3f1817d31bd500e3ca83f113824ee63819428a4cb1c0c6ef8d9923834ea46cec5bb2b05325e38183f1192e4ee4b9e848508a6616cb9f4c97a7d60fc43818c9723865a3a64bcddf2ffa325a4e0c3f10f2a0c9c8e089c10e124cd4a148acd127218642a2911522b21f8c36883b702fa338c5d449c1a3821b5431c83f10f2a0c9c4e08acd24ca185c6ce85471b52500c36586c53109500e8fd98751b8149963ca861327d6376c64985bb2d1e492ec62894c93834704a1086d5193a0fc43ca8327138216ec5668547249636cc89d8da8a4970c9c1f88acd0a8a032492594292726191436586c5039e5e62925c6192b265ff470d51c18daa5f145c74d078e5e50aa66acc9b07a21b541f88795064e33543818ddf159a4ea4a14854519f324e430c911522b21f8c3688b3f076e33be0be8ce38942183266acc9b07a20fc43ca832719c63c0467c8acd0a8e33bc89d861319aa16a4c3a8d069bdb5ff467d4ddf8c3a50a24e0c9c11b3a376c137849b27725cf478c84850aae114a641c7cf2495307e0ac95e6951701340258382938336749f58c828dab0fc456883f10f2a0c9c4e086d51bbe2a2c54b8a9919365f5c93283d1184247046d04a8b9bbe1b544e083f10f2a0c9cbeb8c1f2dfe2a3c5458c1d193617ac1e88d9b04f2338260fcc9d07e21e54193926503ca37b44a688eb16160c5c60f52658e1217aa69bc66d0cde34da8e0c27919cd307ec058420938332741f88795064e5f5c36a8ddf183e4994b7f8c1d1bca27042f583170cd233846cd91c1301209a464087292d1e486c4a7894d2fde243260fc3f10f2a0c9ca018c1f2e023084a4a8da0ae031d846f6c1e524ce1864ab28b76983f36746f68c1f2ad7185429c80c929ce5d42a01d4030e0a17aea149335159a17ac49c911522b255aaa01cded136a307a6efc6d507e21e541938ad48dab5f5c64e83a90daa607c6ef92651bb22a3c5458c1d1b360c5c38993eb0936184c8e08c810dd65c0490d4ddf993a0ea436a81e52ff2377c6108da127d63614a018c84b03f32741d486d52fae0fc43ca981f24ca376460e8713244e1f3c8fb968f1bce32043399868b03f32741d486d517265fe664e83a90daa5fe2c0bc52f0cc95ffe4009334aff30794b818b8aafdf17bc49157eb83ca5c0abebc3d3193554e611093c109121ed41c283592a72388abe5c6e909b95f163ca8f00af6f552c67d4f01864e18742a48f00af5b1444321405b83be184425086250e5e14bcc5284ff00b61972bd4c08f074e030c11082b2a69f4d3c3f44015838e00543308129319d5dbe2978665084246c437093a32a07099ca8157038a5e26baa51c7050cf9) (ReplayFast.packedGroup 6 0x18b4c024e238f9e460a70bc7cf2301383630e958c828f01d40a34e0987ca50726ffc797311937f638898029b8f1c1ca254dad80a2541a6d4c48f29c50d560fb83549b3b00ecb13466d873219b2686c3e9060e1082684c3072475325e64b970a91fb1c1ca25820911f93036bec8b2488571cc4185842a901f4fdc4074bdd88420c5c9844a1988421d5c1cc92dc8ebf0fa4a0646c78a9245843ed86c70d92248c472911889b714e426d84d3093259aa337c5390ead197629c86152aca19740ef96648cdb09841ac4449863e10820ebd88107a624fc7888922802b19bc2a3875f002a2cf433785470a8a19b400a87950f620f9c6848a190e5a2f740eb85dd0b76442486d861307a6112449f88eb0f6e18cc1c2939b245a1d9c3bb974920420dc4a9a9171212d112699a93a9181a11246d44bdd87ce189c30881e52aae5bccbb486610ece1ddc70b4a199a1219bc2a2866d002a1ec450c81d70bba16ec5ee91089a1319bc2a48547002a2e623afc66f0ebe0e241e897d099e7200cbd64bdd8f2a33cc5ee86130cde151c00a87951e3236b2679cd9d2669317631993c897bb19bc2a38549002a1e5478c8dfc9517119c9c04a198c4e4cc2502c72d2ea124ce12e84208cdf1e5433789330cde1e541938921139324b43d9466f8f2a0c9c50680150b5a16ec2d98c8d0cde19ac36387d3127e23ac4e48a0514321ed41c4869d19e1286600a8b9c940b3d3436387d3127e23ac3ca8327141a0f9c78883d307ce25f44c08b9d2a722c324e4c3270f2a005433685ad0b6616ec646866f0d8e1f4c49f88c92f7224e490b86cd0cd617042df81e51e9a3ad430a861113922864545838b07122814b09949e95171f4c49f88eb2e2d28667068dad302637f24e4c6c70fa624fc47586cd07ce1ed41c2842105ee527c5d0466f941a248c490893f125a4cd43eb91130fa60f341e886fd03ca19bc3da838508420c5c3aa934b181919be7048aad155636b4617827919e519b62f580150cda19ba499c6c72b0919be33789330d8e270671287d292671e5419389328cdf00542f58ba48cdb151c5d244a78a92151c6ff43b78c2a3d3200ac0151382619400a98751c46075c3ca8f191c46075c4e080150c621eac9e283b707de2cba1dbc32731d600544e086310aa2564c2dd866d0f564f142538cd91a1a317450c8a1717e24cd454589391a12456438b8739076d129e19398eb002a270431885512b26129c3d593c50f9e1e543d883e717ba371c5df867121261e2c4e489c70f0a19bc23296c69b8f4ea4545893f3096371a5eec7b118ee2f7478f9093194d282e1f38a0a9383270475780150c46079430886610b5a433a757c1d70b76433a4e0ceaf002a15443d883a91e1a0f9c8bc81d70b7611244e08f2b07a65bf486d49c187ce07749b54449938211228bcc70f07ce1544311956903ca1844224866329121814b9f84b92d425e22867c5eb219d37eebc687cf0c2637ea224d785004a1122795c5eb163127061f3831704421ff2224c3e70e1e1e2cbf883172f0a4f0411084490d5e270479550cf8cda2d2a786c5eb1e1a4cd449f984b17853c362f58f0d170d3c7e937954125a13c6637e8d369d5f3c3471181d70bd61e546ce8eae9e1b628c00a4e239a0200526f6c8ef0c85371692d8db698bf1c7c3a14c4987de317a545d3a92aee2632510c79531b64dcc96847fd81920aca00ad31f002919be3e687ab0f0a16ac8ce816d2b7519b63ca838907a251ec3db432987de63aa00ac32914421e5400a81d71bda1e5419387fc802b18e42a485eb002a1b1c369866d0cde1f4c49f89391192485cbdc975f030205fc0f28eb503aa21244ce87f8802b1e542a48327141a18e42f597571246204443d892d11ca24fc46292710fa61f5c99a91132f72186436483cd07a25d7c0be818102fe0eb454581e5002a559466d8a8315023714a9c8c16944317ac5d843298bd62ec43ca832903ae288430b8c491bdb1b1c69bcd9d0fa5312619387950bd616ec6f685492eae204449689390f6e0e243e991130dfa388c7174a2183ae1e541938f4d0ffb5d5c49692d0865315242f58795064e312430a8eaf127e24e4464929b1246485c19497b90da65d7c0c0817f0ffa3c440dc83e71a6e1e54026804b14420e241c04d378c7234da3fec66d0bd61854757893f253618e43ca8327075a2a2c3fe884d03aa079475a4db7864e4b62624cc49079a15243ca83271e3e1f5a624cc490a921e541938db6989315242f58795064e312478f8eae989331242a485eb0f2a0c9c1e883d3219e388a757c7d3266a1bf46e54e2395fa2bec6888279189531262a48795064e31246dbc7d71e1a4f8a624c3270f2a17ac0f286390a9236dc50683d11892371499a893f1272232449192170ace3abc8d2936c989317ac3ca8327292a37b41e98c489b6f0c9c3ca85eb03ca15246db8ded1c5e371437e93350926250449f893922c222dc46492170c32333c9b64ded8a9228326dbc5ad03ca33e6314921c99cf1c4cb95827325a60c2c98287571b6e537a672c62b2abd0ede25085510c5e44e4253817d031a0edc8ec8269232d3356085946a99a309bc1d94ccf82fa45e24f2c7ad13c9325eaa094a298a710a42284c398e5e140a4d8c725121924de28886ff0e8d1b56390874289635ecc258467d81ce4902323c6190c8d181e24b84dc8bd7))))) (q (q (q (ReplayFast.packedGroup 6 0x32749d44ca58f122f3a64dd87b0fa530de95f926e9857185486f4c13821a2fe60ad9650977b18d49e2409b81361e2c3c48bc0973b1e6c43f409b8f16026c5c747658c66338a04dcd23194a2fe43948765191a1e3c04d87e11936253204dcbf90eca323404d878b0c32187c5ce892d10024cd43e986fd1aa92e763b28c8d17f2187c30c878f01361e2c5ce476597f21e2c3b28939222a2ef49008b58973b2b8c5ce4bbd9a463292571c76d31291d963b6876515c62fe43c7809b0f162ef46098d7d310230da5decae3266a1e2ca4a941c95c74cd43c58ae3050e2ef2573c71915cd2b8e3c58bf9266a1e3c04d8c1322262b8c61b4c13a66a4e4431087d32226478430c8c2b2b2a304a691d4111a4537061f6939e9b1b05f44dd4d6189060984361493b92761f5a6aacb9d16fe56545df4bf997f2348e3c5947a97f34f545fc4d198e6a55fa64fc7510ded30161f3948e977b2dfca4a8b1295cf57ecb5c4ae38ede1db464f4a3987da606244ec04f009a37fa2b5c039007a15aa1d7c2c5293d026e1d7878b113a2ef41f6809b0f1e1ca43f1894b100228e4907911302fa14ec5894a3981360ebc394878f177a0fb43f1894b10024cd444e878b15c628dc51c8d23301a350a571c09b075e1ca43c78bbd07da1f8c4a58801266a253c930889d0f162b8cc6d8c051b86386c5738ae530192b8e5718ae11b82603470c4c0581360ebc394878f177a0fb43f1894b1002444c04d83af0e521e3c5de83ed0fc6252c4009335113a1e2c3b7876d180a327ec3593b7182530166d9975b186d026e04d8bf98f162f0a5dec09b0f162f0c1d782bf113a0f64ad88245177a35543c58b58977b1e2c5de489d8f16515404d83af0f162fe46c9889d191a16ec6368c9f0b5247ec3858c04993f1e2c64f489d81361e2c5fc8d93113a4b941d78c9f0f1634626aac3f527bd346687691fb0c1e1c246b04c9187ce5cda5fcc78b17f2026c6aa4bf9875e00543c8889d25ca1e2c1f991f7129a252c4758801266a62045fc92d119192fe61f381e5146e28e45fc941d083a0c4cbba853529d122763c5889d265a323404d83af0f1632446c99271193f0fd468c4c918f160ebc04d8c9f1aaa0fcc6484c9f8a9238b46c6878f0e520fcc64f8acca65b026c3c5946328d652349968e2ca91b1e449108d54a8d700543c58d42a8c7364c6be932d8f1e4882972c09b0f1635549728c8d07da1e3c6c7cc5525a130166b08c053196363a972d2e526431db43b252e587da026c3c59271002a350c00a83ed1aa23554648c79115aa32448fb52719b262dbc8fd86fd0e121c2c6c78d612ad6301204dc767013646d69918c8c913b350c00a8d7c8fef1914321816101de202204dc78b2642026c2dd878b16da1e2c3b383fb273e2a1c9d386eb23c21fdc4a1861928c5026e3c5809b113a4f543198d7c91df0fecc0c489d8ece46d204dc5bb0f16026c30c8bbd18da2db4acf8bbe813716ec19b934711de4cb4077809a90a30f641e2409b8a92214449f88c90ace056c04d48518a921f5c889927111ca23242b3815b03a20f5c44e885099571dbc3b683e103260f2437a860c98cf4d9c99a409b8a9224fc49c88c9242e159ca1b9119021a04ac04d92e51051136e30a80c90e32136a1d8c72d2aad0ebe3c58c67191a0ebc1d88cab26631d9c99143b187620ebc3c5933127de3552998c7671c471cec3f843b1875e1e2ca0883fd1aa90ebe65283af28220fb43c5945523ee252c5b688013102005499a878b283a4fac5fc43af994a319c64683b1075e1e2c9f78b6c875f1e2c1d7933112962004c4093350f16388c6d993eb186d388e4a5880131024cd400a878b0ed6348c51c8bf907d6388a998c78f0eda47dc3f28e190c324cc21d7c78f0f162b54a358015075e252c8fb8d50a8d71e2c5de8b6d23f64e9c3858b12876332943c583b128d551ee5b69321802a2d623b2c62526610ec66338c8d194a0ec43c587650c4a2ea23b2c78b194a319c64683b10eca1db49908ba88ecb12845d443b1a8221e2c5b6878f272218642a487250cd61e2c3b28941127e24e4930943d242e0ec49b6975f0922507439e85252b111d962a487d30fae1b241d583ad0eca23a4baf4c6798ce32963c58b2a98cf319c3c58ca528223552652c78b28222db42f58b5898cf1e2c6338ca528d7354400a941116dd51566a8801516dd329e2c785dc98cf16ec636878b0ece319a636c7910dfa5612633d16518ce329c00a8a8707f631b2a25c6fd2f9255dc3e9542b81ea036a9eac3e107f64f5202dc05b2e0550766b080151a4535566aa80151b25503639c84fe9c4757ec711540989fe500e240846c8e931bf4ba1979b0e914f8e18b9892a7930c0412987b491c31c243ad88e126514dce91394550fca23a43ad8ab6a6d75b34bbe52dd851e3e6296cc11d014b02940cc52658c3e1e6491852498dfa470c918523b84f6320a910c61d2721487630e921b8fce4d1c4a551a584ae07e4169823ca2db09248b648639072218ca76519d829a05243d39522a32f1f1c2c48784a30742bc7f18563214d4606829905d0ac63f5a097c82f025d22e6937843f117145e624b90cf8a4e1352701d13707aa0824701893ea12709f49244f2b86ce50f278fd74323564ea278cd1a3026119be388866e9e1b042c406454d8a9a1fea75ac671318d3abe3e892209c4b) (q (ReplayFast.packedGroup 6 0x1db43b08a5299572e7c2d9861f271e32349928b8094a71e3c52947618c3217ac1fa8d890b66187c9c78c8d264a2c84a088b628b430d949a583af0c32075c3c7809b0eda168452985eb0ec1294e9d48941127e4a24475926f25a2282e5a78769a64a32323b0c3650bd21da43b08b4d28222c723b0cd5b03ae026c9d48941127e4984475893506d65c2a2d0c365075e18640eb85a116b617ac6558b6e8b430ebc30c81d70f1e1db43b385a086cb4d2c1d781d70f1e026c19b87610c3a15243108c8d275228344a0893f12724a2447d88eb222a0d949a581d70f1e507415f941128aa351450585eb14a62dbaa2acb530bd63622a0ec3af0c32075c3c7941d15c62d4c9008b24a83b4d2c0eb8a0b2402294c5964a0b81362d74505926f169d1d865aa809b283a1d84593541da8222da40eb85eb16a94f7ea868881230d294e3c78a5323ed4f16972839086cb1c0c3c7872127725aa43a287430f664624ba187b5087a093c07885c106ca63029dcd7a323564cd23b0c76124014e3688a9200a697026c9a593a916ca24e4a089115164648045a8534b83ae17ac5a84ca1994235b22d0d1dd23ee11644a685a111d64e32996cb8b0c422e22990c72f09fd4c6e14a80e905254b961289742a4e304fc92fd6251079451621b94769c5b485c8a24dff8bd634aa652c5bb19190ebe04d83af0ec2493a1d7c09b075e24fc9d443af81361d841d7476987da0fd45a6981916a90ebe475876903ae1e3c65283af191a1f843948d5b310e075c6a28d8996ce50445924d5b96de50445964d4d88ca13fa6a2c62915c532960eb87690bd61e3c9c88ca501361c0cb8a872525ee24fc4758d4d0e420ea41d78c8d0fba07941f38d449a9b0e14bb08b5516a661d45ad4d45a9122d7269bc16103b648f41c84d2f8c521682652c3cd03ae17ac1d78769191a1e3c04d939107a634bc1d58b05194a4c846a28bac9a5f075c3c793b901353296c5d98d08ed3026c0eb878f0ed21c0cba69428994317ac69747698ed22d92642c2fd05f620223b4c1d70f1e026c9d48939222a1f84394876889b71c843948c84875f497c26d81d70f1e0eba26dc4db03ae1e3c92f87e124021b1469b8b650ed3504459144dba4be075c3c785eb075f1f8436287d303ae24fc475878f25a22d420ebc3af03ae026c65292f71272445426d8d5b0f122dcc9f78b5f07da23ca26dc78919410ebe1d78d5b0136136c0eb8ca525ee24e48ac87890ed61da46a6861d175e1284b958b172e122d7a6a6c09b03ae329497b8939222a3532650cca116e536061f69430994b32946adc09b0e06075c3e98939222a1e246214d4da4ce356a652cca51b020f4c6ff83cd0f122c5c1d7809b0e061f4c4a088b725121e243b587690e266024b95827309224c6c5c24ca581361c0c0eb87d3127244543c49411188532860eb84db0f12186430e8cab175d310e9388b3095b716bca3841d783ae329256cc1ab09a9136e0eb8789179e1e2471684db15b2310c6a6879b15b650446c4887f87a621fa56dc78924be38b46508ad9875e282e71585390e221e2c3b587692d86446c18e93750c2a5704aa344db9c5a282c1d7878b09b5282e3c48ad915b638b450583ae994332849008d4c9a8b07943c587890eda1dac3b48767062e5e34210835307320e6c6a296d5253e14fcbea86bea4e348045af525f929620049d4809a8da31f9c3f286d124bd075e0eb87891b7e2eba70ec1930c19075e3c48b950a921e2499883af01361d9c5dc8e1d1c5238045c2931f22362d7c5b998cb1746101419387a103ae2c5a714d3a9127e23244a088b70a9210fc9de96bf0c76159270ec3af0ece2a1a50cc713062e0f9450c4e0187f62a1a6fac539269535c629384970e5e495c27f978b2b8237f26aac79b0fd115a62a4843f0ad1351638996d50ead346e085815328d9239e8bd97b111cd21463b587692d850ebe4288e010f120ebc6fa8ad11a6521467008789075e34cc1fa83f11ae2321a1d7c851075e1e246a28d1b10a20ebc3c48e1d15a2380268dc851075e38043c48d4507ea0fc468d485190a218643b695931aa9214604d93a91c0221443908939222a1f843cd8d5a9b031e245b94d5b8f122d7a68dcd8128223262428c78917950ebe7008789075e21446fa8e2924421e6c6ad48519c021e241d788510c3a2ee2428c8511c021e2404d93a912724454ba2923090a338043c4809b0e424d1c4a587e707da1c0c90f817d27221e6c3b7885124e2346a780c79b1e01349e3cc9832875f38043c49271075e37d46b88d33190e32761fa8ad0875f026c38187891c0249c49728d1b1ab650443908c692752250449c9261222a4b7c64e8d3d1a4e46dc6ab879723f60ebc98c52e58f12380493892e507ea2dcca088b30a5cb38043c48ad1179549c65e5942116bd478639087e69c03026c3818e2d194a1e243b687671796125c9388b3126462ee43e991e112722ebc8ac98510c660fec3068b731c022d7a8f0c789172a1524598873901361c0c334876d0ece1f4c4a0893f24c247841fd8b7316be0c9c4c68923178e1e845d186352afd478604d87030f122e543e98943100624e490b893f1192152419b87670fe6596c30c8ba3286e16bc92e914b23c2159a938cca50ece45928f0c519182535c6a088d709c5b35546ffc7891729370e1f282b29aab026c3c48b851a47) (ReplayFast.packedGroup 6 0x4b161ee9110a557064c1ee9770a4ef05aca2b5233864e248a8f4d1c70fad478e94b85cca383125c2928502a36b0fec8b6c62d2859323e3938c8ea2a30f4c962514584c60c7a87cc3f12fb143a639c85089c63125cbef4e11af62253a6e5c47f08d937061fe92769b7f0c943ac4da58f9e5f943064d9d81361f3c2a886310f56478cc2c4d898f2e1fa26c0c7750c021fba6bcc54912453586334870323d24bda6adc8050769356633986710d7d35169c689389a7f4cd48d5945c9a5f0f4cb844cb187e2565a655c6fd0fa9323e1f78db7046e4aac1684c81aa96225497d4bbd8dfa5c7257cc267074d2b8e1308224956754641e283c70ede1ddc19986e30dd60a0cba99381085200ca1e5c33105020f2a167c54b0c421e649ca42cb859e0b2a529c09f006528e638191fa93c71f3cbd347fd8136010c020835e8e93026c19598532b2115ae5b3801516a50ebe6b0869a86cb1e4c3d941d796d200545aa409b86ca1d9c0eb83af236a026c1d781d706ca0cdc3b387392e4e15aa2d0c04d22d910f621e867a875f16841d78b928b43168451c809b06ca075c3b3922d16a22e3430c93a90e9218d45c44749927e23ac46987950b6e152c91c87b706d245822d0ca5317150ebe2d083af03ae026c38183650ece561c5de8b888b4328e45c643af9472026c38189e30cd2294c1d78dd91ada320413787230b42366c9d4849323d1168639193a911ea527c4a08c1d05ee4a24ba183e504021ff21d7c09b03ae1c0c3a493a9128224fc944926111f623acb54846115661d0c2888c71075e367cb1885a08e932b8c3a4809a95c72c8c47a8b0a95671c8c59147498e320fac06493a912824a2447d96a92e861d2421b82010a1650ec26c4a8b8e325fda529cdbf06c929169d4820112824a24ba14a39a6620d92505c19328c1278e9ea836490a3139c21a47bb99da4ea23c5cdb71a691e2630c981688c31e4c919436586ca11845cb45c1802a0f4c5fe45a18f221c9c347446181364ea44288365179a075c2d087950eb6282c4f1809b0e062504944867b087a5d0c01d893f11d6464c464885106ca1e2c3c4876714721c742e08a8b191a32943dd8a5325ca2f24522846b0d36096c3618523091e43fc87c851908c12a2e1b28a45236e2f22522c365174928e60eb85a10f2a1d6c49f88eb1192250447d928906ca026c19b85c1148a1c0c3a2874301e25d0c127867b087a00ec691880b117e146c2dd8a390f7517062e097db0f75294e1b28a4494731c0c3a2874301e25d0c1278a8b0cf5168650589e301361c0c4a092890cf610f4ba1803b03ae24fc475919311f6348c1b287b30f6a4b4465285c125ca294c2d0949f0e8603c428d8a39117e2acc4054a8bad2a221c9e24a398a3622fc8db8af9101516865298a0b127e23ac2d08a3894a7075c49f88eb0f663294505919310a20d947088d451c6116860eb80150f6632948c983650e46294c6a285a12822323a529cb6f282232c251cca0b03ae24fc47587b3194a278c8c983651a7e46dc6ac4a0b90a20d94505871f1799282e04d81d7127e23ac4a092890e061e4433d87b30aba28342e085ad11de3234b85843d232623ec930885106ca1db43b386910d1e0d9c22c8a0b0e8634bc7084a0b83ae1e444a092610d2224fc475809b25125c2c972974306ca0cdc6ce80f1293e2f324f1c09b0e062504944867b087a5d0c49f88eb11f64984691885106ca075c19b8dcb075e37243c8871f26325c2c3d98c5b0e8a1d0c1b382490b8203c46ce48ef8f224702428c85106ca026c9d48941251249bc5c3485187ce21423fbc7f709a9214629388510dea1c440eb809b0e0623bc9d489412512451433d48ef994a323438187d3128224fc94488c911d65d0c96887bb04021d6c1c289e30acd183e24d860f09a91fde0e084d88ed3126c38893488ec308f41cc8bd88b4335e400a8d3e875f2ddc1d781d716c600545a7456b8b764ea449f88c90ad6250c40188eb12824a2438192d10cf65d0c3dd875b0f2a10f412885670fee001ca8b446787f649a21d7c3af06ca2e1a1d7c09b08ce0ebc1fd94fd0c324ea449c92170b4250da1d7c3fb08ce0ebc0eb809b0f161e243b394fd275224fcc4398191b4a18ac652861721d2123c2c58e012709119e23388ef1b31119e04d83fb29fa18649d48939242e119a1d7c36501360fb41d78da329fa4ea449c92170c3260646cc846788ce16860be943088cf17cc2a5965b1b2d0ebe1f681d7013628e41d794fd0c324ea449f8939310e485c6c0817d286e596c6d243af87da370437a943108ce0d945408a830156062c1d7803288cf0fb4140939e875f1e2c3b684672aa610d21b2c3af0b420d949a5861903ae026c3b687610bd661d45a9861f2e4a282a3b0c09b075e1da42d083652696075c3b687671516294ca088b4d30ea1d82545c3ed0c320afc1fa896712d62d341ec9151273e603cad886eb151600ca529c3af0b420d949a5861903ae026c3b68d2316424c94646861f30ea2c923b4c7690b420ebc30c81d70f1e3154571476986ca0ebc30c876d0ed2294cac98b7894a71da40eb878f266a24e488a87e30e5251523b4d34b03ae1e3c62a91928b430d949a583af03ae026c3b685a114a618643c78cab23ee253c4a6928911d649bc8c992d10ed22de2655c6191955294e2d0836526960ebc30c81d70136))) (q (ReplayFast.packedGroup 6 0x3904aee8dcb1cde3b8c7508e7b1dce15e477481b30372398c77082b90216544c0598c189cdf38e4720ce411c892b6672280eb1e7638e472280e901be393c2758e6f02ee122c56c87730efe13bc2d585de9cdf3914074813b1ca92b66722813b15b2390432d86551d6139060758f3a95b31dcc3bf8ad90c52169256cce4515b203a409d8e411cab38e47504e418cb23d3a56ccad91c8a03ac09d86e50dda3aac79a864f09fd2b6633986752cd10a9eaee8dca827704ec1538e391c810a9e09d80ef01ba3ca421b86ef0f0219c433b876b007e382c7468e55054e3b1c028809d02223c1c7698ef715b23a4c1e48e812f465eec1b08e6f1e2e0d041d68b3695b319dc3388e0b1d8e3ca421b86ed0dba56fc7379601050e2b640654e8181de3a34740813b04ca3954028803f013a476406e877f0f02049ca8688351092075409981bd011e123caec550d81de3a3409d8e5500a200fc04e91d902120444769806301ba04fc1bc97bb1e2d3bde0778e8d1e5219dc09d86711c163b1c72a81111da6014401f809d23b2042421b82a700c6215c42e882f2e923a04a86972706e23c5c2048ef6ae933c1c01f97a32f1639bab93c06306f2543266ac34119a93a3609d8e39891a5fba09dc0ed01de1dfc3c097491c723b94028809d007e4764746813b1dd206ac0de81269d1b014401f809d23b25c9c73d97db1d1a604cc0f982fac8620ac42581d4b03f39ecbed87810ed61dcc3bf84ef1b4a014401f809d23b25c9c0948f29086e3b8477484c90caa185ac09ce7b09de5f6c3c0876b0ee61dfc6d286391dd2132430b553997de20aca9c80b6a8b7516cb2e57e588e648fabddc2df01b504c6bdd81309e535f94794579981ee5e62c07d6511da16036086880cb017099c92157a380a65e8ac04c47b0a364a0c2e34e3981da039c71c4e8382c605547414ed1809e013476857dfafbe3cba72ac0ef1ca960165dc8c8d19c1307e0898c1e9d4b3a9474e81111d3e042472f877f0f0239e409383790352543475188292f15600e37286710dba19cc35c95d70ead5ffe3b986e5081a1fc2bfec15319a945463839150aff3206405a4f0d82a63c32bfbc6e50dda140abf7c6710ce65fbab72c4752dc95fbe3aa9306afcb19c433a966aafbf3d042bc8e84afb7014c08e8a52afaf024cb2a94ad01695f4637686e50a095a46b489698af8b039c95b57b38ee61dfc02980570b4d50660289418abc3055408995e0ad3b20d4b4e57b18916177abd4c48b2be55e9e24585e4af4704548ec50cf8dda1b748674dcb8ce619d46e551ed8b8e32942e54a538cee19d401f8a528223095c16d91ec8023025407480b4800f2134442884b10b220ac0ae803904a20cfcb6d812b072e0e4400380110222043c3ca880b0416083c408870711ee10f2aacc7052ab15e6e04980b4af330b7c9b4574d821a5d32bc5c34102550a9e37686dd054e070426a9496af1319442ef577d8ada24a2bbac2670f92538abb4c48309fd5d7600680b4aeaf1e043b5954306ba57d2ba6c15b0255322e148947485ff05840768c8b05fd5d2607080ed1c9d5cf612d94e2a53b4a741c157378712301ab93ce7b022a398ab8dc74523a7474c655570d8ee61dac3e581732b355c0ea838eb4ae031b9436e8757020654b2a83c7730ce219cc3b59506a57f4afc6e356ff864e5b461368758ad7319cc33b96b8ad9b0384068d6a101a15ae612d8240ac1b0384b0696a1a5265a7642481d0ad270f4c58c568f8802106291ed23d03a1595e3cf872707de5c6a626ced9189a3c92b28c6730cee0962b25c6730cea18bc2364ea79d4e397a770cee11dcd58c673a95e91d31589eaf48e8cab0f1bbc3c09586989331246654c4d858a3bb252bc2670ee619c4339876b26b6295cadd45c1989a30242e08c24ac4b371cc5a954aac2711ec29055fb891e575aaf3c26729c5575e1328d589d8719c433b95409c6b3b1c71a84ad1d854abe95783d507a6332aaddc6e50dba1d5a781ce3d1e0612b47834c378e0630daacad5d71ce93af612882531d7956463b9876b0f9556361f28420a4ff19c433b804304ba49fc1125589a26e54cc6045587ad6e0f22ac1c33f2a2d55fe01d957784a255b2ab5c261271a123c26b4343864a0f441a14ee19cc6158c77055699d963bb41468e44aacb3b2c77e833f1ce9557e33886732aaf021c04286bcaa8719c433b82a12a830974112553980165c32a83c7cb091e4c1aa76c7730ce219cc3b586b904b61f2ca74c48f0d79523ea478bb8a9c712346ac542f8136614ca1754a381ce52460ad81d0a91f32346f5548d89164a7c2f3527b891649eaa3dd03b1eee0a348225477991a2ee2a38d061220618fc886546da0c2442432091029c4f00fc02190791c4e42c2a35c4892d39518e65287b6a8bb152ca4854578e1255d499a54558db6595aa0ec7ab0aa24aaa874c4a121d137b6bff8deca7ff01e403a85dea48f1cbc02b8051092e491a9eac7330f525f529e2c481091613fa99dc3fd0c5a4cea9c6c0432c9538765b898551c394aae02980570b55387670e8b7125564e349c7cba10c3e2eda9c6cf3f16e14aae30c8afd15f64aaa9c2c7772eb938765b883fb16e218643f984a10eea38729a5c7750fe54d26b1580a689c313a42705331822a4ffa992c0572d254c663ca87a117454bee5af83f516614b965d7861d179d) (q (ReplayFast.packedGroup 6 0x29443fe896694a34b4c4ad47fd85f61e6c62d8a51064644dc49f944527ee1ff45704a518daa00d453589fb14a2508c5254a6ba822258a4c5d2d3006a1aac73d8e4112ee0bec03e807b00fe02045358a2f13662aec62d843f149a2564a088a068dab390417d86390daa29dc30e8ac314e2262c30b4a778daa0bec7208977007e011453b8dfd158648843cd8a3c94ef1b5417d86391c8225dc01a861714e248849de879714f61a8c53b4a718daa390456192d30622389c4d9498b9c2e00d236ac2fb26a624e488a894111f61bf439086391c821b543a1851114e2482c72f46d5892e4d4c4a09289006a00fc02286d509b21c6438a92d712c6256c6e3898a8dab0bec9a9894111f61bf428586d49cbf28cc2888a249c0f10fc4ac4ae595ca29ec3c38e069c834954746895b12da0bec43f89669c2f1c44445487f8f3621fa703c043008a34fe38a868c990b1c843a24c5b87e20f4cb7f4995864e1d624acd137235644ba4aac3f9124f0f7420e47fd806a1a8c572443d80963c321c7cdfd144900d617d899512b2249c01a8a290bd62924a089723140100d649389590e160bec4ca878f057e00d43fe89551a7e288c1e99881128224fc944886911d610f41c78d23144a606c51e87210f661ed4a4f816519090e3e21e88eb04da1e3c192820926060e3c62d931b279134fe3fe892712b2504417e89f68ffb249c334895905f626543c78a0f12c61ff41e6899505f617ac493878f01365044c2983211a7e381c52e4d3f92b2265417d85eb124e00fc02283111bfa291c21f8d3f05220a2c7c047fd8082010c7208385259e265417d878f124e19a497b893f1c821ff4491854912824a2462d8959141e17ac4fd8a171cbe09f439883f906220bb4b5c8e171a4627f23fec995070a249c17d878f12b219a450785eb06421ff4c5589fa9c83265449382fb25ee24fc4758aeb8f1e1ed2507d13707aa0e241919810924f256417d89950f1e01f4022807f1c8224fc4758aeb074e249c5488a37141e0e241ea83450f6d249e17d8995124e17ac4b3434590ee0e241919563068a158c779492795d6390449f88eb05f626543c787b3124e16cc51497191401249e720893f11d6265417d878f0f6616b43da8939222a250447d892712b21c2c03e801b1d520e245118a3b145609f41fc869d0f5a28f439098d12e961864b3792a69d53258c575ce41127e23ac4a088fb12b21c2c17d89950f1e010c022807f01020cdca088ea529fe1c3c36087b50f660e142d687fd0eee1e0c7548a490b662bac5254ea982ca00d42f58a2912aa28f42df8721190a1d12752ca91146e005452a4e41a2262562493c9590e16470c4ac870b0fa624fc475894124c20bec4ca91f7249e186403e878f00321ed43d98927126a16b422c857306d628ac0a485a292b3265417d8e41135a256452485eb14513906720895912b539064ca82fb1d4a0f3472089a90bd6269a752c03f00863a944d4827325a60c1c52e82b719561c6438b8941148e5f1c52a4ea585f626543c7803f008617ac4d3827325a639041838a3d07ca0adc65589f70e2e250449f8325146e4a2462d45e18e421bf42f04e938c425002740c49326f539761f3985295d701f400c846b2705287e2db87930f6d25661ed8e4085f739748b382fa8a1f06b489c42fb953e3a0450f8e5d05f62bac74982fd8e160f5495f42fb943e3a4c38583d5050e006c02286ab2fc22bec38a869f15022bdc38f87db128224fc47d88c90e16256401f80350086527c3a182f705f60bf428585110a1e2b740f289af28f62b2cab6854902b6058c2b34e93939e3a361f48e409d034b5c72e4e6f82c23f9272ece5d12ee26544b6801512cd39767378e5c9cf71c0c38589be9cdf0f749e84e5f945e281c1c48ac69cbb290c57f8a9f2822287c1c4807f00fa0e9c020803f008a02041ee8e5d217a07340f285e69cbb49441ee807f00fa50441d383f90342106a72bca43153e2bfc00a8a629cab37f45404e4f8e165b42725ce5d245d29c6538861d14d5219e6e383cf10cd319e63391929c9332946364e41860e5e326e8c05500a21bd437482f498a703dcc37447d88fa314a6e6d527296258a266ac0e52d2930663cf94d2854f1c14acc40b3827602cc1538e79036e3a1256cc78f18aa1ed2153c0b3054e04ec0d78eb6854f02cc09d82a7033a06ac75842a7816604ec3bf8781024e30641538e4b01ca038c72a8eaa854f1dfc3c08127054e02cc03186710cee05dc0db81b515b203940718f350cb6122c2ef856d1dd2382c7398f0f19aa3b2256cc1b718323962153c0b3054e2b646e681b71cb202cc1538ad91b9a06dc0728e391e69373609d80631e523ab472f8e4b0ac6042c072812d1d5620a4aee8dcb106a52fc7544ad98cee02cc3388e0b0276018c06e877f0f023064093819d26d20b7c75242a78efe02cc058813b0f020a9c7508ead1cbe038c078810b1c963aac2758c192bba3aa4093818d0af22b62153c0b30dda1dfc3c081b7033a182c0938c191b9a374472b8579054d37462b680e501c63b947738dcb0af23b8a6e6cdcd054e038c77442a79c9e394c15395f09b9b1dfc05980b10ee611642d38ee901c639240858e5701e22b6260cc03f0cee19d4a0c4ad980c63ca433885632a2637446e687050fa6475cbe740b38276018c79484370dde1b7472280e915b2) (ReplayFast.packedGroup 6 0x1a8c00c89d5134e28dc5128a3b04d61586393807080330c8c01a86a311161b6c01f8043124a007400c89cf2b16224200cc07f006a006c11e888b0db61aac00e807d00f600fc021808100322bb44bb89e72b1608dc52a8f7b20ca0a344f6401980864b8200bc03f0086249401a807d0032006c03f80171436272c1ea823d074e2904191856115d208240a490008ac300d44f78041008a1a7454d8af30f3e08dca6990830ac23f7a00bc01712c527861049000802f01fc03e89fb074e005c03f807d074e27844fe4017808200fc00c8017130e079420d81c307f606624fec07f00fa0e9c04085e7216e0e245148ca521b527ee01f8043124a00744e7801d07aa00d44f9807d00f6006c021807f010208f452183a7071241ac83e8209046e2bb434e8af693d30e2485b49e193d227824fbd0a11f0a0a4483449ed84de323a4f5c03504de09b44d049e98082010c19d833d1fb92786020804320da0d047f449d1867e3f8a4a3c3e92f1900764e8801d128e29644f48a22928f00744e8803513ae21fc4ea401d93a2251c01a8045003a276c4eb89d513420c9c3cd83f115aa620c4f0401d93a2251c00e86fd008601144f48a231452269c1f989a32e3a1c641e689f729fe026cc2992d7146e0c846fc8a4093d3327400e49d1806a257c00e89471356274417c89d98e42527a4e8c01d0e4200d44d089a707ea5c124d5c03f008609dc1ed95aa928f26cc4a383f512cd251e4a3801d13562894520982d266926ae568801c928f26ac36a89d113d227644d58947003a1bf49a991fb15a224e451d8a331452445434f91e1076e1864be149e9803a1bf4390803500363a048fd8ad11456612451d49d9803a1c84b828a2e93a300743909705144926ce01a895e9357007401a89ab13b2275c99a8939222a26ca4e3c3e9063d26ae00e89ab193a288a4d5c01d0dfa0fccb8e89ab144a27f42f592d714f926ae4d5801d0e424cd449c9705222a462496b8a409357007456889f6928f007401a8949128e27649008a24928f00744a489ab006a251c4eb89b3996227524a3c01d0dfa1c842888949266a250447d874705ee00fc021920105f2251c6e189a6928f007437e87210a2225244d59335128223ec3a382f905ee00fc021894713520fa41594947803a1bf401f804307e6251c4e883cd056526ae01a895f003a1c8431c92010dfa00fc0218a251cbe4cd44a088fb0e8e0bdc17c89a712b30f6c15942fb8f32256200ec01d136501c61ea87090cd2082417d912f226e2504434807112190bee455893f226d00764d5870905f600d44e3801d13d21aac5008a9b13b626b41ea878f0e525c7c1fa8a2893d30bec01a89db138e0bec4d6801d05f62a4417d89e907aa28024f4c26b0e5226ac17d92f71ac2250494489e9095644bc50049e9a5ee24e488a9201128221a44d5826b0e120a5410489f693a327a44d1407189560a5200ec2fb138e26ac254801d0daa00d44ed89ad15224544524401d80e2006400b801d18e9271e01f804307d224924d5c2fb135626ce17d8a96935700fc0228dfd14c9256630f87e085f70bec4b343b7946e269c70389f685f700d402283b705f627b44ac8bcb0bd6480452e894b0daa200450b9335226e29ecc4189c6930f010401f81e50c2207324acc03505f627b4900894b10024cd49d48ae4923f09bc44586f90e261d643fec04100860f3450989e8868b1a744c68af285f700d43cd82fb0ffa27bc2f589d7006a27bc03e803f0086011403f891f13421b541d389d1226e0f541c4893f068a4fb23fec0350d561a8c4f389eb0e06222c37187110e2627644d0843f10fe47ec4ac89d707da4e7c4e842fb876e48044a58801266a1ff417d888b0e224b5c4fe42fb876e1ff4900894b10024cd401f804505f637f44fe42fba2260bea3fed2011296200499a879b00fa011403f8337226e261c1d387fd14fa620c4e54987a402252c4009335226e222c388871313551ff64a688eb008201141c487b70b5a329430890bc876f00d401f8043076e1ff44c389fb13c2281c56392010bd6252c5268801123e44dc4d949fb80fe01f41d3879b006a00fc022922128ee27ec4f789d1071214bc6fe90bf1f12430c25689d893f71e6c01f8043008a0fd49008ad512960c8c193880113f64cd48898dfd123e26aa3fec3b70f3600d44f68ac30ffa285a4c3c7b1076e00d4351888b0df229442a487d31272445490089d10646261a528c03513c22afc1fa91fa930f00d400d879b127e45849fb94450c42261c4bb8aaf30922bca4c3c03500362aacc248aee92ef1aac3518ae08ffb0fd43fe497187c65e323fec32315a91b5604d92d4876f4b5c17d870b18b61e6c01a83b7079a0f644eb83f530890ede04d879b006a01040219853229a0c844eb8a4d07ea2b5217dc09b008200fc02182fb0bd60edc8a689a9124a29721dbc3e507b226a217dc03f00862f2c4e583e5124900d601a92d705f63a344ad42fb876e0bec3cb879b0f321ff436a8a2b146646dc51d43b792c639044c186d5130e25dc2a49137127e1ff44b38323076e248a3fec97705f61ff44b893f912e21ff44bb93bd1449262e384934d22f525c67208a2f1c821ff417d879b1316492456147fd9c82260c4b382fb0ffa4d4c49c9115196225dc4b8896d275e26ea3fec99112ee00d417d92d30d5639ec4c585490c42)))) (q (q (ReplayFast.packedGroup 6 0x123c1328a7493df5c4431f97c0803b042c0954005895a5b8c40b80b7000a003c00e49eb81de5f924f3c4ad0eb1276e0a9810b0afa2094af546cb9002223419295330d960eca4ebcd452669275600b8193221e5d524e5c05100ae14044cf89cb0c6e015c02884a10a061cbc4c489811352264a4e5c99f00a2015c28086192276272c4b9898511c2489c92787e1131e1c743d697d49397015c02884970a061cd489d89cb133d273e927898e939726244c2898f12f21e5c91049bf8db61b8428149b38bd625ba4d6c05700a61544b6749ab8a4a4d04280962f29cd26a69a991c724c9269e00b82812d81268688d85270e22125c39786750ce61dcc7949669086e13fc2818dfd2b4e433cafe82df150e1854a3e4991802e446c13285270e5e125c92b84ff303a03dc241917d0ed61dfc3b98d590bae4b042d2498783da37324c1c4fd2ec925f6162824b10c50d7e04d835e92ef163c9ec4971a52247b24b6c96d194a2ee42d78ba292db2e345c485b71729259e0b58149029a1674a91496389fa5ac24afc01722c5256e00b8d7a92af15f495b494781ee4da424b962a923f1d4c38d4825904a22c4067800f08b5111621284710889246612f83512b1e5412448c477007a03bc0b08806900b05cc24387c90bcd1ff607380ef1f2916f602785bd0b5e4f5a3dcc01703ce49d205cc29101711d66073965c828b09341b883952c06051235fcdef0e0e0a1c1d48dc7115624fcac4467b97762d5c1f88b6a8abb05a4974449d82b20502057c27f01b202ba217c2b3057207d4113438f802e14d49cb40d3802e09940474081802e583a03fc42f2cd101f600b80532579011607280d280870db4b024041a69a5d7a01fc02b093a44f4ae584dc806b026c204835906ba09740fb8224803b00f4256847726ed005e00b809b003a0c8472e401d92ce01f403f801d1cae020401a83d3071d00d61c780350102005402083cd135a005c04d98530eee00fc021894708121fc436d86eb057500d60408041070a01f40228703003a00d457f89ef148209bc1f7875907a6272c4a393fb081249a4579438f8102011497b893922b20e3c49f88eb00820e14b8b438f80fa00d44f78db71481020604093a90089020603f8a2300fa29843ca8041070a01143818669128224fc94488eb124619ec3dc855d1491010600b804100864b3a022c07f006a02044eb8045002e29549e089a9008653fc38788f514b9020600b8041007e010c0228081071e4f041f28359124a0e74b97438f9366005c0218045071e1afca7f89bf07a6201451b46bf8d7e26fc4d387fd139600544d6488b9b6e496c88f47fd934e0c9c03f80350ffa1a7c44846bf871e0f4c4d986bf122e1b544458805900a36da445ca370e1e28f236ac72305f21d1235fc8010fa90e3e00b8043008a1be4a7f8e7a80ff1b5400b407da5ae005a03dc2f92e59005e4b18017003a0e3c57d807b14c65a9400e8035071e27cc03d8a6312c624e48ac92c9288501ee00e8017071e2bec37e8963006a27cc391807d00f62b7403f89cf13562a0499a85112d5d01fe00e86fd006a27cc39191d5226d01f600e803513e60bdc17c8971139d01ee00e838f006a27cc4b1807d00f600fc022807f01021afc5408525092e26ac26c89cf0e2a0f5413591372e422bb235fc38f003a010401f83dd03ca261c0e18a9f1b1a2b2a1d8c1ad21610e3e01a895f07621afc1c782f705f225c44ad46bf8762258c01a895f0dfa259c1db896c8ac31bf41dbc3ef2e390ec600b8990871f005c4c88963071e0ec44d986fd07da5c743d1873907f64c7c3f798151446292c30c8a4d06461e842a591610fa50ec637e838f12c600d41d883b707f627544eb801513b50ede37e83ed2e3a1c8c1fd8a2307121e5448c43b187da00d44f7971d07f629821c7c38f0f46020400b807f0f521b021c7c7390fe61864c28965b068a258c00b899112ce25f44c193190646152c4ab43458f461fc200dc7a32645005e00d888b0e26258c00b83cd006a0f741a289a1134e4b1c4d48323123d0d1601a86a311161c4c38886ab068a29244ed8a93152229944f58560868b0d1497983ed11161c4c38886f90d560e3c4f58dbe871f29547038a46868b007401a89f31486298c19192c9123d006e00b83dd0036258c00b83cd003a01f403f83a7071e0d1451b8a411486288c34e9865064a28a451d8a2b0cd64cda1a2c38f06460d141c48ea50f2a007403e80810e1e5fc472b86bf0ece0ec42f38ca5218d0e3e1c783b7068b00d44f78a6115d236dc6638344876f0c8c1c48795076e1afe01a8a911492276c34e83ef24c62a4a1dbc795006a005475289d7149a1a745b7854929a50e3e00e8a371482290c5118a2f0e1e1a74bf88325145228ec3b385490f222a1c1f6915e803700fc022867900361afc4bb8a29076e0e3a35fc963002e00741f489cf153e007401f80451c0e395200dc9630cf2005c1e6801d006a006c03f80810646279c4f989ef0e5a0e2447e86bf1341279e03f807d074e258c00b83cd13ce2984381826f07de36fa4f3c01d13ce298c38192c92e39279e1c4804312ee4bac3818035258e5c744d449778e5a19e401a801b00fe020435fd7510d7e1ea49c0801989ce4e6a00bc01712c6222c36d803f0086249400c801d0ffa0f544d4958b139d006644587110d5600fc0218925006a) (q (ReplayFast.packedGroup 6 0x43ff42dd83e60b7402a84890d124664b538add2c894eee08595dea76305dc2ef53a1a98a096c935539796ba0e245e5539581125e929c4c02d004e0a125ead33f0ded26864d08bd483f707ec12052d796822dac58896251765433698992d708d942768128379213930ce812836d219930a63ee8c27185230d2613cc330c3a187c6134c33987a186c6195385851a261a69cc79b0f2e1e6469c53838c8240d25eacbd518114dde07b808ea6eb0dc4b3a53738e720d12981cd1726062eea9b7d049218e1904861535f8d1255529aec0f501ee107a9a6c4970e6a140a9a1c3f316454cfe0fe8285004e0cd299bc3ed31652bfe3148afea64b1e5c6bc531980aa096c0474c1986463062984c47d30be115a97fd30925fd4c460cc80290669386e61d8e1b2c4a35fa614c62118514c3e298852b011d4c2e37086db00a2015c28453098b466084235935aa607622c5d35105a9f64412954d2a9072d4bd6043808d063d353e1fa8b2e8d7f33ac61286bf1ae5345e68b8bb10c362e9268bc61f0c3a2e62651c63f0c7a43fa5f0cb3507ea2c6a5eacbd507ea2fd24d0c9a117c131ae6358d8b1a9e0fbc6514c6ba5ea31ac1fa8d16a5eb0fcc1f88c64a5e30fc459952eb87e60fbc5b052e1b0ea2dba96bc02f00620cd296ac55b28f1345604680890bbd2ff666183231a290b9e17384e50ded2f865fe83ef17c126861f983f117a526461f6841c86ef26444d08376a5a70f445ce41e9865a08920f3c1e903ce3b922a0c5410a7e257c3aa841e99230e7464852cf8aa22aba54fc32b153d4b26129956c8adf1e4c48288eb287a1a3c2b787b2a58f08941cc8932a58b0e243ca87b6a57f0fa40e152bd81164f3295cc26104ce0d7a94fc9bf0ead4a461f39140a5175f5457a527b864a511293cc3e931620c5c0ee895b083132b6392872119593146244842d08a5312662483f107ea314293ac26304be0aca936c10d2b0549ae1ad832d047925f64be963aa4c7042cb03524d806e03a491f523580965bc423a9342a3fb056423a857923d947c60ac85cb257212728efc0eb2cb947661e495190f020ccc68346cb87a21b2a367c6cf0d9a62f28ebd65f095a53e28eac113030945f60c98ea8a28719c43c3878494f70f6453d47e78c3a45f43f287e711d2450a8d5c1732cc1465e1f99466a31b106412e835aa2fb25444a1861d28a536263928d88a2ef05944045175a4ae57fcc035163a8ee2e328abc129070a0d7211fc255047d45268a496548143028406543df891a150a110c3df0a7609dc19594330e2e0884bbc5151892e569c07b91b90a054536064943b272d3f6e24c84349fb30dc4af04f61806e00ec01e80391fb63d842678fd8a25f0fec979511194120f44527510f83c2077477250e98dfa47c493250cf8f461f2a7c9cf6b1f2e15e47c950c586662b8285ec0fd063d35266a496e8a1270464b9c508386464fea57fc7870ba21e9c3e586b10d660e94841805715fe2b1a841c7a70ba24a9a83ec6150cc52bfe57f935e8f731c3c314852f23621ab43dc956115c9232e1ce8c0489671524bdc88cb116e00dc01e8709096541ae4a09352a0cb1524bdc938726a54006434894124053f960ab836d27bd3f7e08981829cdb0dc4bdf401181d2092c73680109f0358041a0885d105e00727bdc33d2a2d005e00b970c9e2f005c93d4f0d802e5ada77bc0172b0d295e00b8a569de7005ca464ab3802e2aca772c0172b35367600b8d9c9dc7005c9924ee1802e4b12754c0172ea93a9600b93ba95cf005c5734a19802e28625eec01717b9341e00b8d06922b005c48a4e8d802e5dc273dc017307d397e00b924c9cbb005cbf14e57802e5eba72ac0172ecd14d600b85349c83005cba04e27802e5ca270bc017253d37ee00b97349bf3005c9454def802e49aa6e6c0172d7509e600b82789b87005cb634dbf802e49e26c6c01724d935ee00b93889ac3005c8884d45802e48d26a0c0172b39346600b953699ab005ca9d4cc7802e5352650c0172939323e00b942698eb005c9fa4c5b802e4c3a629c017267d2bfe00b935c95f7005c9884af7802e4c22579c01726152bbe00b92f495db005c9784a5b802e296a53ac01714e92ba600b915695cb005c93a4ae1802e47f256ec01723bd2b2e00b91d88d77005c35d4ac7802e45f2019c0170065023e00b808e95873e34146906e957f5c64a45892a955f1f34c314aab802e1df4199833104ee341a54fc3e106b52a6e3bf87750ef61db46a04a9782ae04fa549c7a7232d2a46314976e86f7125c1bd49eb809e27aa4bec37912f92a06073953894fb013cb724a7b865650ba53bc3d11b7d29c63c193848b4300ec2d04a6b991a3282532c61d26e5288e3798a22934f02ac4d34a638fa2424a530c04919a9219e136886691731c1445c4a5d8c3e4e8252ac09b22ed00760a9801c94a30434b0344a388e259b2057c4a3015d293616d8c529497154cc124a498c6643a2489c3fd1225291e04d93ca9487026c9d84a41813654f21adc09b06b50d8604d836086bb026c1ae4a3d8096409251dc631283928de04d94c694670c5c517c3db2e6528ae04d936e86f71cbc1bd4a298e2a37ea512c797316d288e371937494371cbcb5a4a17aba64632509c7ad1a31281e04d917494030facbbb49fd8f9e4312056c6ed015927ee30e9394922709cc48949f3802e) (ReplayFast.packedGroup 6 0x3f43f6801f198e4efab72d6cf2e2218cc30b96e5038d5c5e1e98b6eae23123c9d853bf81fa4a44b7f93bf00ee015c26b55cf81fa573ab86d4a51f315c161fe831eadff03f406956cfad9e5bc29a4c4f526915bc631685dcab333ffc7eb90492082566481d40d182aa3e640688fc6ad9f18b4b6796e582e65b8e24785deada3094c92056cf8c5a134430b8d150e7e4574b6396c50f464f7439c87cd080e51841f383e9038a028438d9497137e1e1c34f848121995b1e2458542ad8b1cfc339867129d15b067d180d11edd5aee07b80d2ad6f4124813947b208240ec4c38fd6ad6b416480f903521223f6486156af9e7a440ab52c6a9011d5a86309936a815b56e4056569b8942125c30b550989a6542424b8487142e10a427f5685813e032ab40c5fd0c2d07ee8b881fb06bd406e025901a89ab1b7437684d4aceb1b7437684dc83d30d740f4835895971e043bf8acaa78b370c1ae446d8e724f1423642a9811a0aa2b36c0870106178ab34c48f0d820aa604485e285330aa414c54fd82f20e9aa7bc08d29ed28f628b8a3c9e6f3cdcbfb53db8dba1bbc15d53b385360aac37b4fcd8dc24f6a7e5c6db31411cee7e68fca855f53f439d93b2853b0abc14e565387a22c1ab01c3d1180d57ae5a48b73079e2c5a8d1d4912346590aabac6fd2aea32aaa06c1612ca53e0e01496029ec700e401e80371ec53dd67c18f749ff713bc7ad4fd384a657aa7e5cffb1f96055c7e9446d88da50327fcc04d00963fe27c1c0ed1f053dd67c180f101d23dd251ec0ef0c7e28f4920566180565dfaafec501090257f2108c33f0421591e24b8502a0ff0db41bc907eac8b2c4c5a18b2b16b22db438083b6ac5f0db4af053bfaef653ec9df560f850a580e0168198a9bf537c2825601812e3f9281ec253049640f2565c12715953cc6077804b02aa5a5479855fd8e721414280849f08d9574e01e80ef2ba5401602590049f6b03b47da40e381c63ed2af8d69d2bbd3f360ad8fccabdf0554c5481d0abd70db493640e381e2038aae7c2652a714a5608d92952ca90346049811b01a2212c17c95ceabb300ac23655d388ee55b2a8ac33d2a2957460c78032ab330cfc7365005809e0134802529180aa095c0475105a5221ddc8ed4f6dacaa520c7b640ad815a14123b0d4c52b321d82651cca32209572e0ae815f218d56fe07580df1f8556ae01c95d09cdf4f5c737559d81d603bc7bb559b8dca1fc2accc32d06c1563e6e896e8ab130a94bee548181de52027fdc15d02b6054c7fd4f959f2a5e6c7e15587ac1202d40498fbea6ef01449bb5583a05a3e144f390a6aac7591c0655043a52652a27d4cfb7294a3e127c1cfa901ce03bc7c14fa99ee603ac8214f5baac63e9c06f8f729eaf3d6c7d480eb01ca3d5a7d4cf7501be3ea27adc0e701de03847ad557fa626140a7e6c16102aa3f32a42c05101e6023aa40c0e11f853ed6a4294811f693c660ad8f1903a13d0e2428f42aac7039c0708f5883c7077c0f1808eaac31bf4b8d553d9a721fa27a1c0ff1e85181e3038542aa77035c0834771884205dc3b8551582ba54541cb40e381c63ea2a9cc6c127aa023a4bec15512f94aae07180e91ead4776c188848a31b042c0a151799b8600cc0f983609fcb5a840674f43ac8e5a6a098c15b02613cf607f8542912320ac4484f278b36053a790c1131fc93c7652081489e171c448bc400982b6590cc06882f001222a42204e9582b64a82231c4632a7139ae41a977d0bbd118e2318e6b1ea939fe0bb96609cd71f3c31c87cd26051dc60f0808e8de70e648c6446388c60fb437886e709fe11649d1840b080e103437987cf1eaa18748ee8baa8de71f343be86f30dbe1f447a88f15036606dc1ae8f1c88c71bc4373850501ea13fc231877b0ee24aac79e8e6b1eaa18ec73f8e950b4a05dc0478f271cfe1f3437986e71e164bac978830d04b60bb278ec2b9255d3c2e3e68b609cff1f343e88b749cd71bc437384ff27463cf47aa856d0f9e1f4431d861d17562da474a8f0b1cfe47dc790894b03661b2cbfe8e6a9e171f3c3e88b6907e22d5274ac5931e3a3d0c2ae81b91d2a0eb478555399e7a3ae431f8f54aa6f11dcb4251d788ee10948eb55138dba1bb426c550dae26209c25154ff8ffe4a4cb2a434d81360d343c254fb85465deaa7cd0810496427aa6ac1f3234d534e19e83d6a98f537406554b1a9ca11122cbc597153552760b0957ea91b05b4771548b84a25a02a3ec64d098e4af2a33c257047928868b1861d25ca61245938b8b16aa28845d55453866629c2a22cb4f07ea2c82a1dc33d1cd9328639a87d1078632843bb97d495670f141e38ab30eee1bacbea4ab3a446453c55950c587f24e6453195b1218923f619283cf10ce630c47e4013a56a158c005801323ad4c5e8818f99095a43ca561c25104a641a2002c477000927de4fb931715854dd67f48f9d1fa23f3c7f0815726e950be36798368d9b1b344085427890a150aa0ec39d0835451607e9144a83317448f54add95ba473aa00c1750206256a9fec6710e2e1bda8d9d4372366480a9fac3e918210d2e04d834aa2ab09b41e99154a7db4ff49004f1780a23c5a108c01d105e206442e821304220194bae53df83ea088a60fc11308f6307c8f8cca523e14f5e0af816302ca3f4a9e6c0392bdd4f2e34496c52c794f0602594f3019e))) (q (ReplayFast.packedGroup 6 0x432c83c828d042102962eb87c3014a3d448ce40a5814a1f2420f81e10baa175c98c87c90f6215b40a240a587ce101c20180a50f4e15b47a8906121561f0ca9790931fce212441a8ff31252408a555c78115554f2e07081d2800b03ac00249ef81de27ba01fc0bf007d3f4e2398fd295cf0fac5734e6f82b639ba978c7512b114b661f792f08dab1c0436a4f379e6e5f428c6c1532319367613093ca841b092410644998932625a51dca3b1b39292e24f8a4a99cf1cc46734dfb87d637ea6c6c7171b1928ae3c88a2a9fa703acb484e5f8e3e515a48ac7ad1229395e3e78e5e9bdf026c72b41a98dea37ba052cf4f0bae17543d8873f2276029402981a901f213c478b96c712be0f9c1ee91ad25b212a47a890b121963fcc81c964502ba06d47cc80e92cba205c442948b04c241e20d4c0a50b26163cb62952e814b44ec3d385d70baa1cfc1f383dd0352014407c84f11e2e13bc27596c712be16ac3b6877b0aaa424c05282612c8a101c7e9564581f2107c0e284cb05cd051681190cb02ae05120d4c56d01a303440d881b52cd103467e3902301a241840d4949b20710ee61dc841ea92326144bc898f0f2e4e4266accd500465d4a4e8d0692c8a274484f4ff18bae467279ccff11e72430c8398007292142ae07680ef2155406e027901aad8b1b9c3788508ad8314a404756b7b1361f62a55c26103fd523e946875886bf5db4ae085530b550d2e3d3834b06be1e0ca558dc294d72ee4535948eacd33e647f98fc72cd2408a0a2d0cb2046051484d5669a29224a2068cf5b20c203448585645a0165ff47f1550986da57ba7f3d49103a205847f354ef906a2124a4851d5812e4752803c36d06d6401aa73d4d729ce1b7ca84547d84a6503273fd6c11cfe0742a2dcfad294a3dda7e9cff3219642c481190ed20723f4c83c545181d6516aa04c6f503fe2b82614d70d1f8d309e6148c27188947468e691d119090c2633a86730dda1b94a04430586120c140474f7185160a3c7b85375877e10029b5c25d26214c4e5a58b03166e296458d531183d208aa955c0f926d147be1ce8420a32b04347fb508b842e1a327fdc0e501e23eda7d3c3fb07b64f4a561c0e7016d00d639f8ac3006a4e6cb344fa1a9fa107a173c2e7014d1fd607480eb215910b63f987f50eee51421a5c34b085a53427b9c251049a419a7add2ab1eb50106249804081a303448114f6d82b605547e74f6382b605847f44ac3a37a00d601a81730c5a5b8a060c6150bb900d631685dd0c5a00d424580c10fdb05e42ef40c1818200d43f6819d0e7e122c39c81a901fe1f348b384211a2a3d8a3f6c0c1006a122c3d187cd0e7e177c39c86332b7a562c7d0947d0f864daa301cf6b06e23dfa224c0e101ce3d72218cb1316022c0c5838b050df60eda01ac0c10e7e123c3e480351a2a45749d884310352459c224443181821f3439f848f0bbe56f49d880350f923db43f681a90862108430193b288631fb43d187c30f9a048c04f848f033247bc1df84312bfe51e498984330a0500d63e187c9091e1e8c06087cd0e7e4ec42ef95bd02463db43f683fb1ee651e47d085fd035a185c561936b2622108438c80349f431cfc06087a30f921f0c24793b10bbe56f47b683fb0f9a048c7b9947903fa459c9ca84210c660f9c9884f738c025d627b6d1670f92106c20f8cc787d24e52218c7a30f861f3409191ef077e51e4218855a95871f0c338869f02460294b30936b280626fa0fec3e90399030631680c081c741247ff83712081030666387cd0e7e17749ff8d1522ba038c245963f0bbe4ec42688739092e05e40b98ac322ce562c7b18421018202fc56581fd29dd3d8ea83831f053653ba060c0c115963d8a561c5dd0f46038c9ee848b0bbe05cc0bc815109de331c24b8739276258fc68a93ff09521f3457981c3038a131c37b9167257e0f9c2028ffb27be2b0c7acc1f904792b0e56196b72e3e5b0473fc84910964a4c5f794830eb23d72561cac31ee652947d34ac383a22124425929317de3db47d087591eb1038e2ee87a322ba34549ff8cc70f9a1cfc8b38ac32bfe125c064831f2d8a038c0bc87c7073a257c7719093090e39fc84581c1083a1fb4281508ba116071c20187f09cff102c0db908b0fe1038e39f85dd22ce457468a8ac3198e032418f9461092e57fc9ec87a30f9a39fc20f84210fda06ec0e083e70a0612043e1917f219a1a7c11580e32c8a5c7c9ba90cb0cd2001c83c4e7f892e457468a81771cfe06dc771908b0a053d8e38c829f0ded2b0e2ee91670f46457468a8cc70f9a1cfc9ee84971ec65b1456187c708160e74201909303853d8e206831f0e324afc8d584d89587177468a93d92e22331cb908421037e0fa41f396c50f464f741f684970e7251848b3915d0f9a123c3e18ac309f2036c053802927024652561c73b1eea140c02c94af22fe43347b196b50d3e40f411592d70a2e2b0c92054f983a206243ac52d582a6057480741fd850a00c401681fd25a92b0e56194f8a07b414c7bb9045204e40f4a9b572189a646ac0e24af38ed61e043bf8af29ff73fec955c0ed25555c7e39d81d12b315c6ea7e841aade31c6415c56e582aa05848074fb58db65f2a071cfb501c55b3e1bc837121754efe80a900906d6403a663d6f12d9e1cfcb7286530c9617642ed81c90f921f0c210841b2dfe) (q (ReplayFast.packedGroup 6 0x24eebf68d5c90ef36e491291591a5e34823fbcd5f198a300c7038d82895f03441a186e7095d1f7e6b38ccb1812381c6c946e78a1e44ea257c50b07ba0fa41f383cd0d561afc3738c17187a2c4c3848493095e4bda373c3e907ce0f7435f83cd2406250445b86e70fb32e1c7038bc28dcf336c67e8d0b087e5afa1a1c50b07ba0fa41f385d50f6202941e685ad0a865b2479e80dd0a1e44ec2c58c150dce0d0c70a8d031bd231046de8325226e262c727893f0fbe1cee7a68d788687067c8588f9920c21f6467d8c3b051a24fc43f887706851b9e6bf819f1b0d162e0528bcc81a3446c068419f9276187432141459b0e310443f8d4a81a30fa41f385d70f86162c068935f2aaa1c5424b8cd481a3162c3e485d70baa05140cf81e1036a06c498c80d0828b162c3e483dd07d20f9c2eb80a5079a107c1f686e7028a1acc34f8bc522760fb4294924315322b5c5628afd0e4a4872373c7c31a7e0fb405283cd028b44ec0a2458b8f921f0c1ee83e907ce175c2ea80a5079a131c26081b90c26107c1f681450d665d4c01196c0828b05142c58c470fb224e488a87e71c3633ea2c5cd111c5e3654b128c4a828b361c6818c412c4a3882052c0a5028a1cfc20797028a2b5a64a5694a886bf0144b5d434b88ca00ca178c36d1fd105160a283e90e7e029452691f5263e0bdc1e683bb2ac105160a282f1014a104c20283dd081e15b4287834b0b1e440c83090cb21da408c07795088697143c89d931f079a14042c99471220642ac5dd8b8d174e2dac28a906120462e74b0e89ba828b0fa4052873f05e2125c1a5939525ea104c207856d0bce1ec4373858f0b1626fc2818e3106be03f40e0929102890d7e25494d728b606fcb72835e8dcf0fa4052873f05e2125c1a592f5272a179c3d384a908260f9c207856d0a02141402b85930db61b9c71887f7222e424cb7f873b06bd10c62a8985c86bf3d5c1af84309c631ba436d98289b531bf490f4a3d8aa2126cc2e475d85aa0b8437b46c18dfa474c3a342f1814a4c7c20282f7079a0fa4178850b0b5a186437e87d91282250c47d88030e8e190c3908bba85e31cfc24581050eba293494882570bae4e5417886c08ebb4c7c28582f723ea1bf43ec894111f61d1c1ddc7210e3e2f2206ad2d907ea2c7a052c0a5035a1cfc05280d50ce656f4247955f263219c4372956b1b5206fc0e08efd1db23b2c74c8e752ad2261a06ac0a503720352164d301058a0b247d940d5814a06b405281c1014a4e1406a96fd02f2123c3ae95f307751d7606a875c93a3025c4f745ab81f25b1a28bd28f27750d7e1af81d089f718fc0e943bb89521cec2b683bb208a3ddc074843087770eec8058f85205a039c9a843bb81da13ec1dd81d089f703b47e78ff71ed6523cb2e43bb909220d4494814128ae044c7af435f9092212c41a8bef06be5a64a2b8f9e86bf3d9c4948f6a81ab02940d680d484232b84bcf40d581aa4e1405240d581aa123c2eb835f0422014cb60421181aa0d7c39f848f014a06b40df94f10952175c78b87c904210d7e05280d50e7e123ca7881bf035a1f0c3e4826104b60d7c7f88edb1d3639dc77f8ecd2502261a1afc73f01aa029424794f1037e06b426384a90f921cec73f80850f921e9c27784f109d616ac3bd82e7083d035606a848f0e7e0d7c35e83bb0b1e507a1ddc35f01aa1cfc24786bd283e0eec2c5934c88633f5c7bb90271fce3ffa1ddc48f0bae0144047873f0d7a02940e081bf0f9215b498f91f52a760eec4e883e707d20f7421843bba3320fac1b1435f81aa02940e0808506be163c2c98501092e13fc26f873d268a59aa1afc0a504b61f2413081bf2b32096c1af858b200a02940df87c904c207047ba81ad2d6a1cec7b0824701aa0f9c1f483dd083e49041f6851725ad0d7e05281c11eea096c0d687c92d6a06fc39d82611ec203543d3835f07763fe481e43bb814a07043d380d506be06fc3e482611eea096c0d696b50e763d8412384970fee1c641f383dd083e0fb451e92d686975ba42c58e3081ab1acc3e485d7091e02940df81c1035a035478b84a90a52023c02982118e7639fa06ac0a503821c5434f86b30cf212a43e1849709b21a2422580d50b1e164c27f86e71fe1035605281ad038206fc3e4873b1cfe03547eb90491eee40eca3d82111ffd035605281c10bae123c028808f2a7603541a5848f0bae014404780d5014a0704a9d8f75035a06fc3e187c90f4e15b479c84fb0b0a0eec7238e9b1cee40e474343bba63e260c3c283bb0802107a27dc7a709fe16ac375878318b6090c0ff434b80a202940e08f75035a06fc3e187c9091e15b42c5858709f60d2c74d8463256e3a1a1a5c7a70f0a0d2c50b83bb07d21df273fcf5b1f5239fca2d4827acaa3eda412c929104a20ea287c50f0c2d033e41380cea91f2fbc42594a2a917133cb3154579092212c41a8bef296605029c2d1390c2d4d460aa81132be140e6be289290a22523a7f3c929251a59725eac1132bbd0d0ea3e8342886310c417c8b1d166621fc58f477d8efa2f52052cf4f014903468588f991fe640e483c90cb270a426a052c0a5091e59e439f80a51fce123c2b696fd011205e40b686c1083e0344aff82e923e942aea388b7c9fcf1cfc05283dd07d20f9cb7e9351011205cc0bc816d0cf2071489d8f830446408c8588f991fe6) (ReplayFast.packedGroup 6 0x4ac26b6ccc507a62fb222ac45708aa0234b0f4c1da8ee35b41e98c1c9b072dac1e88b409ab70c946ad4d7f867a3c626bec2a326d535d619e8bf8800753cc9e087ff1046000ca3f4d6f800249026b3c0e11ac70cf46094d5fa212408c2bc90fa9abb03bcaf04cc38ea60c5c6614d4b822652fa69fc52d0a66466a670d3950271022666980890c6d20962bc8824997b05540e84c49adba50e2623c3170e26249415c927504ea089a51ec60b17990226044946c8ebb0f445ba460b96ba0fc45b8460187a62dd2265cc471799064651e8bcc8113182c0c88089228e071c0e48559018a132c0b881390732148c04744cba28e15640e480bf0aae00cc26580c5038e126c6c287cf0842106c3ae92f5272a338409c44c3a956135a044c1910c161f3c62481050112098c66984ed0a46466c0e695c901925374300827b228902266698cbd039a3124082818d0322182c27684e70a46130c0188ce11a7e106c040808908a6620c9ca82d909ad34fe24d87cf0e2a363437b813904f64e52670c32d026e0d6c12e808e89870644624849b1af61f3c30084c319c1342ea7988489a072ccc9758b7499c3106c3ae8400988f311c5e54cbd9892064430587cf2b92180466980c909da537413d96ca989306442948523189207340c68d030841312666981910c1657246bd87cf09da1804a6e827b2b41064630581910392308e2468f3c95d303847f241918c164af40c880810839214617c8c888c0312847208d450c0221422b5cbe1189232f2177cb890ad62e8a0c8c19115d20734305818d05de4af4040842123de54144fb8c2322112ba607f968485df4af467081391e7a07320c8c19109de334a0c8c191031a182c25087cf1a7e0c1c39e82730dee0bbc37c8d0b19a618046868a01039a45e45748f3c9a171cf4183827305de12843e783ed257a063409c8d0b2b923cf423f915b0c32180421a8d450476352cc1d8b969a97470c69c87e49a7f35ec2004d0b860e09cc15993fd30cd182e6bd860a99f725b4884427d84fa0fe49394c598f1e16ec62c4ae9890a11fc21a460ba8da149c305946c828b1c2c0a2460b99f6072407f87cf09421cbc305855915d202843a98d0b08412ba639784a10e262ba2698c52d0a66257c67f4cfb99f651b2697c23b05dd34461ea965299f733ec0c694891a1714b42998af71a0705c48cd8399027133fe3aa842099fb030c0834cfb8f9e1284b958401316133de67b8b3707aa2c1a67bc3d107a62c0a670c087011604e457b47df87421f7a66acce119aa18f431f90fc99c3416c82f863b20ad14f629e8537011d33568808641220d334e83091090c7a4432668c7cf2455332e0709600998703fc0504cb99aea362a623cb710bd62d72620cbcf16ea2d8400a8b96987f1c4c8ff4c3d96462c7400a8b1e8dd31b8437487568dcf1cbc29386e722352f9e19f828d17cd30ee7948437019259d261ac61d0a9250ba610c72d2e9d300e07f94c698031c2c1368d5a97f72d045b58c8116212bf67cf82c720112b3e239847721e12a663978508951f05ccc114a73951e2b3c21f8a7294ef60f45c646e7ad66140a068c5d50bae03443738a770dce02945db4a7793122b9252fc05100ae1402373c3dd0dcd267e66883b304da2c02373d31f0dcd257639796468dcf1b9c06885d70baa267c18b8ae5062225bc4ae8a5912c1267e37380d10bae17544cf8ae48dcf0f3405285d50bae034452f862f079a02942ea85d701a21b9c52f4a3d96e20fcc59746e7947a1b9a52fca5f1326314a52fcbcd0fae24e488a8b71175a2cbc1f987e6939743bc827863f21cd26c619186c690ef12dc3ab47f7a44e493a3efc39f011d1d8e71688ec81a34c7c068458b96ca2cec5bb8b230e125c72287c327064a32e2257cd5d180235f47038cc2868744cc8cb419f864e4bf20a2c703162503461ee83e907ce16b406881450d561f2488d8343083e0fb40cf850f095e338460e8d6d2c4a3792257c3dd07d20f9c1e687f70b1612bc9fa458b8e1609b443b8c3714ee33fa287c3dd0d46446c3e4841f07da0f343eb8939222a45648fb8b6f0da218642879470833f0f3435f87df033e305c257cc3716250d0e0dc89cb221d067e385826d1c9e29dc3b18cdb2672342a0a2c0d107ba0fa4052819f0b1605141ee83e9014a0d0c6108d6f10fe34c21a1c0a507ba0f342d687d71286200c1a18b9d0a1e1b9c88190b101e212bc0e78645127718745d644af8ada4184a3895ef0b1e408a1a1c3cd1ac61b9c6bf861d1315067e06883dd07d202942c581450b160f741f483e70baa02941e685ad0fae24e44a1911522b2200cc51819f06862e74257893b07da107c0e781b9036a191430c94e692771f9cbdb8c3a8687297c6bf895f0c3a0d0c3f3419fa2b20784062819f16e112be51f895e86874cdc322419f973a2fec0838b472a960fb43e4935c81a30f741f483e70bae17541e685ad0ada142c0688343095e1a8c28785330dce1aacbfa819f1276338460e8d9b1ada37946f3826d0e4a01c249dc7f712762fb45898c3f186a0c9433492f70f2e35e449f493b8e1609b49018941127e22dc49d8a991c26387c249866b13612a66703843f2d7e33da49dccd31b7236c46dd83250cd24c920cfc19f216243cc49d8a891dc924ee0cf87b10fae250c401864901da24ec5ce947d2bde432c81183a300f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b9e7968f289d4f1dcc3b58ea70f95394679484371e063c1c71e8e511fa63c12753cea71dce069c3334ee79e363b9c7538639073a1bbc3c083c91e8a4f6c8d68e5319ee4a02941cf29007a201cab68bef1d563a24b458e32a5033ca421b8ea31e0638f4af18e8e9dcf3a9c0de86669d3f3a741248e9e9dbb3b2c1248ed89d7b3a8c0b18f089d4f18e475e8ea680273ccc3d88f291e123c1c71e80131ccd3afe95a8e729d7b199c0d587b10c723ca4b188f489d5b3ca47848e672bd23a3a741ce710f623ca401e923f2ada23747568e912559398e7948ebb1dce589c7314e799dba3af41278ebe9ca73a0c73c4049809e01247294f339e5211dc23c8f329ce339c4b0552738f623ca47a08f351ce6004c7214f1b8cce06fc333863903823a9e7948f4908f21ec47948f491e7639d40098e449d233ca421b8ea69cd31ec47948f1b1cd257a474848519e5210dcaca8eed10a23c9291dc26106b53b7675e8edc9cf33ab40ac8e789d8f3b4c1248ec69d77093c1258eba9a931cf46a4523380f201cc2a1522b8bba00fa8eac6e50dba47528ffc07900ee35628ead5e70ead141ea8d94e50a0d474e38884f589ea1cbc27796b30ead472e873864121d5327e3a58c9e8a7b0c6c29e51c3a77e0db483b519786da408a8bcc15702c23ffa8b8c5dd02f62b9243bc71110ee1bda8a3c59d2b69451618e86ac83f307e43524ffd82c23ff28a0c101063d44c65af85b716a53ff60ab81651ff9447688e87950f362f3a88ecb5f0f1e2d82883c72f0dee138c3ab4ca3994640da880d0892d9e405287ec08b011a0e9a878d397168d3cb623884791e592146428934316c9437633987cf094251a2869c0a5006943266fe849723721b9a85ad4f729f942ae5838b19160a17ac58b4e058566381415c50998f56566c557508ba7be472c115507f970e2e145b185eb169d3b8e61e8c4107ea0fcc5a645a59dc616927f7c039007a3fba83bc3792101417e563892ea0b711246e78f768d4b1a9411e50578dc64b0a828c63b215d1a9635282448d331a64122500d90721272803d07f200e4032823c5a5208e1e0c6474d578f1e1e6c6ab42b18f06169a14fc29f05621bda825c555024f0ccc09350478ece1db42d24d578f2e355a81ecf291ce63a5caf48f40a073164496d500588f611dc8284e6f9cde4f5c8025017adaa537a802d0471fab05740b08fd49f5311ec28d92831f513fe62eb85d5011d2fb65f98bed0c3a2faa7f8c6a72d493f9e1aa83c89fcb2b1c2d34fa988f6172a217c719085d1c1e23f96c8852b0824383829483e323a40f84f7585f21b027b0c54b0c3645827afc5b725893d6e3c792489e73149c98648db88e6236a428cdf710a23092795cae5083134f63cc8d3c9e330f6cc574d3d8f3634f277fc7291ced3a6e3908e769bc337842f58d2c9cff055409f4e778f3218849a74d2f84f634ba720c09b1c81393e80b93089c831f7c3e54e3187ca2bbc8f74d3d8f1e34f2717c50b2ae90c2e21f87310e260c2c3ab850b2ab138b63c797b49bff151cc3e4dd79bfe375a710ce212895233ec6d88cf0da915beb8583670add3886795970a9c3f233c3a14e1b8eee1f2a709c7070412446c17b92cb1b8d37ee3f48def929a252cc1a8d789bd7436c808857521c137a6aab86bd158e12342804de78f4248ca6f2c73106165d3a1a1c3f3068644c26ecc039278629426e7c44901be3eb26dec15325de52ea6ddcb6907a22cfa6cdcf29086e544a6c9d31106a608aa67ac25f044533a63c08ec306c102ae055960e99bb33742dd85af19e9337666e85b719d130f661e8b3094ef29dc6c94ca3a706409a53bcca314ed364e651905c8d5b1abc356808e9b1b07d4aa04d83890a5d8a661c095012e3d723a9c4e50ea61d34b594cb98e5e1a8cabf4c478d56311a613c4892631307686f92dd21612ff616f840097f70c44b7043df820a1d541ef47bf8f8a1efc3c24a77a0c618ec82c49fd82be04aa423d4fb054600a4b7c471b8e9a330a304d1d5108e520a044c0fd2766028201fcf4f007e35ec04489fc872709dc9f142198622255201fc0891b7600fc30489fc831b22ccb09403f831a05f4044803f04320cdc53b8cb9184e09b438d8c8d28ee0e741e99203209642d449c81d522b2213488e8885072529de6dd90e1011200fc10c83371b7630743d8839d20be441c86481d502c621344428397049a094484c907722e21a7c8cc49fd971a2eec5cd8d27174d1c6e6e78deb0c423762269c57308ea172a01fc18d011259847c1821909a6032438c8279039a00fc08b803289a759849819785174e2df45c688e7176508660c693031b7602246c190dc831b36ecb9f80891b1a063453b9163073a1284302878322820d6ca6884a10c0a1e0c1ad82611c82068c09b821903ea27f438d84d3091a5b024fec4a113fa48ec39a84012aae364a53bc08917f606366dd808922c629dc1ce818d1bde37ea53bc0891b761284302876d1c8209d46cd8d8317fa58b453b90d29b37085c6cd890f2f0d2ff606498832c420732287c50f17f936ee31b8d8d1af6022433d8bbb176e36e65688b5697f719ec5fd4db18f961e1caa94d8d9b6235ec044867b1b1a2fea6d8c08922c61cbc69897509b371c5c8454d93863e105a6c6cd8d283a29aa6c6ca6b1b0f100418891ee9b0b2dac5dd8b1114b22ca26b6cd6d07aa) (q (ReplayFast.packedGroup 6 0x2cc72992831d3e04ec7948437250602e40ed8e35109609245f78e371d16279c76941a59e663ca421b8f031d7a02e2088c0bf02223bdc0e180170c72004c37286710ce61ae4aeb8bfb2ea2120c6748cf71ca104960098eb4822302fc31c80172a86103c7388f3300263ca4338867330061ae4241873f2d7201240888eab1c663a4474f800482233ca421b813b017238d4a4e8e3a817f18540e081bd035619c43398677002e382c0889497017e106c48e8e4d04b102fe31c94970ce219dc7058e711e6659447268f29007a3adc76e80be822319c400986e50ce65d4435c40bf827655b205cc0b91d3e076c42788b30a423b1a05ccf29007a01bcab688c30a423aaa00bc0130dca19c436e86730eae1ae2009c0bf0026005c0cd8111036a02e432d80530166015c02884d511463a5c0928e58802f044405c80bf036a004c32d801700ae014c26a88af2eea3c3c7428e731056498c77c40b9836a02e408840bf802604440d986e50dde1e0433881a5017e06840db83c912de0c041ae912d1cca38e4730930513f226944e9832706510c060d297750369069605f81b50dde1e0400981a107920694088896f036e366c0d98f29086e0c041ae97571cca39844ff89a507a63c0a0dac11100ee004c79484370dde1e043388677061210f4b3a8c3b036a067411283c9140e33dc787443d80a6015cbd997df154d0c2608880571dce014c059807700263ca437787810ce21b7433b81b9034206cc0db83c9061238e415c822506c233dc7848edf1d82399c73e824f0ac610f2184c0130dba1dac08887732b8e1f2c37284150ead04463bc80170612004c33a81770222040c245808f0cb61b74794843701025c0412d82610c0e06bc0ce8f0f1dd23be476a8ec91ce63a5c14589868ef30c2400981b3002e1e041ae81b71cca3bdc67b8f128ceb5644184c0130222040c52941119e9e005c77b8013022227cc0d24301882a004a0d2c013036e06cc37787810ce21b7433b82b90f920d741148cf7034904463b9876b02221f2a0d2c78106ba39946cd8f29086e3b7c7338ec11c7a3c0c5f38ef082233d3c00984150ee6004c52b86b5002e1b7437286ef03663bdc0db82b9081659443f882ed10a1005e009801702ee0344088865b2f61044600b80d10026123c9d88653061102fe0dc8012802f56442088013834a38e400b80130173014479b4017834a0444009848f2a0e02e405f80171e9d02fe3c0835d06b605cc93f4017834a044471c95070dba004c79484370dda0c04ad384d9002e54b40b680bf03562b2a180c1a52bea1de40888e39002619cc33b86751122175c0b98617280635141804891834a0444009848f15ca541a3bcc1a50222004c24795070bb62b9226acf2927fe15b42518f2e869f19549c2428d89161954a7a41a58172044421040b99e9e06fc05c40d18ba2034205cc0130172195406881a5038206b424586551e5210dc376877f051a13bcc2e8dfd0c2d069632a86710ce63454a7440b98222004c0d281ad0171069637286710dba19ccbab82610eae53a205cc111002602e43398675034a0344a01830180920962146c7730ef2177c9ff816d15e509667948eb71e763b2c73a8e991dfa09444489628834b02e4009848f0bb6192c1af81c11e523adc79d8f531cb6391423b84ad224d02e60888013091e1b9436e87571cf256f405c80d10bbd02e608894ed002619cc33a85d128063b440e080b882231f2400940b99e5200f475b8f3b1cea3a64722815b2a6d004e0099590809301240888ed08027004c0b88f051e9e004c05c81bd1e8a06fc3388673091a38e4133935b2ca231ac77681a51db23aec69f804d1e5200f402980571ca63b9c9208e891c663dc400841a59e5200f47848e8f1d7a38f47608edf1d9e11e4146804d002102e60098f4502e23a9c79484370ce219cc33b86750602069408b9791066e09641a784d52bb6068c539803301223cd47648e431e1e3b5425680b8869f004c0d3830180260c0460895db03920d3c8d68e531e523ac479a8e971c8612b4af14c119e5210dc37686dd060213640098f451d4e573462693db1b963aac74e8e331d4612b41488c109b970c040098f45189a4f6c3778781079257347998ea71e5200f409d839d2ca235b47678ebd1d820134124956c989b06fc0094301802606f47a740139e9e3adc33880131c7204ec18081ab1ce23ca401e86ef0dba19dc0d682b915c63bb41d296511db23aec974804d2bba372c773924086033d3c0098301038638e426480ff0dde0e7477a83a3074a1b7415a848d2ac50c061ce8ef52ca2004c7388ea70ce219cc0e08403081e12349ad873f22363b640268eed1d7631ac794803d0ee61dfc3c0876b0c2e3694b258ee7189a0c02635c13b1d4203a47194a53891a257a009cea71e5210dc799801309aa576c63592731e5219c453987b114a6042475f8f4098d7004c3d8903c80273a9c63580131d665a040d58d9a80270e7479484370dda19c436e81ad035613640098e6514e63c346b64c6b9d4e1ec437286ef0f02398c1ce840f08120f24ae683451cd23ab463583071ad9398e78395bb1e661ec43b995cd04ce56f4aaf91db2ca22b1c77a980f1cc63a0a783c13b1d5603c47504f05873a5e42553cf290ce229a4542843f154d3a9e3b9876b0f963a9c33886dd0ce6123471c91b126b5) (ReplayFast.packedGroup 6 0x488c9cc89550316063c3c186dd06620c341878033074a602c563849f086925c630a86d9172e0f744b88c17a6f226c41d283a3261d26c6b65842092e318649de8cdb1b5e34a460b83d513611b661ee87d10c2a31d4a08832b220a476c4b89413073a47bc0d381370f1a54d41f682f707924bc404082690dd61bd469793790c321b6465692871be24d3c6938daa9be3367c1948df08db318645e686fd1bc22e1c249917b11d22ccc36c8bc89bc3368c6448d351be6124c4854d6b9bc235aa72cd7c51f09394e2a486cf269d32665b18b4f002a2e1236cc66b0e4e1b62643d2fb18f232649a78c86885b0fec216456f969a2dbc2b78b729ca30c5cac64e4d823a4ba49b092849c8b2e1c72f8bc89c87102420783c287730ee421044f595022362009c01309e9327e0098c9e90ef004c43b4e418026432271ec013211538ee00991d29c73004c8834e37802640e214fc013053d022600980889b27004c6c947bf80261efa3a9c0130ea50d36009834c8e37004c38d46e780261b9a71ac013276533460098cd0987f004c61f4c038026300a719c0132a491df6009877c85cf004c173429980260a6270dc0132691373e00996a0853b004c14e4dcb8026431256ec01315b9369600994c69b37004c96742dd80260b72050c01301413636009909292cf004c4b349478026251a4b1c01312c512f600984bc9307004c4c14a638026298a6c3c0132d4d2abe0098aae9b07004cb5944e1802613824f1c01313c535b6009919c9527004c5494ce78026339a683c0131a0d356e00991f29ab3004c7574d2f80265ac2674c0132a41320e0098c8299bb004cb954ca18026484264ac0132d85286e0098a1a9487004c5214c6b802658aa091c01302453136009963286a7004c1a9434980260d2261dc0132b453046009952297f7004ca9544bf802612fa5f6c01328f12f9e00994dc814f004c053411980260462579c013239d1636009858c95a7004c8c846f780261bda3c2c0130f092b2e3d38e4095571c2c3848c16954f0e641cd8e16951b0e641cd930e93631e844d841d783ae2eba539c3892105295e47586fd0e3e5f4ca258c6d2e1650f4125804d0b7e1d0c1b38a5694d72e245ca8b9316a215bc5c84a5781e245da22fc42508bd294e5e5945d1741140e009872f0dc61bd42814a2197322d545d58bad0ade2eba503cb670bd62d4a4ffcb85175e3a4c5d149f987ea2d4a281c4f50a05279e1ec8a4693a74cbc58749c784de09ac58349a587a230da4bed1c7226d25c61ec941c923b2e145ca8c37178124465cb85b317490566389827702b1228e6c3941c912328cc18b83db04ee3f9c210485196aa0fd459347ef9b1254f43948c948fc72d4c1fa8b248a9b153c2a6456fa6a624fc475871f0ade512a3c0c7910d1d1a465d78f5b176108ce11986908eff244458c477996d22c9c5aa965717551a3e38f868e8ee732c45698b6e8ed71e646ff47378e42565c3f1879916a51bbe5a58bcf07122d82376cb7307e22d7a372cbcf170e2e946338b968dbb1dbc70d4677970e2e5c61b8bc28ceb0f446ad421194be08422a0c1e70a8119ce0588dce8ce3037cbeb4049811a0122303c0ed12f916f63898aaa8a431954bd444d582ca3f5225ac7371a5d0e4e1ed8392887b12d46c1438f852e3632194d22711c248c2184ca2126050bfe23985bc856f49e4ba84011806e004212cc16312e106d6ad88ca0834b14a48a841598fa2476209dc159246902fe9638228817318541c740b384a60bfa043c0ed28f9012604389c6802f094493640139e9e004c8ff80b31c72005c0de80488167005c0d980b880931e043b5877f00921dcc00b81a71b4a02cc6cd86168173005c0df80be802f06d405c8017009202cc3b9877f0f021dac71c8d9b034204ea05cc1a50f021bbc36e81b5057219dc3388ae306c2004c33986b9002e012405987730efe1dac8ea81a11b4a02e20dac1b7002d06960dc80178092005c00986e50dda38e4bb495d68277369430b4017802e04ec00986710ce606d435c413b8166012400b80130dda1dfc3c095e729c64ae4130985d038202e637786dd056e1b943b987ef1ea65594ab48bec809302e471c80b9009206cc0dc8ef7082a5ffc20697571cc21e041ae80130ce219cc35c83110ad63c92024c2591dee02e405981a500261b943c086710ce657ec35c95d72b9a1cfcba896b909060c247618049037a0d6c6b6813a8613004c3c0975706ba3984c0241a584b23bdc05c80b300261dcc33886732bf61ae4ae68409150e29aa09dcea30276069212cc1ad0172550c0df80b30612004cafd95cd28ee2a3412c4309881e02e2092c105091636fa05cc0b903660492180c48f2be5049609280be836b579c67f4125837e02e2088c15d1bb102e605980130172123c9f08d58817302e436e80b300261b943c086710ce61ae43ab91d529c60d741308e61017e149c00998050c2e629466e8f48817f004c33986710d72475437286dd19fe1d5a05cc0130dca19c436e86730d721d5c27381c1037231ac00986730ce21ae473886e50dba1d5ca718261048e5cf439f8f29007a3b9c7688eed2ad24aea059c0b31c721b748d88124816702cc00995fb01661b7437280130ce219cca8086b88167079405f8111034e005c00995d70906012433986710dca1ae4ba88ec32d721cfc79986392662))) (q (ReplayFast.packedGroup 6 0x34f464c898b269e0f4c3948bde8fdf152429793790c324eb45b9458b8c324de22a0c031048102fe38487031b65004e18786110c2a004c05f88a30a8262c4200852f1bc915065d886ab171612bc233887f16a9119e6078b13134a2faa05fc30f302e0c3c05f80130c2a19343558de50c320c4435a86a308ce162c2a086190fde2d3c584887f16c51fbe4c887ef0f361e5c6a848a387ce228a3f7c98b13224d3c58987252e2d162e18886a30d6a37942a08b770b16508c3f78b6f17fe32fc4be8d888b17162c3f7cb5110fe2c2a2c5cb6f1ad24dc46c444678d56119a2a0c3ed1c96107ca4b953b12bd119e5cb8b8713222f0a05fc013061e100405f85410cc902fe30a8401316212c43518619017e162c30c862908ce511459087292a7a252c8f291190d9232b2233ccf7131502fe9578aab08ce15244c580bf18f501c63858709181d004e18783dd0c2a14bc3518d410432004c30c86110e5e1aac3148d232ea20fb40388c170fde253c9449261132a347c639898d1b6926564ca926f1a86263470c4995a4de324a038cde31b3234b463f8ddd1bb6306c69c8729046e09ac03891bb1a5e337a05fcd291b92306466d4013932a1524326861907ba0c3c40a86150e5e1aac3148d232ea20fb49de8b21170e34e4394953d129a252c8f29119286e1244369817d1246546419080bf07921b8c82b801308120d6c9438cd706463492638d54106b5265632683dd061e18544ca4c0b872606ac44849958c321cbc31497511a460fb44ca8da31b2e31c468e8d9f181634e42a5823704d630648dd8ccd1a5f0bdc8f74d23883a106c18e83a51dc926565918b970e5254f44a7894b24c247949958d2b131a374a407c26f132915be335880e88cf35cc69a8c8908ce0fbc1379413073a301417b8de088cf34d464483b719d50c3e2b7830f0c222e2c98f801b03ae119c5104d0f88d64e8c95385010dc2020c053456f861e343c2b786d996ba2f2c36c8a6b972600545b846d98c2a0f741fd93d30c322e0c9de8b928adf0c3c98f8d0f061e18546918a6b0ade4cec37e862d2646199436c8cac8adf15bc63a933c8adf1bf431693232ab650b433283ed0db20bbc61e856f2e3a2d24546c015166929ae1878d0f2ab629aa36cc77707ce2a34a9a8c050db20d72691c3dd07f6518493493d302fa1864535937f286d343e00d830e80931e1c0249306995b2d8c5a78b39076e2c8263bc3e91f95162e5b28b510b160fbc591434b87ba0fe492893992b62062c0c7834b28a5127e0c595d0861f0c3c3088bad18ee0c3c3088615093e32b266cc1d7171532b65bd8b69266a25c649c91150d2332c45aa449f98ee1bf4187861107ba127c9a98691175e18643c786650a1625c224fcb5515a2127c4284c77861e305e3088bb089b7349c1ee89bb266a05f449c9251222a447426d86ff96ba480459744dbaa3247341f683c7078a0a0c19980330fc61194a29437f8f2a0dfa187c615061e1bfc26d8b8319b22d3c1f88b6289b7305c2a48cad18ee132c5ae860b0f360c9c729915f0c320f449bc84db168d31de3848c76995b1c245b88c778e420ca430c933526f225042859572982f2d445b29421172528963918f749323124c21f88e72ab2186428593788dff18545c3830f16ea2e5c5b08c41064e152437f861926f2142c26d8b4b07a2447c4a0893f116e4fdcb5f8bc9087e1a7c5e146ff8a920c9c8bd898b11ca0f449fb8b4b28262f2226dc3e7220a47bc09b808089630f9ca0e4339982a1f4a187c3dd0c221854187833909b61bfc5c184b1132218649bc911d0a161bf44b89352932331dc911817d1b511bfe25886ff16ba2f2ca1286190c422e8460b89d7165d1bfe37f83290c324de488e850b266a25c63908941127223ec88a8747239a0bdc4c844b197262ddc249872126f612c44b88619182e36aa4b8c32916ed136ea088d2309b615244b88329275a2f2a26dd4112e8a136c4b887e11296289440093531b41289626d92270fc112c699683291ba90ce630a8b87061e289430a8b9706722f3424983dd172e1bfc9de861926f2142c722933513761eb44a0817d208e22dc99884b0982f488c9cc83f90eee1e0c9b2841a922347d468743398a922f3c4888b4b223a4cd47a38339127d289630a8b87172e4ef44b8c32b07ba18649bc8a8d180a279c1ad86d9826e0974987430f8c2a1b644b88c17144a32b41878d23a88a2e0c66ccad1169d32b6512849f18ee18845bc4c77a88a15246568b5d18ee33643cd83230e5237ea656d4450e42486a512c54907ba124c6d7830f1a9e18649bc8d2316ba2d1c19187091a5e32b41348a251789348e2a48df31c9a2bfc6918b589c9b1e6c1918c9d15fe28345954df397c22b4459a4d4f8a920ca45ae8d4f168d37c61fa934e9b5f127c6d78df10c422d4c5928ba113f22b426f8c54906522d746a7c79b06461b3c6a7934e9b5f2f845a38e9b1679305e4b886110c2a2ddc60b830f1b572c8c4eb8b50982f2ddc9968329172525c64b883dd182e09dc697d41915fe14c42958629195a4bfc4af8e4d0dba0f2260bc971061e0f743148c16861f1e9c1ee9223273225540c587830dba0c341879361074a3f92656c5310a5611ac4af892e92e318545c3849f12e20f7465693790a6214ac4af86dd08424d6457781a7241a05ea656cb9718eb18649de449f87ba) (q (ReplayFast.packedGroup 6 0x4c7c5a9428587f60a145a649c78d56271a4e6c0351389270e672807f0a5e18b4331491d9362199a142c9c3123a1e242048405062e0c7418d86ab050a271ea0281e902e63b9225fca5b095e26c45764285862e1e2448e86ab263a0fec20284090d4645bc18d831d139a0a1499889c6850b0c7448e878908123b943d187cb081a4be41fd840d07fa101418b872d0f9a4c7c906814f0386071c01680272ef60a1425f49cd9ff24f644e3cb0716da2cdc67b89e0923b0fec5b9891d16de1ea44e1831b063a0c5c3968409080a0ff44e384db0d361a74563813703d1271e59b8cf713d124764e18317081210141fe83fb081a2c7c4e3891c93870ff41fd89c2938b12bc33040198e664e6c3e680192e0e09d427186f693872dc437e89c32756245a26dc25709b5270e17b8b1f0dfa5daa4dac48d29e926966468b8c81570c5c9cd87cd1f0602acb8384f3193d265607b80db09f200a49c0478987f625bc204840507fa0fec206899512d64f5403c878907a20f4c4d28a1d139a39448f349a5802a25e23c4c96107a609bc3c4891d8f3e08dc39391bf12391e269ea8a15138a5014728878915e126561fe82f712d625849ea89ed131d26469608e3292ab12bc32f486b8e16480c4358292923b106c21083ed25c5242e02989c291ab612498147efa2c61f8e39c958a8ed31084358895e8937149c388849b0d460ddc37387690c5e46e23c4d31f00691cde3368261035e0aca376c03528091b961f693728dbf1e9c4f146d98e3e558233bc727046e0fb417b82d110de24144c6464591d2200c46a95d50c8a190c6ae92388b17175406885d71e55136ea62926a896344dc1ea8d46894f12c45e6446d8f4e476c2eb8ee488cf48a4200442d8a5e030421691eb0867173c2e98ae4885b14bc21691eb018110b632a80c10c2a192c19c87b9152246c41e68677123a1e3c38786e90b5a2a449d183cd2a06247420f87b307da3152060c4af0c960ce403f84332cda0aa421680c10c220f742c586e508ce1e24253846d15a2136ca22458ba8220fe4b8d446d90a22b42216c42d282e4cf47d394fd063e0ee2233ca53175910ce03f84af0672030430882ef0866310426587891a4e075a219c6110c964e6c01a86d9144102a620d9799084101fe25786550c960ce430880a90fa259b4154858b01820f742338317086653f420d846d034e062c9b483bf0e5e140403f850488db11b40e1869782e65992236c7d12ef60a0c0518c9e88670c5c1ee832b08da069c0b99519078a45142048c7080ff01fc8bf86970866502434e8d9288db599c4f34467acce1082054c339095e192c32a84670dbe59b4620939b2bfa036c01580a908d91b7e99e8c4088cf1844257864b06721f742338ee308021b7c99690ee8dbf1f7419c84671dc612bc30880c105de30f40eb8eff1931119e25783390552184432a8e2b062248bc6f2848f0e1e599c3b88c05083e0f341f686df08ce35aa36fc2ef28ba27fa2c5c31128220fe47d0456f8df25612258c6ed17410ce62c5830f0ba218444aa86fd006a0ce42ed85d90b5a1f8c3f7861507ba1b7c5d88b87174a2e5c599854909261e8439184b116960c8c9ab8bc312fa2bbc58c826b0ade1cda258c6df16660f742588e31073a0cac8f796ab07da2c641ad82f7034e09ac12e973112161cda4bec7c908411fbe3f189550b160c3c2e8803516c11f8e2c5830f0ba218444aa83390bb6176430a83dd094e1e6c9a98ad112720fb41fa9115083a48c46298b270c421f8a253c7210fde129a4aac6110b160c3c32583392836176c2ec85d116ba1b7c30a8b93179a2e843768bad170601c459746ed8c422eb236fcc5312a9129e68e8d2d1d0234aa19cc01b0c2218542c5830f0bb617642e886550b5a1b7c60a86ed06722e1c58c8b9716c22dd45d283d3094e0c9c3d087db26ae24fc451cbc327ee1cde34f8bc886731e2419c8939222a1cdc3f783f116ce349c5b447ef96aa349c5a94789a65a2ddc1948b8a8ddb162c5e6858b16ba0c3c32a85d90bb6184436f8b7110fe2c5236fc3e90dbe2bbcad046df98a63434139895f19fa314c1f48e311a1a1f043e383a3290a0acc15c86df0e2e36341138f83257d162e35184af0c96176c2ec85d10caa2b943e187c90f7a10843748815180a0f7486693208a1f1c4c56944af861e004c297862d26f1119e28784af31d6119a10ccae11a9a00ca038c79b0e5237c2009c071172e18540388b8704320c3c00980711882162c376853f8a7e2a9c4f38c05026e2b922c5c9b516322d2c1ea852f0b16262a376cc7526f108663088071176108462aa823b042101c6009830f0dda26d430a830f043218440388b8b172a517429793790c5234ac63e89d71b2d01c630a830f04320f743e8861100e215243c483ed25f6511420e841b275a26ec18e861902fa199429f871b2fe6070a3c4c549043214bc9bc86190c524eb469e87890e524d3c5c24789990e31e439288e7195e1a7465440718c22214430a861100e214bc9bc8619289e2eba376c30f136a0c3c00986110dda35ac29793790c522e54a2e8dd71ad11bb618780130c2218540eb87ef0dda15243c493ac8fdf15243f78311114614bc8d893790e1e186431493ad193234f47298991064e354a451c5490a5e46c49bc870f0c324eb46b289911b211fbe2a487ef0a5e4de430c8629275a) (ReplayFast.packedGroup 6 0x16b4332849f0e9b06ac816449f81de449442492b7252615e424f90a88e4f520c7db449f89f2127c7db451783aa145c7f146b789d63eda357c1e520891a5e0b18f8501ce074c426929723fa42a4424929309f2209a32ece6b1091181601896e689bf05e432587c92df9001e7f18eeb01ce076c098884b000e460c5f7882b20d2581c00580b70952526222bc1ad08410a7e07780e1215a13bc7db429d82aa056c8058275a6623f8a106c1ab2161028626284852ec6131424284571dde03fc2628485014230fc13a829d20d20a7c8508cdd050e19e434e86af048a41ec10688572526137c921948500a63edc8058f811fc606bc0d19045205a1616070948289bf3bbc07f84c5090a02840ee8eef053a41a414f90a1050e137c7f18f81201605ac67f44df9dde0a7c0b88cfe8143028438796fa89b357fc2728cdd292d04be08594db067e04ba24fcffb290512669af8c271ee5112eadf8f952b7e561a1f1c33d049a56aa03fcd5b07c601fc13b890f042e00c4064844b29a2137a225d2190e9a0f8c13b890f04ba1c643e8918f0a461af205ccf9b1eee18f47cb407fa4320f8c6b080c90e32077c13b87d1294206a456e80b9093e0c1c0c7894728ce00cc22584d909ba12640d381a1287e390c1fd844b0e32137426c84a904ee0a1c3e88081149613b40a89303241a05ec03f8f8b1efa3da47b2943b1f0d01fe03f8c491f5512663c184e90931127e90c81df060e5d6c06483e304ee528405c8add0e321f448a79359081a10243b781c9038604e4b9c808b0dba127c260918f2b5d127e38c84df089600ccb51896314ee458a0efc33303164d6205cc3e30352472413b890f2432097406480b90c2a077c7da81c90896127a2a9c7231c3e636a26bc73523ea1bdc12d8f58873f1e6c6ef438396be08dc598435f8c9612ba15dc7550ccd0aa60c5904a851b18a435a828d0d6e078c2e89816851b1744314890a850b2af45608a891c2236220c0c5890b0e154c2aa85510b0a1dec2ea85d706be17442b684ff0dea125c50b8617220642c487d90f32046406c56780f1094600f445788b517de0604123806f02a6055c7f990cb073e5ce20c0c5d701a21754a428c1d2c123e62055c06703a502a61d68fde812f025c0c140058ac6001203fc07f0952529203fcc3b051900661f683fd080a10243c48285015201fc00c82f7263e02ac01a94050302231c591418185ee1bf40c083d12e3a30320c0c8c7163502ae00d8739263e0c5c5c98ba12fb20f445a384db280a5cec5208ae10c09006603f831701520a1400c931f006a2e4c00a8bca80330a141fe83fb187a09bc05482f707da006450a879f05510066055840d080a0ff48d294c50f520fb41fd8789050a02a403f80192646135c8b1946d121e185a055d39b07fa1ea4399899500fe0a1c3e6869b263e4c8c279896d1c6a3f143388f9680330c4c18b82f70156060450a96830031060661e826f064e1e7c39382372cae0b44437886d2536241444683830d2624040ab817d13864c7c26882ef12da33642be903f0302425457484ef1f6102ae3e6916b298a469439982bb2ab626d203fc3fd2d96225403f9163263e17741fe83fb01520a142048405081a4c349b7858109b602aa2c0d5eb002a0e2459d40ab850a02a444a83ed05ee0ff41fd8c3d263e0bbc3d0826f0552285403f840d0156458c2ee8a770fd61864396896d064e1a6c26b845919b2152c2c088d123ca17c4369892085531c9c11b97968157225403f9163263e17744b683fd07f602a41428409080a10349ca92f5029a02ac986936f1ffa0aa4ae78f9707a6038c87f8b150a223122154c4db19ed02ae1fe96ca80ff225498f891d0d2e1e241fe8895263e2474b3682a9063e10341fd840500fe30f4054828508122f740e3865d02fa189c0558907142924763c4840d1385225698f80a9050a1e24204840507fa10341f68895128a12bc48e49458bb600d42ec8ae517422c545c983d32fb1225698f80a9050a1e24204840507fa0fec20683ed128a34548ae88952e0925163d189b10f9650143c38cf7261a4b5a44ac327063a0c6c35589c719ee267c44a894525ee63ac5894a15978e00545c849ffa1b2438431f904c93d33ecc1b88f9e938718b44e244d78e72135c31995b88c0b457468a87cd091e177c0b983591b0e271c9ca44d7af32134225fc73909a2360462e40a9850a10141fe80a9097e0bdc58e84d7062e231c5ae44d78c724c7c4f444bf8f12103425f89c316ad12fe054916316ba1e2420689cc88ff304495142bb8e320aea054c2850f12102420283fd081a0fb4054847f16ba27345ab42bb97ce0aea23fc317063a0c6c35589c7097e051465d971d18c902a605482850f12102420283fd07f610341f6931f08fe2d7418b831d0636271c35a83170d5605144ff83d30c721e8c91687cd15ca34c4986817309ae325424b8e3b0f864cfc65c44d78c2e395223fc6390f461f3417b873f006a50143e58739237a1e1c1328a1509c6139c4d883df091a361c71a871909ae469415d40a98c6646f43198789081a02a498f981509421dd430280c122c502a63198789081210142068639263e1ce4c0a84d109421dd4054920d0a0a1424302847f2b26069c8b894f4942b4c341e8949f0e46313a4ffcbe32e3a2f4a4f4cb0522620f4c2ee90da939b4c7c31689cc93c3)))) (q (q (ReplayFast.packedGroup 6 0x2626484d929e1001e85885cf1fc60834816870d08ae001c14f80092142073c04b8eef07622ee40ec95e903860cdc1a090a720d202842678455215a1e1c24f896720150ec610685cf0012073c32090ad076202840e143b1841a40b42e78fe3000e0a7c2d6918307610836106870d0b9e00240e781cd0d2e1abc8564697800e025c32093630d2e402a357c0070bfa173c7f185ad012e1abc9b1900b2972460c26086168d5f15b493b900b09ce15e485445cf8d5e42c422b8007053e0024850829d039e025c35b8bb9037a3e148f785ce8d6f00240e781bd0d6e10847c280090aee0d4480582b313ee044cafc8b0b102e16bc80646b7837a3e14003829f0012428414e85cf82fa073c0e8884b17de57e414389f7084233d4a8c8cf688af1c3422b86b72059115e22b85cf1fc51c36004927c8d6f115c7f18097194a15dc8058b8d0226115c7f1829d0b6e42c424e81bd106a3e142bdc849023515de08a936088af025c6528007053e115c8d1902c88af025c652857726c6115a2bbc009214235fc84f4457a016042ca5c85b72c21002642b8008876315dc00340099f0a039c1d8902d000e42c40df8fe30012190485684570aef590c414929309de1c9a22bc5ad230616bc2dc84c12cc613bc24290a91f6e113c211951f290500267f1810d012a039c00386190b5a0a7404b8eeb2c2207640e995e32bca209c2af8849109a1c348548841252e11d40c1818523da09b419284930aee1b3c42a4007800e15b48598575201656d42b990a90c7a16b40e780091f0a209c816927708ae42c2004d0b30c7a0a74003856d0ae642a400481d3109620ac2ba900b2b6a3f8c2d6820d205a590c8c1948b2161002607780e10d6e42b2003d0b30c7a0a7404b8007215211d412c91ed01de039c46b90ad1f0a22b405084a3214d001e2d690b30c7a025c858829d015615ec80593311fc6002481681ab035a3e148509363213e0cf40034009812e0a74055857b20164cc47f185ad021a209c7c2800900ce03bc95990ad0142460a004c5ad012e0a74055857b20164cc44138f851fc6043412c961100da460c0049662904f3f8c086829d01ce578cb0884a92cc6460a2bdc57b104d02ae41f883511be212405591ec90af0704858482792523f8a3fdc3710fd70554a4347899f6e139ca418ffb21591abe81685cf834e42c22bfc1b32161002625484c9099e06f485690a723063f8c07790a50011145e027803d08e255b2050c0972b921cbc050449981ce091ca7f4481a96a22ba090c16925d2048485680530902500484f4481824242b4246816900a604848568103011e40b49988fe30902098498c906920f6261c1b590a3080e27dc0db90b08903005c1309068871b1e9c3e59117125d0486240812126623f8c0e788f9213e42842ae902d14a251bc1c6858f215e166c854847502ba42c4027805302d205240178027278a20bc40c81e1036e3e140758095016a3764b2f82870932429a1c6d0b300a64cc409081691fc6073c47c909f214215748168a51029200bc01393c528de15b44178819105222b419e8097168218ec85890af036e164c7c290a923be5a5c254838c8243106485190a10aba40b40b480971dde0524a37811f02420f1428b87852132259c2ca867b20a242ca28bc169029200b485183ad26623f8c04d851720d20d0459b45178136097cae18787074d12060dc90b0871b5e3c85342938b2a16241a4420781c2207a04bc09721610816426838d23c5025e3578097205a073c240900b25d2014c0b684ae812f0a740e786110c2a120480580530c723bbc04b95e51f0a06f47f18205018602f41038fb701b609cc149816d061e14bc3748c3e85270a7431c80972bca3e141038fb70c2a18440de8fe3040a030c05e80db038242840e784812016014c7778ce7061e195485680ef03b20cf41a0909f20d2097c13ac48f2909081e14e8639012e57947c286150c2206f47f182050186070485081cf0902402c02980e103b20cf41a0909f20d205ac12f808f2af2173c25742059f0a2c2c5878b09292e4cd49de8fb71282145c45b97ce812f120480582750c2a0a1c103829d0c7207641028096840f039c0708f85292e3eda04bc10d050e074c4248841040e3e140e0949721423edc1e78096840f074c4248841021a04a40be81cf01620254af181c303061c341e6832504da0a4c43c8865070a4564aae841e840b0cdc0868039053a073c30a84812016014c31c820706820cfc10290a1213e07047c280e7012a578cb08857f009a41ec19c950e8aff074c425956d0ff611bc21d8423089e429a28bc15b13a112060f290b1090242b432a90af0c9a42cc2ba90450c72145c2bdc1a7037a39648164481890242c40de8f850902079482280ef02aa42c431c81d31092212c41a8bef0afe597c05b90a70952598c85487892166255c2bd4789a162069c325902d1a9642ba2bfd0b1012a15ee0d3902c8903079482280ef2162055431c8eeb1fc6042c2408f8503a65844424884b252620d441595df2c0a00742a387a10646204446296551f6e014425785ad0aca11dcb3f44819fc6042c0f2904501de42c431c8eeb0f1242bc32590b30fd644940ec8849256e255cb0e9611252615ec2bf90a90646120440888c50aca3cc41238387213e05e4a4287268fd71d34858478983ca411428590b10c72) (q (ReplayFast.packedGroup 6 0xa1c7ae844b01425bdc3e48fc483db015c7e0802508e210ea0d8c33700a63e7c0a18f9d003a20bc42e803902aa015c7e080551f6601d403b8059049207b4645820f13d648fc7ae86791f8611c4b698fbe82870cdc0298f9f02aa02a47dc80571f8201547d9802500f20d447d7814303623d741488c8b0b42216c23888171f7e5a1c05d41b1837a3f1a0a1c0ed000e014c0548fb900aa3ecc7cf84091f7a0de44b5412188223eb40548fb900aa3ecc0298f9f0806103c7de8607000d02a602a80531f3e27a41d882a1015204847ce40a985420ec402a805313d23ecc1268f9f02ae02a40d781a31f5a3e8c92f8bd481533d7401b83b100ae3f0401280a90ce6050c2388fbf29a259ac7d786790419050e150805500a627a47d9824d1f3e055c02c880881530a841d8805500a627a47cf81570362066c7dd8fa31986044c0a1883d106e2224421918701510a861c2802300ee0cdc22b8faf04460a8415682a31f760cf47ce8499835e1082150c077066e008c22b8faf04460ec402a805313d23ecc1268f9f02ae015c7e080591eba12647ce918d067a20ec7dd82a1000e493423896e71f7d126619b8902815302a4003840d1f79115e19f833b1f3a3eec0df8fc68763014c7cf80571f8201d403c856d0af215f47e28fc92f12014c7cf80571f8215e47e2856d00aa27a47d9824d02ae01d403c83b1110e178c3d88394887753447df43b180ae3f047e1847300aa014c4f489531f3e15f47e485791f8a3ecc126815700b227ac91f8fad0ca628d428c8513147e2574513429d92063e72106c0551f6609240298f9f02ae27a41068f9d12060cdcb0a885911060e42106c33f0243346c8c641078ada15e47e287c92f4d028624682470142092c1248fb9000e3ebc082807d1f3e15e408385631f7e3f1c2609498820f1234082807d29723e7a050c4751f5a056c339803700b2093491f8807105e2fbc42c80a10ac63efc0838faf067e58544fe867900165a34aa9410784c21a24a4c94d1095200c4a678e3e814301643398fad02b600dc40388a517de48fc41796db101a56ac5408faf00160cdc2548261016a0a1c6ce822b1f7e19e422240978ac63f147e381790f921954b7e400986820072003d0b1000e4114090900b001242bc08385792152083485981a1037206dc81690a11f0a02540508821108602a404b40a189f21e2204bc007208a06e485081a1205a025c7f1882b14a20282083c0971fc6001c8228121020e402a106c0971fc600248578007208a04848058575020f24a441b90b11056210c0d081b9036e40b48508f85012a294405480a1a2e6427a04bc0070afe4112004c097213e42c400390450242402c0d981b91fc6428419e8e6d20f60154050810309160022050d0b1000e41140db8f85034240b404a81b31fc606e48508097213e29444178819215a1fd4b2f91df2bee429c254949913ed025e8588007208a05dc090900b012e06840dc81b7205a42847c280950f92608c2f390a7091642b48b9965f102602a2004c007208a05dc04782470242402c04b81530bce1ec44af909f067a59f49314007876242c4050900b000e42bc004902d034e3f8c0bc820d215a041c7c280e7053a025c21d863f03a6123c32e443b876242c400390af09be42ca1d8d0b1213e041c7c280e7001240b40d38fe30762402c085843b1aea428221dc009035a40b2106c009205a42c40d38fe3020e3e14073829d041a3edc27784eb216642a41d8900b021615f4af843b1801240b40039619215d08360838f85053a4a52083d0b10e9a002600390af053a025c00481790142402c08981070bba179cc1195ed0ada122c85390a9028242b4212883b11625962083c009000e1f2485740a1800e42bc77784570931002605090b1037a3f8c0e0909f0012358c85040a1800e42bc04b8f85014205cc998900b093e041c2ef40a1841a3e14004817d000e42bc14e83b12016028421d848b215a4a84ac1443b800e42bc04b81070fd9028684f8fe31f0a0a7400480370762402c050820d214e4a84b2e843b2c76012c086882d1072202cba68387027d0ec60be8007215e073c04b816d09320ec424fc007091e42ba24cc007215e05b404b91630bce329c24594e088af05b43e38d6c841b3e140be8007215e073c04b8487041a402c0b6933130460ec62ef80d10385083600390af090e10dc00480a1053a025c1d895f30bba179c7f1856d02f20834b17909e8763001c8578487086e0024050829d012e041c68a87ed2356427c7f1962f041a0ec43fd907b2542597425497f5089e1a7c2a043b18226025441b883517de20ac42188492cba06140e9861b1b79083608980950282529cbfe88370a922fbc42185652bf2060cc2788c4820f044c14e856d041a0502004c007215e025c77780088143001c85780971dde0284004c0ef01ce03848568f851f6e122c00490b0814342c405081bd01424cc48058113053a3e1410694f9000e42bc0508173012e041caef90ad0ada5ec2106c8350af5041e7c2897912ea025c5c6820d1f6e016400390af014205cc14e81cf0a1614340838499091e023a106c0a1000e42bc14e8097041a42b48588b8d037a3e14a7c84a90a2212b45c990a7151e0a7e35597f4841b001c857817302fa025c78b84ef216642c42908d15171a46f489c8b970c3a2e2a050d1a31fc5) (ReplayFast.packedGroup 6 0x1d4039807700f226cc4cd42e5935a179a15cc2b9153a16dc54242b9994a16bc5584219a3ea18da0fcc7bf15f1065e1fc840d2b4a3f2c7e68504832b44e40cb8195094218bc3e7872f0e1e1bdc53189a70502119410c92ab153106060e489b7039902ee3d6873523ea5f5412d848f0176174c1dc930f011e4b9c27f80f70dd102ee0c089e502da5bf439a91f504b606044f2816d0f8607e478b96c5017507e627f86f11ad9060624791f504b61eb439a97d530ea07e4b7e808f0d3e1f2406885890f061dec3b6856d030204142948f1701fe5154b6f82b92332185c1ad8d8d2cd107e62c485550ef647d43d687352faa020c0bc817703f213fc28086e115c208ec05341f9a3f215543bd91f50f5a1cd4bea84110e9e1d540fc8a9915c212d467f841f07ba119a0fccc4d05ca07e2208c77b23ea1cd4bce92bd092e1c5428486f705ca135a0c0c1810a010ee624791f504b61eb439a97d50ba24d042e9944d261e023c27f850128d61b8406b8a13298a1db434643b181fe032a1c9c64512850c2e6e287d6855f026c6e18784855b1e847b042a1aa664d9c962429da4f62532149d33103950a3e1e98be284fb09cc641420fa45e3564272827c841b1f341fe891304e60c1c4c182af056907b6187865e8363058407692c88287094c3a24121a396413a083c3210dbd02ee23f859527b102a640a849b0c6d01060208b6b22c602a48b38bbb16ae02ec43f8b108177458c0549167008219ec5ab8bbb171a4fac5be8ad1176e20543558cdd1766124418540a981762ca48b1804116d62d5c0548b410ac25c745db87030d562eca054c04116d602a40838b57064e00648b180bb13120f9ca02839d23de123c3b8866d04c206bcc7582b31621041e054916301762ca40208b6b13124bcc5db86fd2e3a2d041f39405073a50744f984188177458c37280a980822dac5948bbb07e602a4c158b408153458c1ce83e717762ca40208d8501522edc18b968e815301045b583f31b7101c62d6958480831fbc5dd804101762eda020cbbb22c62e344c483dd008254640388b7d0152447c49f8939222a488c5ab8b290f360fd439487e90c323a345d3930311aa152472e8bb5280e2d02054c07100822eec8b183dd131202a45888393062e030c8878769112102a68b183dd24462ca43948b5707ea2df45c6898907aa09ac5a093f32d5639745cd86a31cee2ed45d38ea5036619dc8f74071a2c60f7402089890fa23584038975b16220f545a08e5d0c6e0dda038cbbb00821c448b183dd2a3226240d48d5916521ca4bad8b5716220fd4351920304d62ed44a0823710e24b8c88d404183262e9c0be8b8d0fa201c40208b7d2eb62c448d9861906ed0106384804080e3458c0c98ba7171a15240838b7d015223940388b4116ae1a8ca038bb480e32e3405488e51192458c5dd8193174e1524b55839d28222d5c094819b026e0ee459480710ace0c7418d8619260616b482f4107aeb62c441ea8b412d56069c0d1980681771f745ab8bbb0f362624568935307ea24e4594911524aa48c430c834b260502a60be819326da2e9a001c04b01ca000a050c32f06b9025e08a8293029500260048fbb015204847dc400980123eb404b81b71f8d025e0048fad012e06cc7e340979eba01547d980531f3e3e740508faf012e02ec344912c8177014c7cf80551f663e740508faf00123eb40548fb90046009403b8079066e00744178819020e08942288287095202ec0748142820f3e740298f9f00aa3ecc05086891f5d025e0298f9f00aa3ecc7ae80a100123eb40548fb9012e0cdc083828f02871054003409780a63e7c02a8fb301423ebc04b912c820f015c7e08fbf08e2014c7cf81531eba02a400e8829105e20cc45688191152237c22581071f8a15e42b185070b92117c64b8444820f015c7e0842508e2014c7cf80a91f7201d432d810708b502861488f80812f3efc0298f9f02a6042c0048fad01523ee402b8fc100f219e404b85631f8e3f143e4967a812f52c40964009879a015c7e080551f66008c03b81cf028600247d78223225a0a1c33c81b11eba11244818f9d039a1a247df8425012e092cb758007095212b47e180a107be19547e2409780ae3f047df8471050e014c7cf815501523ee402c8e3f2a1612b404b8fc28363050c0048faf00ee008c11180551f6603241518007049603b414e80531f3e055402b8fc100b200e40d88fbf08e249020d8c02500f2113a004c14300a63e7c0aa80571f8201547d9807500ee00ec12481b11f7e07b44818f9d1f020024143882f1e8627ac7e141ed80aa3ecc0a180531f3e3d741488f81053906c602a8fb3049200ec0298f9f02aa015c7e0805908e206c47ae84490522201c7c08bef1f3a3f1cafc81a71f4506c60d88f9d0286240a0d8c0551f66092401d80531f3e055402b8fc100ea01cc03b80791f020024143882f2ac627ac0f68fc2828701547d980531f3e01d4039807700f2050c7ce81b1089203b4a408007041a3ebc7c0828703da558a106c01f29f607b62648fc683630cdc0298f9f02863e7400e882f11522064415803902aa073c1e680a91f72015c7e0807500e6009403b807900b206c47d7834703da201ca688fbf084a083433c9433088a110c04b84a91f86558c2568f5c841b01547d9824b000e02a47dc80571f82008c03b82251c16))) (q (ReplayFast.packedGroup 6 0x142c00d861f18b1011e004801b0002142c5428ab1154215243c7861d003f1d8c32140038012458c00d80010a16007c30c8003150a3164558400380361e6400f86190012458c15c80010a16000c9198643008e23b439491150fca0fb422289f118b22772001c00900ea0004bd386130005007e8b1801b0042187c00f40218012260200fc00922c60ae403a80012f4e442a004c06f00a20004010800903ca014c00f80570b4619542b6801b00aa26144bc90612136408c070949b2bde14bc29289bb06f22b445c1406f8042014c00f800100ae168c32a913a8043015c029801f0b4601d403c82e50082015c029801f0b4616b400d80010a1601cc02a805100f201bc0108543092e47d4284871d131e1e5c0234021803601bc02b8053003e168c2d680010a1601548fa92470c8644fc010406f8c3a2612010c01b0002142c9278ded14f1007e0678099000201cc03c801f03ca150c254805103420674614401f80f218a403a812b0bce033c000807309da138c0378099003e628c010819915e60f743e884a900a201dc1589399063e10741e086f71b4a131c614412b819e18a400d809900de0004c51805523ea05f430c850b00ae014c3d389cf129625448f28801100604ac2d385450be64d4c562412b8c3216b4321935315ad033e000852700dd0266314861900361f7402a806f2a620864a48406f8c32006c02a897323ea1fdc4c74047a2a61f82022c73500ae0154a0a40238346624a00dc0230036110a012d08506e242da00dc01b27aa0004285852f2676263c4cb896b12c2264c37e85528047110c00080230a4e015c0288a490c2e0112011c05700a2292498f8739008a4f543e6800100ea01cc010802500ee01e42a184b70982131c9ff855b0dee5714a9c87cd0042008c3d191430f0e1fc41de86dd0d1a0d1c19a4045a63e26042b693ff0007015c0298d5e800301bc4c9805100a6002409580010006011c7ff901f29020114949884903a207547b696e502c618e42018409204225f418040478256000400180510012011c02b805500a2014c4b08d490812038c4b54047a902477465e400380ae0154028840d1a922582000c12b0492297c30c8051001201d4039805700aa01dc03c81b50002423c848899b01ca11cc76b872307da47844a7894b10e24984001800705861d0449a9121084e0264067845c80070fb417b840d05a241041388284800306d4028800900ae015402982c7000e1034204800120aa4164071904908e609340ab8002800301440048057008e52040aa81d115d2212400094f304620dc492090c108e6430a0dac0510012015c02a804700a6407c804901d15fa03942398007081a10247ff900f2dca09346b78ae8825704ac1248442825704ac0288057137e0924037807300aa01dc16582c9000e0c7c1f48a2312d6015402b802107ea422411b898f0e6a06d434d83b90f4a265a165c12b12c10a160aa8ae8849301bc02b80510a02264c1248635006a010402b80530e72115c4c089730a2243dc80f857921fd09263168a5e84470be4003412b80ae0144ac7406f850a01bc09584a904465af490986190c6611444c0422380ea01cc02b805100ee01e461c8dd1133625841fa896a8257491c4b9406f850a01bc2258223150e1dd43bb87cd0e7e01d402b8055008e01440298009202a439c84490e501ca11cc229851d1fda22fc01c810b02a620b4405812b049a0cdc0fc90ba8447484c97996bd00ea01e41118aa1159218b455c85e50b6e43aa111c22300ae014437a8c388447484c30c96bd27aa0bd402a9089265e28b44ef8237155101be142805700aa0144037924718722a0c2488dd10e1227d499a80091e464224165894080df0a1439f8057004a014403c800921ce4394239806f1fda114c254847f089e438a037c06f066e0a14873805721ca11cc028800901ca01548448053202a1cfc03a8073008e01dc03c803913b6054c00e90ef105220bc94988b3247e520c28f851d049609248198a6509521c2400390ed1e3e513c3a585fd08be1aac55d406f850a439c02b90e508e6014400480e500aa422402990150e7e011c011807700de1a744818fed0072054c24d851d11b622f4125824917de001c838969904460a8c7c7449b80ae4394029901508e6014400480e513b643bc39f806f0936208c45f94830a3e40cc53290ed0bfa16a4560449b8e12014c80a81530072015484480471016093456c86ab23f62bd2229c0e50a3a22ec45e929317de520cb4c903303463e3a037c02500f244b4838806f08a6438a037c0552112092401d805721ca01440048053202a011c212806f12063fb223fc4ad21da06f47c7406f88e603940a9806f11b622d42d4845c850b015c02882850c321402233c0190ead0a16142805700a21cbc94f8019088701d4039807700f2266a142c2850e7e0fb452f924700a2015c61c84a10885117e53f9227249e1f943c6928a8887110c54e8ac9277a29fa221d4590f1e253447587b30886489c5334443929a23ac652919308850a1692380570d460fb40288c390d5612841428a7914da299c392921a850b0a1491393bd249e2a5222bc05700a2591a228c973265e2612225c05700a22922222c05500a262b217ac05500a21cc417a42b180ae014c3bb82b087730ee44b544438c522ab4923922714d110ee1f497aa8773) (q (ReplayFast.packedGroup 6 0x12a41ef865921bd111ea7584468ab33e340f982270cf256cc14388a08aa75144a5d4441873224cc1ad4425884a11c422044b782f212dc2f244fb89820c3ca7a449589523672229c2610d125b5a03bc25d00ed0fde245865b27610b76a68802f05b90f3e0f9966e836b09940da436f81de13ea182c48b299107d624384512dce4d7c130803103ea114cb78963c856b0b6cb7042958f4e026c1ce85530f95031e18282730e325bc415a80c704360152006c04b04a20cfc9e6801d10be20bc00697f884031f2c13085db03c6026421041278ab200ca03dc679040201ec38881270a72185424b97812a8e570461c922f2bfd049e100807b0e22149c09380c907d20c5c7029800824f080403d85e90cf2049c1e78527092a4abc1b7894112724a244349217052a18642318376852b15242f886d707ee10dc6fe80b116960a5458c43f78a9217c436482090cfd049e24b87111ab235c431b83f70fa2325414182810286149c38895c108ca166c9228dfd006606f40d5812687ef1f4438884970dcd0f3e6828d8b31964abc622826d1c2508265a5820916310dbe95792f680f70f3c03d820100fe0dbc6ca43cf96960bf458c436f87d20dbc03d820100fe31bc39180c90f750dbe5a5807b04020dbc9f582fd18110dbe5a5820105fa1f446748b1880f72d2c2b2807b05fa312a03dc5650752125410084a9255e2c64800922522b2552c2a48669064a204413682090df60a5403d931b079e206c44f83f706de380a2b2c20101922d2c5e693eb07d22ccc39183d10df633b43ed44958cf2125435f820127d632246b98ceb0e060edc69a449599d6125417e8c24892b01fc10043cf816e0f3c04a84950bed10fe295805284032e1c10093b9172d0a9e314857f2add080621f82a71bee2ddc17e8c2504020f446b98a451465080617e8c2507d21c4c38287db128224e494491592e8608045198d091ae61e2c64442a7970e10fc93788ab127e44dc93788b911ee485c9b6854911ce4ce424982a70c7611ec07595f7103a230c28f443f99b633ac24985490d2e18e434d8619117249bc99c82a701d623dc47f85ad08f6142c90b88cd26da15a421f97bd105e22cc28f873f03ca07b221fc549087e15a40af85648d37239c675469799b633ac7148d048bef15241368325076a224c47485f68d1f125c531468d8cee24ec70a467b8506063c1e346778c3a0102307c54914ad0d7e327835e889b61c409181c6857b33cc4a140c58c2a0af430797e9089a031402a44118e661f343d6863508d602ec50992a70822343a339c633237919b61f6916c83df2cdc2f58b34817b00ac01380bd03dd197e95e8cd48cbb1d6c2f846538c6e166c61c4643891a5d42303c0ef17f117ce08c81388ba7119411842e781f20b9a2e7c52f23d517261e9826d10d516f60f285608603079418045a18a3a415a2c5c52d00a90cd619a807e800718ac3d580028aff18a405dc46b017515ee18e8442832b0464bf3400180020652157c001055d07b600081ec86bf00041af4575800225522b3c001138901fe000807e8ac300044e6442d800210b2009c0010025154e000858a88db0004236454180021ab229fc001154d10ce0008432861f000418744af800212ba1a5c001069514f6000853e81830004060433980020ce20acc00102b1049600081248a6b0004565452980024512290c0010a79147600094008a270004915450d80023fc2283c0011ff113b6000904689cb000471844d980025fca26bc0011a7d12de00087de807f000401f430580020c1225ac0012789127e0008dca83c700040f141e78002079a24dc001221d1246000917c88ff00043dc42b780020ada22fc0013015117600085bc88af00044ea4453800258d2228c00113e5034e00080d2889700044ad444580023bca221c0011dc9109e0008ee0877b000475443b980021d221a3c0011d490cd60008ae68603000450c42f58002341a172c00114510b460008e8c8597000473d42c38002395a160c0011cb90af600085348573000471342b18002385a0d4c00103510a160008dcc84f3000413c4271800236fa124c001057908e60008d7a846300046a24081800202020f7c0011a3106d600092428333000464741438002316a095c00118a5033e0008afa81330004577408f80022bb203cc00114b501de0008a7480eb0004572407380022b82037c0010d75015e000919a8067000401940558002023a029c00112bd01460008a7a808f40847ff8641203d00864f0802116be25944b48739008e006c9cd8b5a808f00845af86fd0fa624fc475862d08c20102010d167004101163198b5480432c7437e87392b160d1498f8b4d07da00d4b8e94051669006e37e87d3127e23ac4a088fb24c219ac38f944b18da1e44be9970b0012050c3a1816509225bd44868861058207bc11c40098e3e1a3cabd874280070fec3f940018006000429789930036000c000852500421e6400492311296200499a89728013002400d80450c422602022c9850c32000c00d800100ae01442978f3f09424c2cb6f899312de456c86e8961131e0fcc5fb40038082006c010861f0002000c022850b131e493c4a88803229625e200fc6fb18bd000e004801b0002142c8b182b90006011c3cc861f00a62a242a5801e80a7006c8b180090572000c023879900a6488456440538002) (ReplayFast.packedGroup 6 0x4547f5815b00d205a4332859321ae436431c856d08e60044826806921c20dbc4298849095222b4b4b965921aa108cbc7411582d2436403480110cca164c86b8473009e16242ca904d01de198c31c8f15022a0d248d681bd216e0d347c6809720de00dcabb4169802201a4086815f8cc214bc187410d8caa437a04bc16d0022413478a816102b642dc04b8fea81d303b407380e121423e347dd85250535005e0e38011896a0794008801700d251bc074855d206103a686d8feb02be15b486c847b21c218ec8f688d910562fbc08697bd21be4acc19b81b7304e51dc7c6838d0f4e03ac8ef84152bee12a44fb939d0d62115200bd0df022e40c4a37856d0022436c0b481b3036e3fac7c6815f021a4f1c017811f297a4354c1394bb0a3a11e4b39882f216e03a41ae801707120204501924d000d005e86f81b31fd6045c81890b7002e41bc130848d1bf108a627590d683b3609c21e84c1284e598c54c401183ca05a478a93d90ada164c2ca858921ae013c2ae903103b2122c6fc93c7005e00b4013811f022a0abc1638feb21aa11c416b90b702ba0b74206800705c658a483782550bce437c8429143036e08a47c6828700210b8e41488ad09450b76228841885af3c540b493d9278e047c0ec848b1526179a0ecc06927b2164c951802703b10b1e243976d2286179a0ecd0df0a0203d428080db0e7a5a6c27f41178342437a034c97700d103a685b824d04a609440d89085214241bc08b90d480d303a403485591f190426072813a81e713bc86c40e981d23e34034c2d700d103a60ec90b721b60594079903100d205a407490d70b360b1cb4f95b502123fac27390d905ba154c25690d50ad206c440642dd806e42dc86d8165304e15a427c81b12cc63eec40384a92db103a60799031012a00dc0ec90b721b60594027847501d229f491f8817105e02dc25482dd26623facc139629293241ba16ec1d9216e436c0b28475006e013c074923f105e03cc8188069297612d47f540e981e640c404a81d9216e01a40b48253266206c485080e9010243620ecc0691e2a259c04d876f02d2586c0fc40f38aba01a2074d0d5304e475a034c0692af2076485b904d01e618e44bb930d21b6437c074816300d21594ada8feb038600e427784c900b215da0ecc069241903ce034904d0aca076486b80f324ee40c427c8fbb103e056cada8fea81e7076486b84f903b2435c16e90db058e4134034856500b256d407942dda09a42dc0b081d921ae1594b20903103a6212494984f929063eea102c4f91f75076617190b7040a590481882dd1fd641340ad803902da013c2b281d903a64bb442492932c7e4364247826108e65c4c02a96d11f7603dc85042e3840a01a4b3342dd80d256d2102c0692b6a436c23a904d009e01a42b28feb01e649dc818810d2c22609c86f81c3099e436c23a904d0aca436c0b181d3109e22cc78a896700820c0c18790d90e7e147a079cfeb0072413486d816301e6609cab681b1a16e094416e40f3a09a00e40b1956d216e41340b181db040a04c2034d04d0aca15b42c7859b0b3a436c86b8163009e11d49988feb00720b8c85b85171f1a03cc0d890a121be109425d80690d2912ee2a1982685bb0b7483744259fd6436c23a8f1509521094c1384c1099a12ec86c8fd31f7631ac4b1442582c613d42e340f38c724c3486f80f309de0f7c7dd84a909825a6486a9827102e229c21240f3a61a13bc079451785c642dc9988feb0072163c86d859b21ae11d4027904d02c616742b285170c724c3486f84c90aef5b441ef90a08a2f3fac86d84750ada437c28b9827099e150e6d8862922c5145e959810d035640c2225c1ab21bd0b8e1718f1512ce18a43e2916286071934bfd878722c50b8e171816b0b1e4c3407fc0ff08950b8e998936303850b1e23d813b89ce4362079cfbb209a42dc04980b1000e058407681d12d9a212c15f82c717de421405a94c513ed03a623a863d21ae139c87040b38206150c39f809d09d6435c27790e10afa13c478a8113028220f441d88751162128c86a851d216e1d4c05990d10e9e0b9a059c36d1f1a00dc00380e904a63c84181813b066e27dc0fa90da813b03cc04e80b301b50aae18786608167525c15586db0e2e13bc72790d50166413416bc1b721bd02ce155829b000e02748c5906f049e525c389828709de438427590d7057e001c05990b705ae01042d5863d21b50b5e00380ed0c72145c0aa815b202215dc7f542aba92e09cc78a8c4c8537525c78a829a813f3c5407780ed01c243648508fbb013e525c14dc29b0556313204fc0ef21b2132486f4043825242dc0b08f15066e4bb42f290d1008620d44248cbd0236037407780ed01c23e3486c90a11f760a8c04f82e305ae36922f2c2bf02c217948428371049a218c4268cbd01da038485097991f75179615f95b305b20a1c2f245f783e656cca6291a7050e0afc2f2c0b3000d0b7685b8f15049a094c84282dd214115a6027805909f2435a2acc0eb01be15622b2c0ef01c2156686c84ef1f7512d60d990de888f06848184227854a1a0c5714117822e089c20a90b6822f114486d810104ba05bc08a8117271a020480890312afa435c86c82db0af254347dd422788a2436c0b2838508f20424013802f03e610dc12e8feb096a609cad98227054619e42ac90d9088e))))) (q (q (q (ReplayFast.packedGroup 6 0x54c86a9827095a154a012c01d21b6003c80880111fd6042c0a98f11004a010c2af807721ae11d4027882d10724a5c4fe94d9157e172a027c0111fd6003c8088153109a013c0e9904c809f007486d807721ae11d40088feb004a010c86f800f2022042c02790d90cb247c2027d0df088e007486d802521be003c808804f0c9e307a027c01d21b601dc86b8475002200940219827001e40447f5810b02a600e4025804f1f76127441d923f1b5a06c203bc01d21b60044012804321be609cb3184a90982436423d80872a22007486d800f202200447f58153007220e494b96ef231a01dc2e5408780220074021982721b6437cb3184c121b212a4826861505ad010e0079011002252e47f54025803a436c007901100223fac085804b1bd615e486b8025008658e409d4043801e40440088feb0216054c012812d1066237c00e90db0af2435c03685cd00864134a5b8077871642dc20a80070496093c84283cf20dd010e012800f20220044b268fea804b007486d800f202215e486b856d0022609c2d98025295e2ee2012c01d21b6003c808857921ae0044c138c2b2cc50076007901100223fac0a980430c7201dc82680e9004a074c424884b106a20ac4949605003a15b41c39667216d00960218077209a03a431c800f202200447f581530072012cab68025021a4362012c04300ee41340748639001e40440088feb02a611cc86b81d3109220d449496050ada009203bc1e50087123c04390d9001e40440088feb0216054c02181772762179c2b6814110761f24bfe8337001e40440088feb02a6012c85b92ed00ee001c07882532d2a07d486a4043a1be0274818808721b2413407780ab09be010a055c08721b2438431f8040813b41340088feb010e4364077800f2022042c0a9809d0ada53bc0a0409da09a021c86c80ef001e40443f695e1001e404482680111fd6436407790b72c5e43441b8908518260cdc2fb92ec810f003c80880111fd6054c043903121be02ac0e781c3099202746658fba8157003c808848b010e40c40088feb209a02ac1fb856d2ffa437c0db8f8d012a042c0a98141106e210c0c18325107a2224a5381770bce1ec40818055048e142c2d68f110082014c32490b711e20e541b98d788157003c80880111fd652e42b683f6810f045c043856d001e40440088feb0216054c0a088351092413422594a31f19021e04383f7209a159424587ed008742dc007901100223fac0858bf9197a4bb40218849106a58141b894c52109021e86f81ab1f1a43840d080ab21ae413424580111fd6003c8088f150bba34543f687b1216e009404397bf2d3613a4003833725da361c71e83de81574134007901100223fac085857d2bbe20d442494a2812f13040594069a2fe4212027d0db001e40440898deb2c921272017c7ff106a1272008c4b50021005e23d80f28023005c0079011209a00bc86d80112062013c31c80e9256e15e486b835f09ce199a027d04d002e186401780112062437c0de8f8d009e436c986800f202201a42bc84e721ad01a6073800f26a24042027c09501ce00dc00790110226436c0aa804b171a458caf1970f2f8a58740e985710b62013c424956d21aa21042558439030a060c3fc85f104da0c9c117820303e1013e86d800f202215b42bc94af21ad00be00b802f0c96437a017d0df02e65b8c826800f2022069c81881550ada2f5441b81bd17de3e3404a8759294e12a42f48616802f4134007901121c2005c31c863f0c7a436486f90db0916069c0b985df206215b45ea81bd106e3e345f7875909520d3a00bd04d21c2005c86f800f2022069c81881bd1f1a039cbe289572c3a15b486b8025801e4044b33917f0049005e2b3800f1bd6436c826800f202205540558bd5206200460d390de801f01a40088017005e003c02786651719013e007801100d2057c01780171719003e0178017001e004482695b52c6e3facc179030805f003c008904d00d200bc8704017801e0044826806921c2005c017c63f0c7a436486f90db02da0c1200bc00f022a436c0b696e3022a436c00b82550d09005e008904d01d2045486d816d001e435c027801721b211ccada96370296025c7f59031005e214c01c8207095255b47dd978f048e435425682751f19005e08a90db0caa045486d800f2b6a58dc00b40e981de03a486c4115802201a42d68567002241340b185ad001e01a48708c8d22c656d4c1390df295e435c23a857309a6235c46e88ad1166116c21194bd05364362007c2c721aa003c86c806921c20044826816921b618f4077856d08f2045412c400f82d2436c008904d02c615b408a806921c218f416390d508f247b494b884d001e435c27593cb1f750b1e00790d70b32167c03490e1002241340b490db0c7a04542b68f15058e12a416b90d9098a13040e481cd023a2e34a3b834907190b5e0b180ef301232347d442c7801e598c86b400f802241340b490db02c601a4870863d022a15b423a91ed11ae23644568bef0946116c86a8423001e0b1c86c8485089e413425484c515863e32163c56d02d2436c23a8011209a058c08a806921c218f48f688d7115a116c21184a321aa2374459829b81de146c2549782813f039c04f8f8c82d304540b68011209a01a487081690c7e436424585e704ab3c545fd92a282d3010408ac011209a) (q (ReplayFast.packedGroup 6 0x13e079804f0826003c0028415081a037cad8945f2df2066c0ce81a10155037e06f83d507a22fd2079c413001e0014079809f009e104c20693b50eee4f72079c005062e2d74206804f24d2079420a809b01f22d6c5a88e4916bd02ae0558f9920f20a445f1404f8826003c0028415081a013c0798b3507aa2c148a7819b034202aa079c415010e05bc4f3404f809e104c0078005082a103407980f5060e04365a683d3160903d619b800f09b603d4084cd03169a0fcc58e40f5a17640548448157049a0e444408883106a20ac9318fed0336521c81940f38826003c002809f813e2cd206fc28f1965027e1e88b4c810f104c20a840d2b6250449d3832b0de60d6c8a085292a81013e2098415010e013c209809e809f1574209800f009e001420a840d05ee0c1c18b8087050e037c0c889d901d31d745a540dfa17643b481981b3036e3fb47c78a51067a61e44178819234102ae7f9833d2195028659b83f31635027e0078cf7009f104c206804e813b30cc8774005881a105400281b3266201de8769197219500368e19100800b027c2098415081a02ac00289e72b62013c00790bb25aa405488091a528ce0b6c05083c71f7a41c40ce8f8f2a8a037c006404f8aba0272002c005009e0774095830d0156027c2098415081a003c85d833d01d21ac45a4808700ee1a840fd40e9882a104c007804f061a0c1c0f48cf6800b0774055809f020210542068451010206d485d95cb21d6439c871838b000a3e3c0db90ec809f02ac20a840d2176104c00880ab013e104c20a840d009e03d419e8b36809f027c19e815d009e02ac20680e901e60424a62946720e200b40f58251278e4054931882f106221744449527072e0a1c2f592ae82130cf40ae908900ee093411b855d28de40cc528883111120e5c2f5891081e749a48b59089046e2d12074c0ab0826105420680f4809f02ac04f8413082a1034074804f01e603d626d808700ed03ce19e8b1a81d302ac20a840d217502ae2098101082a103405580e901e6004407a855d278e009c08f80db078a42048178fb9075a0b3458f40f5881a105420980ab01d203cc07a40f988a2433a07ad077201d03cea33916b2b6249a4075c0d51a0503a62098011060e0c4418680ab013e104c20a840d01d20cdc043835d148e07a43bb8e2301d628f48078379210207ec34f8b730dfa5ff44e08b6481d30c1c055809f082a03a41a0906d01425be4840802d06f24f1c80740e9860e104c20a840d01d21f740598b032b62488cb7c819d20da0a447c440e988260c1c5a593d119ed02ae04f8413082a10341b680ab060e013c19e80e901e6279cad892232df20674581900305223daa079c415082602ac04f804f067a03a4183831106da0794079933322ce45943bb835d169216046628cc9198200d498a40f381560c1c027809f067a02cc1868415082607a41ac835d03ee03a41b6840d277e09040ee86a1025503ae1f8969281d31574a37808724464ccc059cb3707e22d2a055c09f01560cf402740ab86d60db42098415081a02ac4f395b117c2519c5a5945f0aba4022055c413082a103405983ef25b249a458d916b015502ce2098415081a2cdc26d80ab810e4efa04fc09f015610541b58fe8813f3f842068fed013e104c20a80870142104c007809f0aba3f441d684151fd210348d283c706b23f7419d8b36815710347f640a1a98a0c1cad9409f881a3fb47e7841505e10076803801c80ef01dc80a409d878a0ccc9e340978f061ddc2d28a70810f4cc405093c680ef0dc4844406996ea2f0c58c88671695013e209801080870324159914d1516121404c402f87d20042012c4f105cd0076843900720260dc485c40178f4e03443e54011802e003c04f904c801f007486d800f202200446f5857921ae081400e90db001e4044008857921ae37ac08480168023005c00e800f202200447f581532972437cc1381a1036e40c47c680eb01be43647dd8659090a025a00bc01d21b6003c80880111fd6042c01280171f7600bc98690df008616bc0db8f8d22921272021c00f202200447f5810b02a604b400e90db001e4044021857921ae009401790d90c76438423d80111fd6054c01c804b1e2a20bc91f804f216e04bc126825320de421485081f30d3213dc11384f305a61bda027c00f2022012c0088feb0072054c00e90db005e436423d882f247e010c2bc90d70ada00949868415000e092c034402f802e3eec00e90db001e40440088feb005e013c41290d6809f005c0128639003a436c007901100223fac27390e11bd618f482690df02060764a5c402f804a007486d80111fd6003c80885b50b7252e200bc025003a436c00b90e10c7643640178475045100be00e90db004a005c870863b21b203e486f863d209a003c6f5901100223fac0a98039009600bcc1384c1297a013cb3184230ffe59dc86b402f803a436c012801721c218ec86c80f90c7a41340078deb202200447f5810b02a600e402584eb21ae01dc25190d5009e00ba03bc00f202200447f5810b02a61202027c485010d005e00e90db002e009400e84f921ae13bc86c930d21be068407a9031036e3e340278489009e009400e90db00223fac0079011010e042c0a9803900960254406807708460bfa043c247036205d402a407780725bbcb44404f803a003c80880111fd6) (ReplayFast.packedGroup 6 0xdc0a84191830200dc01d8f7906ae05442104181837612620bbc79713f5055e30a9174824724fc4a6912881f723144649115127e44a204bc6052c7902363978876810f00c413b8087011a06741e383c908161b72046c087006209dc0ef81e5033a06dc9e383c707920b441fd877722c613b468b910c810f00c4043817701f609dc0ef81e5033a4a8c1e493e1012e1772043c03104ee021c0ce83c8810f0794018832b033a488caff849b00fe09246118261202d00c613b96f1010e055c0c88183030200c432b8616806309dcb789123056606c40d4803129960d5404682010c2d00c613b87d107921e1409181970ba217642ad82010062570a0d4c7c7084106060c88157035206020d8c7c1084106a613b82b32246055c0bb819106c6624c7e581e12ad5060e0c982d082af09dc89182b302ae0d540d4827722460acc0ab83550792060cc4996f103da064c48c929882af10840c1808704ee5bc489182b30dba0f240cd81a113ce11540ab41a988160f0a0c1d12305660984246827731261af40c196f11f9a1f440c894cb07860f240d481e32d9106a62b392bd035207e421041a9832e035401f41978bfe185a0c8c08723de021cb55819b0a75021e13b81910eee0f0c9cc83c9010e624cb788fcd1f961084ad281e5032e1c1c284419f9c3a129a0c8c2773126448c1598fcb0322067c0c182b30a7608545218137034e066c0c781432de6144a0cfc2773126448c1598fcb010e291c0c8c363075e1ae2043c2772de2448c15987d124ea0d541e183c90816067c0438193031e07340c894fd042a0d4c0a180c10c2d06460c981a8810f0acc8918fcb04ee5bc4c49818324ea0d541e183c903224d8c3d7808708fa5fd42d1408783060acc8918fcb1f9a09dcb78989324ea0d541e183c9033e06443d787750ece102c3e8819303be063c0e681a929fa38dc10a80868353159c30b419186aa4e64a62840b03220eba0cfca0102e20e9a0c8c7ad289a159c0c2803e83073f2c1fd8182830f157499881cc830b064c30b4183b0864ed20bdc173091e01d20baca1516dd05a600c921282bf4e3c5e6415da7ce0f5a0abd83b262e2dda0aac1e7051a0e941d182b12cce054e257866682a306cc7cc414b8182198a0a3cb19161e188458641418f5e290a09fc93f11d6250c30d87930b6e4b14322413b8c6e4432099c6550cb20c3a097c5f900dd04b6a3686670081045e29397fa81ff1f6458c40a987a20042053c72f014d021e21a803280f70e7400983e709361082027c01307b247ba00ec49b003901162ab8434803b013c00e87a3245a186403d8b4f16a2262c022407b803a013c97983ed225e1aac8b3807a809f013c8978013079a47bc2108cf7184203fc08b404f803a4bcc1f6912f0d56459c00983a508420f34027807b80f62c8c5c78b6504de067a03dc07b16fe2cac5b68709101d01ee61b87031642203c5b1404f969e2d4461b8b5880572e444c68b22803b446c009c01300324bca009c31b000a0c7440a8013009e00740548376803b0c5c18896cb0af6021c00e804f000a0c7418d8013062e022c30b802b080a50d40c981c305a2525cbbd85fb0d46576461c402b863601ec06583dd06220c5c08f808700561aac11590711fda42ec19f9312823f0fb406583dd01d626846818b1d14b22d32043c31706225b2c00e8005063a0c6c03d8013037e013c0d38617019650d41689519062208f41d485e9037a56d440a87510af6021c0a881731eae0104023936f1946044c3048187108a210c41c884b027e32f41b88fa4805700ac09b857a80570c6c03d831707ce00aa062c7150189045e1ce8c46810f13f40434115a7e62aca05ec3eb017903e63cf823281eb115ca4940f3817655ba06ad1f504b611ac05d87350a120ba411e87ad254e020cb0b40cb8832001420d40ab8fba0c22051c5491bdd0286adb8de8810f03dc70d40798f2a283a039c9e91f71007603d801d00e6021c18b80790d564daa03cc005063a0c6c03d8013009e00740398087038e106c188840117ba02a41e0937500f220540ff81a9187651c4020402b8d5607a200ec31d062e0c44027801d0d4601cc40a80a10196525c38d802b0146500c61c40a19e1646a438883e707ba205439786ab0efa31445f6401d8622007403cc6a322d5007603980a100f6001402781c52c6e0f9c1ee8405079a0c7418d801306221a8cc03829f0eaa007403c40a180e6021e0b9857a80f34c5c6908d2918c232d46898d390686187c5bc4073800a0c7418d80130eaa01ca009c07900260aea03dc31d00f5013e18e804f00f71ad4029406983865a040e6404f809e0c6c18e85070eaa1aac236828d06220c5c00282f700f60104034812101aa02844d08b4d11fa2d6203dc005009e511a039d46d0081013e18e831b0a0e110c351831131ba1d443aa874b0dba1e9c355831708da555440a804f028e029c03986f50a09013e18d831d0a0e1a8c18898dd08861b74355831708da555440a804f126250d403d83c100e7327c0ff807280f70c7418d850708865ab4027891b286a24c43a888150e960c4405384050eaa1b743d3828d0792546437a82830ca600cc21a93b71b61013e18d831d0a0e205418884430d5600142cd817b2b8213cc5258401193e0a0414181330065003e03d8bc2800b013c20981dd010e03cc00780050219))) (q (ReplayFast.packedGroup 6 0x2d4459d92d3172d081e199803281ff2e5c07f8b4a83772c9459989a9165d06a65828b3516a22d3c7038b58832f2c7c5998b1d25a62c6a0c3c3fd187900d60dd8b368007081c00181a91795000e0038207006a061c001931f032e0be45868fa705dd000e5d08003012d065e592923705dd061e31c8e24806b15b4103862d032e025c01a8186840f1cb43378ce5040e2e245bb82152b3e084210ac6190c4e4cbc5c5421196ca1c243968b51267a30f41db888b16760f4c1808b0a840f081c10a959f04210856396866f19ca1864313835f042a2de49de8b98842b16cc3c991090ca215bc3ab4211840e1cb43378ce505de319c10242078e5a19bc6728ba3172a2e1499a893f040e4e6cacf8bc716e61e741938b5e840f1864313932f175d081664c8b7682eb05d45ad419787f6065a101cb4b07aa2c6201ec3d9007908069d48ba883ff2c641108bc283f70a9c8fa846b0c5208420fccf9b0a2a3f220fbcbb103eb2da45ce8b5483e70e14a3141f19b8e2d620f6d0eb21de18f482741e98a8e379a0f3c4a10e7a0b0a0ecc7cd192a149c88d83770a060c7400c8483010a032a081d747020633fa0a8c72d2ea2190c0a88e51063202120a8c1dd0e6e05420e5c3f12e1244cc47941c5a22a4f3c40841bb96922a3459d41b5836a2ec40dd8b87035e2e5c62086fd0fa6250c401823903260f7430882d10082329430c97ac8377109c62041b78e7a2c720dac1af0dfa1f4c49c911531a218648c4893f11d606d40db81bb16a23b8c4b289690e7a006c5ad987523260bba0ddc1af231223ac2f5877330ea0bbc8c98b64836f1a445b441b5927244548c483ed31a2186449f88eb092221445aa93ef2e322cfa0d7c6fd036a2f3c3e98939222a06bc5b981b7175e495462141b7836a2f3c0d48bb90c3a447492441af8dfa1f4c49c9115036a06bc5e741b5836a1cfc37e87d3128249840d49333166210445e3898d16bd06d60db81a917722e8c37e87d31272485c49f81b516e606ec5d7854b24b21b4c6f38b5e837705f426841b783522ee45d186fd0fa624e48ac9217036a2dccaea8baf036e61441fe8b5f12022cc20dbcba30dfa1f4c49f81b516e61ea45e38b5f064e1e745ca41b58dfa06a45dc83dd07f61f4c49c81b7242e1ddc3d583c5036a2e8a0dbc3fb036e596c5d141b79272485c1fd83dd03522ee40da83c516be0c843d098511ec22eba0dac17d032657545d741b38c320d2a0d8c493199e26ea0d4c1b103522d242de8bcf28224bec5688b5e836316f45e786fd16e61f4c49c9115035f32c45af41a9835216f45e78b7325a62d7a0d4c5bd179e013c1ea8b17066a0794a078b8516be275c598419d949600ca0cbc1e5124d064615190bc830f0794155418183ca41f2021c71901920fa40e481cb03ba00140f0804308763f3426e848500aa086c10e962282df061c149415b801a2d720a8c48d020601520a0c6cb10f60dfa097d4951629046623d96ee822f220c1cb410182b65a74b0240cfa5360e0204bca6b16b9023630f8ba280c30e4c3e9405f8ba2159a02ec3d5009f0f74008403f8c5211ac2bf98490b4654742ba403d807e013c011815300ba008c01f803d20ae0cac1e4804f02a61f448b18a77011a5a0201fc03d091e013c195802320ae0f24374809b0fa200fc1ae96670b1a38dc990403f82e65bf40b981a70bc61634331403d807e04dc030803f06560d6c0278023007a0f240bd805e80c30c74027803f0046136420493f3091e017e0d3866700bb51b48b1403f86560d741b08e43073600f6294838e8047017c01e805d00460cac0309215012e0d741b083990a7e033c01f81930a760f24a8c86f5044a04bc34e8140819f001420585a1233d025e03085330a5a025c09b8054812f0cac22081b3068d018602f803d00460cac29e85330a4e14b40308085148e0d6c0b7826100a902161cd839900a9018630b803e80bf0cac1fd80cb0de656a41cd858a807b14cc195803d0792017c04b844080bf017c2c5403d80be123401e832b00be0a042468283010a0e641ad8a4100c200ca04bc19b14aa097c1ae406180aa087c08b8a4a80bf0e6c02f405d80ba0e8402fc137148d01762218103009d008e245832b00460d740bc836104be00f62998054804705cc01184450656099c91d40238f7a05cc040832b007a4d6413b8022807b017c01e805d26a900f619581730916026c14183c1019e00f41fb83050a720ec40e4405fa7e601760cd804e807b05cc2f382c10bbd00e602e8039007600f47ee8fef012e00dc01c803d1ece3fbc2678ff280bb017c01b8039007a3d9c02e81c1036e47bc8b1405f806e00e401e8f671fde00ec7ee82a308a5017601c8ff3007b00dc02f8061066e04647c4803d1f22054409b89a500ba06d40808f7680c3018401d803700be3de401e935f1f21018608c803700be3e2401d8f7902a20c1ca6293310c0628c202fc05f141206ec0de8011171a44441ea834713722ad406484b314dd017e19b811902a203f401e81af026e458c3d881b5217e414c02ec05d00be0184954411982322e34646839d17710466504811902e206ec09c801122220f540ef89b8823300dc01d803d1f223de4723880506a22464a82916303021a2c08c87a7154506062b691ad22c652bc7c94151832228240c081510842107c1f483dd07da26e46408a4e82a3) (q (ReplayFast.packedGroup 6 0x7042548497098e338c98183e9023e0afc39e8f551b0607e203bc0410086103c202800505ee0f340ce809d1a2e057c31f80770942074c1de860d0a8a078c5d28b7519561b043d083270d9a24e20f1c7210d81027604e81d316b901de1e68d1702be18fc0e98077001a469415a84a10f9e17a417b83cd036a1b0438e83bb2b721bdc14c869f098e247a0e9cb6121d22d4a0ced04f1ffe412412a9062814b004c2ee40818a5a123c53b40438082010c06881d3014a2f2c137819d17262eb4a128bcc8087074c1378405000a334c53b81ed01020c1c0f1808b257a13ec263868f035a0f9c0df8a3d0422010c87a41e3800a29dc040812b19a609bc29186168103001453b8081198e074e188831704de103c20281e30a4e185c0e941e3800a09bc23194711436185a0e9c11f21d906763468bcc830718640c1930281b303640ce419b9fea4274a5b418d84ce07840bc416382c6074c0c6884e8047008c01e800520ae4d549cf819b0816279a0dcc15500b64cd449c921703ca418431c852f0cc6440c30c862901de17d49de932f26524adc2a790232c2256d47f940c1837203020aac6390e7e007405581e5002641840ea884f10e60554830800701da108420f90cb07ba094c952840083bb2f3c0ee8ba300b6349c5ca41dd8a5e02ac0f286290cc504be1e98c0080b7078c0ee812f00b62e2c6338b9883c704bc02d933517162504944847f24de2ea2097c05b16f604bcab38bb104922e640ee878f0a72122410d81e32aa2199c30c85ad0f662e2c4958547222a23040e285830fca0dd45aa41e3a23609940f1421b86be030432b8b8b04360dda124c6151e15086e2d98f4a825f2dec29c8711025d0776bf58bae83672cdc5b682fd160d06c66fa84af1ca905de21086a90d4e07740f0805481ab18e4079846b017603542aa85a302925a6c24b93c70cbd050e064842e824f09ec13f8126825f086c8b64099873a032a02fc05f26a6444c04c812f0ced02663ee93910f2e050a02fc7dd1272445402f80990c324e4492781438f3644745ad86a316b9026649c921700be445449f88c9128222dc1ee85490fba0d2c37f809903662adc02081e5015606c204cc5490fba050c6b880410d5644744fd405f927244541ee824903660264314805e81331bf43908549008219dc90e81771936482c1f6817d01322d6a02fc34b1272445449f88eb03ca46dc292861500be0a046ab8575135606bc8e685ad0b2231b43db8a4316b60e245f041b3969e1e6c900939103662c82124c939222a485c49f88eb1192250445b85490fba2adc9de80410c3207940d8805f095e44740d785ad239a09243db412fa7524cd49a9828f028604ba147cb7f08fe2e0a140c9ab0b0e33e213ac2d9234e54642004245980e09145a4426f894210c20d8c7090a9206c2131c1c30992071a0e6c1cd1b9e070a130c24d1a6d097e95785eb01bd096658a98eb16e109561b68b610c3e2d4a0f4c66903d1093e04580830bae14d2125c5d103ca18ac155424987da0e1406540098f220022123d79322ae5d82122c6cb12960f44368925b226909061ea8010847b1014003423b87ce004211bc63326961d92119c05d1c0108be00c916c844f20043eb418b96f22d3c7af8b3882af200489b8b14812f025c5e540618ef22cfc1c48bae80bb0fec8b687a322c6062c0ab805d0f4601842db85af1a650186582805d0f1a1ddc1fd83dd078a064c5aa870b0c3601820abc77702ad069609f913683171ea43d187ab0eea1ddc3e683fb02ae0f749cc83c32b620f149f282450dc61bac37a8283031600cc117800d044e33ec0d581a1083a098cb408e41034a0c7a117c3fb04570f749e942298b6e06bc707422785e642d496684b682af0feca1f405d8f521e8c3d5877707f650fc02e8157160a30c46168c2f0dfa07ec5eb83ff28220f345f48da70fa907ee11b944a82af1e8c02e8157039306bc5e541578f521eac5cf805d0f56055c0e48c6311ea34ea0e4c05d02ae1eac5d087ab119e2c920abc77702ad01763bb805d02af0f741ff405d8eee0feca1f87ab161a1e8c0ab87a90f561e345d181fb044e072402e8cb6844f017467841fb80ba315a0e4c66b046e2cf41c48079019f0c8c89b84b1127e52e4067415787f64e7c1ec802320ae00f420a80ca82871c44314868f02ad00fe0fd803e82774d4c4de8ad0815f38249f68b1e81570794216409987965dcc1e383c50dd60a0c199891480871cfc30c82ab0082010c6698a770cee142c58c86fd013200446558a2507ce0f740e0893916662d2c5ba80af04da19d42f68909179203cc8fa823b028502661e683d501322d2c928951905822ccc5b09849035e233c5e4409981d2502c62040438c324c7c0208bb1027602ac1f48011045216b405d8bab008651c463692e50bae175404c861709ca48646dd404387d2122c11380431e7a0722114c04119a6089e30b93eb164e4d4c49c911524022d52055cb0f263e2ec4113801107a60f545b48b3f24a2546416080aa844f2ec41f383dd167e08965b492d316a904ee98f8bb10e420014003813b161e0be4593925116d245545aa413ba63e00145d8861907d2021c5b4897126a504c6981813a80db01b419e95150b8604c210fc1e502a5087626c831715ed086e396846682f3123c0bc8054842b0f8416841278f9e049c157421196ca) (ReplayFast.packedGroup 6 0xb6409a8359026e052403940cd80c652041fc96ca809b0fe425c8405266201341e092e918764e52026c00504c6071c38d813325ea53c201ec85917de0cec14891850169009e08f806301a21014008801908120fb400282f7020a3dcc833802706220fe416f815b1f5e0514066900302ce0532013c10520ce03447b9811f00c610140088019000a10040ad815d063a00f4013804d20060dc41ea8b34809b001401e801302b60414833804d01a20584031840500224cc47ee833d169204fcb0c90750362329403683e2804f1cfc0268ecd2f3204243a980db20523de483980271fb200dc8018a11254641d20aec3ed05ee4e540668faf01ee5e6406d9029004e3f640a49002819b03340a2900326624ba409f414586e22d745b0940d0e161e3c8e8410581a20584031840504ae0b64a3381052a325e647d78145217a4a547bc4145880a0b6420484db045a047c068801100320fb4009814505ee053e37783d5163638b4394814e820b101416c840909b608b408f80d102c2018c008801907da0bdc95780df0f360414009814504be2c7c39497b5029f09ac8d7414587aa2d22082c257045a0bdc52690bd063e3ebc7bc810501260a2483996cd13de46ea08fc063080a004400c8409023e0ea40a7825705b249aca33825f005a057c009815d149a42f47ee84491d2a05120afd6031691056e070815b02123eba0a7d06701a2018c58283712006047c1d48063080a00442049331029b0d6467b411f80c6034420280110032102408f9067160a0dc4801814d07f24cc41ac8fdd067a2f920a6cb0506e2400c0088401153e4cc47ee833d1605047e2048257080a0b64935822d01a20584031801100320fb40028b0528ce00b408f8fdd02ba057ca8c9799029e05320afd73717c905760098ce0823f0cf40ae8bd117e6042c08792010f364a72031c0d1080a004400c8409000a0bdc1438313060e0c5c08f83a904ee018c02c8157029a0584070815f0312519c13a802d029e3f7419e815d29a6042c44d8897121e400c40c884b254605240a281db20ea022c0d586390c825aba0a7c0e1029d0626070801107da3dcc8338189067a3f74998900306e250345ae8b610f1e062e37e91d083130ea4143801107ae225c425952882bf004401d833b04a20f5c44c888510b6202c1cb821308de1ec433c86c2829b00447d7833b07ae226442d814d28ea07ac5ec8fb282af004481d833b07ae226442d814d28ea07ac5ec904080c7047c20483a9062a0c1c14380d1080a004400c80052f32036c084827501223dcc0ab806302b60cec1eb92bf11324cc4442885b072251d407180e71efd056e81d80e71ef1055e0ab815b20760584b27415b86760f5c44c889b10b62064a3a80b51efd055e5f78897016a0f5c19d8f78829f068c0e881890289053619d8251041505167d7979b1ef104fe8148faf1ace3f7208fc30700321002068c409000a412407580d11f1204247dc80e103a221249498585205e06ac865410985be57fa068c409023e403c0588405000a4cc408480d10385047e2048005209203ac08d8849108200640848fb901ee5e6416f8bfd01b640bc1d480911fbd0426204800520924a54075cf6326625b92068d7991f71033e12e819081131bd437586e3098a022205dc0cb0086107a052d3030176632204ec0eb021101de0a287d280c32dd40978b188087027403b83dd00c201240218311062e004c30c80a517be0f9c1f98244814b004c1888619079a29640e58c68813b01843c7807707ba01241888317001a010c30c83cd07ce4c4c1a1819680ef0f74030804900860f3430c8013062e0c4458f8729160e62745b9406187ba0f9c0068b7500920c5c0068b19001a01241888b4b00260f34901893922b23b8caa54049801a010c30c83cd0092018403b8227122d01de00683bb0dfa5522030cbc5179a47a492740498092072434f80610dfa1c0c5df406187d2018402481c90d3e0bdc1e68077013a029497b83dd16d902964a088fb190902761ee8b7080ef0f34030804903921a7c17b87d5128223ec1f38c85168e2c544338bbe80c301240e4800d079a1a7c5e192f7127245645b0806107b60c1c1f28b751b6e065a030c2f700c20f745ba406196321a7c5e185c907ce0822024c00d0082010c30c82f7079a1ec41f483dd07ce42ac265911d0e0206d402487d50bd254fc10c8b6116ea2d2c377813f045a0054067404987761bf436c97151791003698f83cd05ee1014934804900860f9c207804107d20f74006809d00c201da04ecb470db22d12030c793008216dc1e680610f6e431c49690d302ad01863d890f107121b645ad400d8f6249a43e68619000a0bdcb5e8dc1150e0c748b58633014a00340309147241a053c1138027271224b406d8c95013a062c1c4932f167902965a98b55160a069459a404980920c448b381c88093101493482f7079a0124009823316622d7c5e389ed16e501260e4840524d2103c02480d121a64f648b5815a80930124867409d9f724124840902f21763d8c166960c812b12f4bbd4043880a50b4021407797421b645cf4043881e0014021804100ee004c04e80a519a629dc0df81c11cde02e44b6905d206e3d2c04a875315d23f12052c043014a01da04ec1ad0bba334a03bc04300ee01042078405000a2a6c90693d9029a334c53b81ed257a)))) (q (q (ReplayFast.packedGroup 6 0x3d74002905b062e0a1c7d68161080a00440128f9d067a53044418059279a0e5c23887b129863efa012d331001700dc013802905460c1c143800501a245e4204802520b6002c7bb86711f59002e1518287197a21240058f5d29e60dc401e400b90962fbc4248835016a002c0498a97298a01ca012c02700520a9415180390076039c3fe8e47004900ee01380290546001401c959d052e0a9475c8c4d20b100e6bcc8037004e00a41518307050e03442048005007200ec7bb9027022657dc9468a96807300e47b78fd9007b53147bf4039997a212c5f78849106a02d4afc800b152e0dc4a62902a806f009c01482a3050e001406891791ffe3dac07381d110962fbc05a95f901263fdcbcc8f9e805300dc7438039004e097401480471f3d00a600280371ffe00a47b580d122f24a5201bc039004e53140688037049a019401e80390052009c7bf96cb2122012c7d98cbd0126212c5f7965f016e1254846404b81a200dc12680391db6009c12e804781ee0c7cb7680a6806f00f401c8029000a03448bc802704ba10140088037272a4bd418f937701ba011c65e884d110a01341c84047a2f20dc4a628f7f252a3eca01bc03d009600e4014800501a245e4013825d080a004418e804706e253147bf803701ce32f433e884b08de20ac02a92631fc205cc84b847b2d964242023c03d005200140689179008e416c031923d0721018e2028011009b0f545824047804e034420280112f32011c1c883372df2546406f40479102221441a884d0fd6046c7b7403d807200a400280d122f2009c12e84091d7200ec02380f72f320c7c8138113007a013438780a6809b4c7419b9270807b093401e91992081011e002802701a2011c12694c52081011e0028f7720b65b2c82c8fad0126012c01380d1008e11cc23b905520a610a4a684047806e201c4048bef066e597c9af9052807300a400280d122f2009c202801108120afc1fc82d905be011c01c803b1eee41047d680df049a0cdc1c89043110100e68bc803900e60432023d1791ffe3e7c7b580932d9900e608696cd06e2024c7bf4029800a03448bc8405002210240268029057e0fe417082d505b20b7c031807301c200e402383712c1a3444b66902b0016068c5fc8fe0808f016400291792012407c1268e8701c20744b66884f01225a5404a9018807345e40238e870071011e1b88edb00735b340488c028053013401380d1080a004420480cf021200a403394c500e65b2c0708013000a011c1b89091197a212c426882b24c63f840bd8153212e190401c8bb907160462023c059000a45e4804824d00d6011c0bd90231f9e06ac19e8c131fed01ae80f95d30d124062033c027019e04240148013009a001406884050022019c7cf80e12d961a7411f9009049a01ac69b8337067a211c7e7817b1bea458a035c005008e05ec8118fcf03560cf48ca951680cf009c067804d01a200a403381a32d9600148bc9481020232f46858f9c80cf033cb6594812bc2019c080817b1fa1019ea4095e1206a033c39f800500ce0cdc81b8ca3108e12a40b14067a9021a74af0823f2056328c1304029802610142048005263a4dacaa0817b005253ec6fa81bd026e458c290946c809b00140689179004e10247ff803b00c6033c0848fad009a068c8138113152e20f44448067263a466419b9041049a0e42033c0d1152e20ec0138005007a1a24b65905314c24162026c027019e03442028011081200140264063880a00441fc810c809b3f5c6be810b1ef600f612690410d3a08fa01dd4d501c5009e068840500220064204800500c6009c75c903b0676094401d806700d600f47bb804d1fae022403b8fff0216545c071825705b2519c8d28243020a42f4014872b20b2025423b9052811300140138409080a006406880630076019c035803d1eee3ae482e847b08f211d482c905320aa0224214868109c101de0688405000a009c204801900c600ec033806b007a3ddc07e846f02da034a026c005004e1024202801901a2018c01d806700d600f47bb80fd08de3ae403b804d01c6095c16c9467234a090c0829291217a00a4395905902e60254802404d800a009c20280d1002240ec19d8b35000a009c204840506b60cb45ec807701c6013203bc005004e1024202801901a2018c01d806700d600f47bb80fd08de059c069403da0760944008833b052200f44418391072e1ec40ab83a90bd6170201dc405000a009c204803b06b60d641968bd900ee4cc40714077807601360138005080a0044204806306b240ec58282911eee06f4830403b81a210140088005004e40ec19d8063003210241f682f700762fcc5f181570f360ea412f815f0026062c5f8403b807610140088005004e40ec1488f7701a20cec75c8063081204247d680e520b233dc1fc804d020a038c59a403b800a009c81d840500220a447bb80d104a2042402c9061035606f481381111fad009e06884050022009c19d803b019a09440b0806300320fb417b81d11096213442c888507220e5c3d88b4b160633dc1fc8b1b029e4804b0a894b0cf2200403b403b880a10241ad832b0032100416f8059019a0344013825100760584202840906b2490423781370255033603180cd05be0424b6587fc820b12e412b91a5187642f2066c0e100c61014008801908120334200810d19ee) (q (ReplayFast.packedGroup 6 0x2e8401c8939222a499c8fb861901e62f1201cc02d006e2f345ae92d3168e0ea4305832704b24cd49d48b8304f22efa016c037005a2f345b88b5d0f3648845d680391296200499a8427170500e601b8bcd005a2d743cd9221175a2dc492a86fe806f00b431c8b5d006e2f2c04b8ca50f2a0fec1158a0b0c322eb49a389c8806f1ce45ae802d22ce1e8c1a2958b165e605498f83ed00162dc45d68ba106164974c1583cd039e47bc5a34033806e1082016c041005a46d41ee8bcd05722eb40198bcb28ba017c5d04033805a0f7415c8bad0a9246d45e683a903ca004c5ae8b470f360c8c019819f0d9e1b1c05183d51aaa2c541f683f50ebe2cba019c1e5004900b65b8809700262d1c1e8832516ba00b45d08d0104962eb45e68a3d0a921e6c8af402da1f25f643368bcc80530f9c04c40278c6a0352009c8cb00163242006c05d07f64f72002c02d0026001401c916300520034293946c801b00a400580050072004c0218027001a00b4188831b063a149c05d91630e220484b4d803b02d605c477187d12b623254373828308ca0aa4019403b958e117c61c95ff1bf900a601c8043005100e601c8027805a1c44188831d000a009c021853903021854333913d01b61c4439791c12a8e24f4214869d2ed9009e008802d063a002c00283cd0196009c29c861500aa199a013c00b079a032c006802d0622004c00291630bba144c3098637260607b453b85210a6e13040b88ee32b6243d4013400d805a0c5c009800b000a45b400696bd22c6177479c823303b233da01bc00b019500b60168013007a458c026804b001600dc01e86170c5e124201bc00b006e012c3e88013007a00ec3ee8317000a011cc0c819327e20f14bbd876f0eee070c0ca80ca809700b4009803d22c600ec188800b000a015c02589ca80af00b4009803d22c6015c30b804c80af00b4009803d22c600ec188800b000a012c090862f0bb900b6016852d00e9012e3ee8ee2805b00dc016800b000a106c009803d22c600ec3ee8311063a022c10e86170f9e012c033403d806e0c6c02b802d0079015e01b8029043d011e30b8512807b00f4158403b8076011c009916300165af401b8317000a01640318057005a44e40c29681003227fa02bc0650026458c02c8063006e002c06596bd062e0c4418d831d000a048453b85fd1dc650c49f890fd2ef6015c03440658026458c02c87cf006e002c06596bd0622001438d806500d2019e0f684911dc5019618d84d680c700dc00596bd062e03d400c801080b300dc00580cb0026458c18e80050c2e0874296804d800a00dc18b8e5502f651b2023c00b00765af401b831b000a10cc01e82b1085a199a01dc037063a002c002803b008e14bc065804d06be15d402ac48f04e1013601b8317000a39540bd8666808f004c00280370bba011c289861722c60c5c18e800b019601340408491010a4aba026c0370016032c00980050bba011c28986170f9e458c18b831d2d02012c0908ca3075a0134034977b27e22dd2026c1710a822f0c5c38bcf174a5c945cb404b806e0c6c00284d70e3601a2023c01322c600dc18e800b000a05a406586330c2e51b4296821c807b002c0658317000a05c40d8403b802200de005804322da00ec01b80c103722e1a01bc00500260c441e6804307ba00dc01d803d0c3203040238d3d068606e4590404783722d8a01ec52f029500ee0218039886600142e7403787ba0f9c0098034805b002c0028125083500a618d831d001605e406540278622002c002831b063a032c0f6807d28ce066c81240258ba218a415540198c022c62005c00b080a004400c840907da00b4b0c802506420efc9ba86dd286a132c183911d21560f4c0da8b6515aa3102012c00b005a586400284052662009c00c840906ba009418382a3080205bc03f986b095e185a012c00b005a4ba4041800526620344b0c84d5080a00e4013825d002233dc9ef87d107f200a4012831f01c206c40e8804110924a4c01d80371876138cb2a80b8806f002c2028005004e00b4b0c801119ee0fe401d816f266209749748083063e06c4020811d14ee3c9c01b403b83565b2c096402d80164cc401384050022102400281c3054600b41ae8cf72a325be2016c00500164cc420281c70812009c0e182a3005a12bc020825d002200641f6938b0dba279ca1a90ab021a132c38081b5073e310201cd7990212070a014c00b266200e400592e901060064200920d004e53548fa80290546033c92b96848053101400880d1000a002c9988fd7067a1024523905d00b2009ca6a825d20b605bc014931d1816028201cc00b023a009ca6a8019080a1024002840125d248349ba85971e4e291c1e0808b0b3a1e1401c8a370d0e05bc98e8c0b09861cd49834039803210040c780cf06f653ea01bc01908020d7cb40807f06f60c7a016c16d25463c7401b402989aa4104126868920a6460423c95aa804b0344013800b29aa3ecc12680051f5a0584012825d080a004400c840900724cc420093111f3a291c19e96f9005200b49518fc480735b2ca404037805a5be2014c0590d123efc23c85632b55009606880051f5a058402c800b004e09742028011050e0c1c18a82a320b63d74a628fb3049a00947e0948d1f8a4cc47ce833d279a01b4a6085bf022d00960688027060e53147d9824d0546) (ReplayFast.packedGroup 6 0x8848898b0e807b00b402087dd223a00f4027853b274e05f41f688e2809f50443ee911d24422d445918b0b07ea1c2c6ef403d8fba4474017d22116c900b63ee802d005e00f46dd81f6807b0104027802d007a01643eb893900da2d34191879b30ea2d9c30f81c50a8e2d92036c04f064a0104969802d007a01643eb89390fba61d45a987990c3e07142a3821080b300f4016804f00820f3468883d100b22d8c03689a931462d9a036c0c90e32620c0028e0480b31f3c99a8939222a1284c3a8b6724ca0bec0488729163d00f6016805919ee00f43ee87d7127244548fb809d008200f4027802d00b233dc3eb8939222a493c03684a10f9e186439282fb0f2e19ac39e806f0dee1be403a8b67161a0c94c3e812f0a8a33ba03ac02d00b233dc0369139227606b400840498e7a1e5c39284590d2608b4176800500920042037c4a10fae24e488a924f0c324564134827b04fe01bc0be807516ce174c3eb8939222a493c30c84a104f609fc037893f169a02043d38bdb16e502062a898e12ae101b6016805919ee00bc0fa4059805e00b40278225007a1e5c016804f00b2493c924894b000a200499a87d727520f341e88b6d05ca2d8a02cc04f07d202a402084a10c3e1f3c01e802d0fba2d9cc518b63266a16a44a088fb00b2553402040598122027201ec02d00b2013a017c02d009e19dc0178cf7044e252c927803d00b32dbc9698b5a807b33dc3eb8941251200f4969805903e22c1201ec059036500be020804f005a19dc017803d0fa624e488a924f127e23ac4a088fb1c1a0f341e88b6716de47d412d805916da3c7c19d8aeb16e6022439083290e8a2d8c17b814280b301dc34f8f5b035d00f636286c90e061c2437e803d079a0f445b68b6300ee020c06480812ce2024a016c05900da013c04b8b55009e01b402c809700821f7433b809907f249440be912b1b5200b488e40999c1a2d4c1ee805f16461ca4582870b07aa487c902817d0f2e0df45ad409787ba01043cd80970cee3834895817d24a2546405380991649029e3cd912b13f617bc1918c350e5200f41ea8b0a81332c048e283d50e4a3b1204bc3dd04822c3a02cc05900da2d5433b807f012e23845a740598f36016404bc27707b601b43e8807f03be4924002806b01a2032c053809902fa50fc10b912b07da02fca14405980da01043ee86190cee345c1a580592402252c400933500fe2dea036c04f07ba49540c9842705a218640368097169e5114584870b28e5025e3849335127244549278097240251cc5918b01165a0fb470381151655025e9278b1d03522d6ca2083ed022901b61ee819305a2186492983ed00da1c242d4942928e62d6c3cc987516a501b692983ed04720f740c982d10bf6109c92a8b4f16424804568894f019e4984036898d1701013e0598b1b009e2cd4900894b1002025c03f89d71671025e8898b02809f02cc58d8729009e01043ee856b012e36ec90e8b3a812f013c05987dd0ad64c4c58d809f13ae2b4404b8b388167013c3ee804101fa33dc13993eb013e2ce40598a65167e2b4405b40fd809e0f349118b3502fa49543cd8b3f0cee44aa027c04f166e2e7459a404f81fa040c0808b4325ee24e488a804f169219dc9278b450112482c59a41018082013c5a48b3502022e7459b4101966a1e6c07e80830e4204045818ec50207495459f410187b61c5c24f40fd96362cd48f49200809f013c0f740f796a663345aa40df97922e943ce8b968147079406f4075864a34441da4065800a01d4051402d80ca00b2013c73f004d035639f80d480931cfc02440f5837200b2079c1550059008e011802c81df5af40164005800a00b202dc05b005902ae055802c81cf1cfc11440e582a200b2071c1030059038639f81ba81bf1cfc15540dd940a00b206dc2950059007600e802c80f701ec01640d1945e00b2067c50f00590006000802c819b083c01640cb82b200b2060ce39005902ee352802c81733c6401640b799a200b205ac2b70059029e22e802c814719bc01640a1885600b204cc2f50059025e552802c812b35c401640939bfa00b2048ccdd0059022e650802c81131a8c0164085a36200b2041c6ab00590206492802c80fb446c01640778d3a00b203ac72f005901ce396802c80db1cac016406b8e2600b2034c70f0059019e297802c80c70f740f28033004a599c0234057832600345d88b9702fa015c90789bb1666245c5c383350daa2c6202bc193001a2ec40be8b9713762e1c34787152822003a022c3dd008a50fc0338010808b0f743f180cb0ede1ddc3c1867b00ae0e943e88d6d008a10740088063062a019e58d83d51601018e1d1806500ba00b43f1831f24a601fc0318b32808b0e8c1d281e503c2063422f8ac7008a169c7ed8617026101961ee800509361072031cb2706522c8202ec05d00c60194c2a8b2680cb017c5914063801a2cca02ec00d1666003402e8b330c422c9202ecb27164a187c79f804080b3187459340578662081a012c28d004901560ee81c8809b064c10a4045894a0112025d1372b0224e2023c1e5043e0f74298852b00a600ca01ec61d0fae089c49c894b242e19743f0402d805a2e4a01dc80127d2248201cc5af2f7e043c9048bf911a603bcaa7403782460714491893927d100b601b8bcd005a0ea45ae860b0f360c9c56685450a8e))) (q (ReplayFast.packedGroup 6 0x21c01980b9070a0fb49fd4029801e2ec2013c00101522d2a00cd113275207fa004c001004e002400c8b7507b2008a00cc3a9004e0024002800107ce004400c806b274a02f40148e091a1229145e14029800a001c599840101760b24a15841c804f00a40068009004e001403b8b6d07ce03945838011000e0a2c78f40298012009c3d4800527360f9c072801107a64c7c30c8b0d000a01f4c0a89d31611009e98f8009003a0014020807d004e2e8c5c28029175e186c9de8b948053002400e8027178e134431984bf034e068499e83e70ec20e0c4b685dd212d009e004801d001a05d400480270082001403e801d001a08143ca8005000e1c2499a9585128224fc4a185c30b6e171493088eb100625ec4bf898d164a4f2499e80ed01e2191a013c009003a00140208b5f263e2d4c230892d00fa200499a8b4e801300b4014800d26a6002402082ef035e24fc47580e706c90026016800d005200240138cd90f56026c51d8d9b0c62020419684690461009e00681af2cb600840ba81fb030d0026016800d005206bc0209353127e23ac004965b0042009c7108174801300b40208009004e596a004c09b005a1514557854900524d4c4a088fb24c206bc37e87390c6a0a140048b90805b00a40d780410dfa00045b0899d133206d488e9353128224fc93088fb11d600b42b6802f17920eeca25970b18da1e0407c8743046a05941b385c30a3245a4a1e854d100d00be0148001036a44749a9802f006e45842a48b96806f00a40008b61036a447401687ad0082186406a8051188100be014800116c206d488e802d00821bf404d8321064e2dd41ec83b9059603540be8b970c32326a016c1af00824d4c49f88eb11a617a40008ba52606039c2a58f61143e0da42c14029800200a43768b61174a1e840168b75064e2e5c9a98547127e2834451402d80525aac09486ed00022e940208b9726a64e1c56d4029a63e00a43d386fd013600045ba8b61065650441ec96ab00a206644f18b3303464cc41f6800b02fa2e5c5d88c9b241e1864052886d00621dfc5e4402980020ea4014802d26a6250449f9289263e2d845d883270a924fdc5e4869f23ea1a9c5e1926f170e0e7404d8017049e00449d080c7003100b698f8001172d00a6000867316c2026c36f832f065a0c843d38673075200049a9893922b244e40be812f163200a44808b328053026c0008e09178600a4c3a8bc880534d4c4a088fb2512007cb54850b086e036489c862f0e7a02b2000c041005a026c017800100521c849a989a9128224e49309115196201345a9877730ea44e43178b5b01021e5c9934029800200bc0168337008200a4027803d07522d445a9810d160a1e6430f85af14ba151c38596b7007200da01ec041005a00bc0008029009e0ea43e7806b00922d445a98b590f32187c2a38703007a50a41d58036809f0ea43e7809b0fba2d440278b5900b21284c3a809116b6027451c4059960a61d489c8b5b02fa23bc097810716bd013e5a883a90f9e1f74024810d0fae24fc4758083223a4b445af404996a21f7404180a1223a2d7c04e8d8e807b2d6438189a304fa2c72014c02900020c9c1f883a9005e1f3c01687dd00f663ac8558279014241fc4eb8c3c80530004020802d066e00f4014887f16162c3430f8048807b00b401780010bd60fc41d4807b178228e4c3a81748053000402085eb075200bc3e7802d066e1f742508091080200a45ca82ef011a0122000c03d169a00bc016809b00820caca088b51009a01ec5af8ca50002504458e809b0656013403d8b5f0fba44743948b5324960bea026c5e90fba06d44d486df16a500f6016803d282201345919201129620049d48b8f0442444c585404d808200b4a0887dd009e013464e80e0809b00b403d804f008200bc016879b066e25b402686190246012447587b31745013e017802d28220cac2f4809b0fba1b7c0da8001a27244ec3178001012a061201ec03d079a1e6c017802d00822d9402c86190c3e2d9cc3a8b6f009e250449f893911f623ac88a91f707da00bcc3a8b6f0e4a15442f4802d00821f74c52959316c601b40da8937073a481a036c02d000a036c20b81f316e5016619b804916ce4b84927894b1002013e9d4911316da02bc58340498f36048c46980fb2726482452e914b15b604f4303403d8f3600bc020803d16ca1f5c49f893911a64454024924f0fca2dbcc3a8b672412151c1ba8036809300f45b2804900821f5c49c9115127e23ac3cd802f005a187c5b3987516de47dc1f680db25a22dca024c0410fae24e488a9201163e2504930879b005e17a401687dd21d206d42f08d7716ce1e9c30c83ed30ea44e45b7808108ca049c024403d805a0f64008402f805e08ec016402f805a010401783a907a600f402781d716aa0fc4568807a809f0ea402087dd0cee4ef49a38f01169e252c08693eb013a1f9a01ecb5117162c2c1f88a650fce2ddc4a5827910024ea45c7402f8082013c01e8b4d0f3600ba01ec04f005a0104a08803d163a1e6c9108b22807b00b401e804f0cee0104394807b1b5241ac0be88fb286214ec1f6921d005a01ec36a8b0a809f00b401e8b6916aa50445939201129201ea01ec3cd005a1f7401e8b6916aa06d45d79411164e48044a58801009e2eac03b8200809f50445939201129620041958a2b1752) (q (ReplayFast.packedGroup 6 0x1584000400380020014117801d00050016000800d00ca00040038055001a016c004800516ee02ac07a40058f1e000400293910c32019c042800b26f100260008007001a016c0028009001e01a4042400d801200040038055001a2e5c5a58b61223a1bbc0da83230a9200ec49687b4801b001c0da800d16a2002459d8001000e01546d39352801b17a4000800700aa1e3c0048d270a9241949c893530c32250449f893911f6485c88a8011002a004c900805d00be0034a2486d3275e5d7a009c7210dfa000407b801316b500463c79353127244548e6894111f6498437e889d02765f24be9801b058a06da004c001000e015419b8009002206d49a982cf128224fc49c88fb222a005c09d89650c1e2d4200bc78f002247341f69231002a504402e920113f22d6c1ec83b8802b1c8437e8001140e05d4009d37d007d004600080050f1e019c042821f00171be403840098002001c00485e9036a016a004cb9717620004003805518820cac00c893f11d60f644648247174a250447d85491332026c19b80010046015c52b82cb1791001e0008013000e0004004800b15fe0032005c0110012002c0038787000200541e683d11b762d9469381e5003e0ce40198f510f4e0e942f9844c802b0044004800b000203cc655893f002e0ce400a879b173a0c8c108873b16d1005e0f28000802b0044004800700022bfc00080f3195624e488a80f68023002400580070f0e000407986fd0c722e5c5a580e916ea2ec400883250a920fa403081e5163205fc19c90611ea23d340ea987d10921e3441a802513222e94811804b1cfd00260058007000203cc6808009169603a45ba8cab064a00bc49f40098002340400a8017000203cc39081e50011005e0008d0103ca0f3400f83d100661acc5b283a5169a1a7c062832316de5e845b14015800203cc59d8b37167a2cd434f8cb1064e627c5a2400b80c60002003c00b000e00042e88046800f001c000800b002600a400681e507ba0ce4008803307aa0e8c1d2801503be04e40fe80c3087e023a00acb05028e2c2c9fc8b0e80170004009800b000e000407986fd001a00a400b801516ce4b4c5a9401797522da45c58b990cd21daa00ac7210f32349c2a592df16ca0a745c7400d96962cec59e8d27167d002e00081e50049001e00080f3000e174431180a2801338bc4d740078002184411c801303ca03cc37e8211000e18944d785670a6214ac2ed80d300a6143420f80331a720fb41e69794800f2f0c5d28b4b16ea2d8433487a11bfd000602080090002005c0038015001a002c9b98b73035e2d7c58b8325025e03bc89b817d174608dc1568bae8017005400683ed07fa002c58b8b01160e2ef400e400b87fa002c1f6800d226e24e48ac80212a9600741118b1e802b003467b8b49160600748b393731636004417c823c800f00040068009002e33dc0208007166a2cdc5818327240609b4097893902fa45641d98db707da2c6c9998237167a0ab459f40078082005c000800d0012001c00a8b4d160a0c9489b812f02fa596c5a987931ec208dc5aa40158012000400b8041000e003467b8015004e596c0164027804e0fbc580870b054216dcb2d8b24802b0104000800d002e4ccc0168015005644dc585402b80024ccc3d8893f11d625b49624027801a009c999802b005b2c1c5b3913726ce3d7a015c6cb125a3d7c6408b0c804f0c8c01395ad133d009e0068b071b4e44da003c00d19ee0fb400583fd0022001c2018407004e1e5419183891df6412407580ed03a2212c415802b160e44dc03c84b1127e533443e402b87120c8c4cf80150282223ca669464804f2d345829873163900865a48b7328862cc200fcb6707a22cf200bc009002e00040068041006a009c37e81af003e32ac49f88eb00563294962802080575c645a8401f87a2007c2dd8b64804f0024000800d002e00d41f4807301ba01ac071820d016a30f41f68011013e0f445b28b73194a007c539870302ea01dc5b6401f813e2b7c96240178002005c1f48009001a00446dd809f003e4dcc205800b0f461f343e283e9032a113430b8719019231dc0e6401fa6e6002c020801d22ce00cc0bb81cf26a62504930802b24ba4c7c5cf898d1649005e3398001801200045a5801f002e2d84191802707ba01840be913900022d8400b80091696007c58c9137127e009c1ee8b75064601840be893922b2552c681802d01fe3104017c69f01bd00b600086132a62079c5cb8ba50e2a07a45e1402780120004013801f800200245b0801707d2007c5998001005a2dd4074830a805b00045cb804130aa022c2138ba503064d4c5c385af0579007e000925501d2004200bc01f07d200040048b4b163244dc49f88eb005a007c0218007000201045b0800916960c8c5d89137055a2e9400787870106005c17c869f0d62100c0298b3301ae1cf4175402d979e4474377802c803f0004004801f179e44743778011040603a403f8b87266a24fc475802da8c62e5a00fc0010012007c013c2030021007e02080010012009c5ba802d0dfa4d4c4a088fb00fe2e1c288801f05ee002c18387470e46011200fc001176201049a98941116e1bf403f8b870a225f3405888fb12b200c4891836304322f0c00f8bc8805b0004004802716ea09dc3e88b4b16c20c8c002806b019a02245998bc90182) (ReplayFast.packedGroup 0 0x40f28003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42022 : (runProg 6 (evenMask 217) (s42022,get4 s42022 0) p42022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h46 h58 h62 h64 h78 h79 h91 h96 h103 h106 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s42022 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3331,Z7205,(R u1 Z4 1)⟩,⟨Z864,(R Z4274 u106 106),Z864,Z864⟩,⟨(R (R Z1605 u79 79) u91 91),Z5107,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2334,Z5796,Z2334,Z2334⟩⟩,⟨⟨(R u68 Z167 68),Z3581,(R (R Z7587 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),Z4510,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1853 68),(R Z5270 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u116 Z2598 116),Z6210,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u68 Z377 68),Z3784,(R Z7837 u46 46),(R u68 Z377 68)⟩,⟨(R Z1207 u32 32),(R (R Z4904 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2025 103),Z5398,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2757 53),Z6533,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z619,(R (R Z4088 u15 15) u79 79),Z619,Z619⟩,⟨Z1365,(R (R Z4997 u15 15) u79 79),Z1365,Z1365⟩,⟨Z2210,Z5563,Z2210,Z2210⟩,⟨(R u121 Z2943 121),Z6821,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3384,(R (R Z7286 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z908,Z4311,Z908,Z908⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5153 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2413,Z5839,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z207 65),Z3613,(R (R Z7651 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1113,Z4592,Z1113,Z1113⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5295,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u116 Z2695 116),Z6302,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3835,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z4925 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2056,(R Z5447 u91 91),Z2056,Z2056⟩,⟨(R u53 Z2808 53),(R Z6588 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z682 78),Z4122,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1436,(R (R Z5025 u15 15) u79 79),Z1436,Z1436⟩,⟨Z2236,(R Z5668 u106 106),Z2236,Z2236⟩,⟨(R u57 Z3015 57),Z6920,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3441,(R (R Z7422 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z967 u91 91),(R Z4358 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1734,Z5174,Z1734,Z1734⟩,⟨Z2472,Z6006,Z2472,Z2472⟩⟩,⟨⟨Z264,Z3692,(R (R Z7717 u64 64) u128 128),Z264⟩,⟨Z1130,Z4632,Z1130,Z1130⟩,⟨Z1961,Z5331,Z1961,Z1961⟩,⟨(R u116 Z2717 116),Z6362,(R u116 Z2717 116),(R u116 Z2717 116)⟩⟩,⟨⟨(R Z515 u15 15),Z3877,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1305,(R (R Z4945 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2076,(R Z5481 u91 91),Z2076,Z2076⟩,⟨Z2875,(R Z6674 u46 46),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z698 78),Z4168,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1487,(R (R Z5044 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2258,Z5693,Z2258,Z2258⟩,⟨Z3088,(R (R Z7021 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3498,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z4410,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R Z1790 u39 39),(R Z5210 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2503 u128 128),Z6114,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u4 Z339 4),Z3733,(R (R Z7767 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1164,Z4674,Z1164,Z1164⟩,⟨(R u103 Z2004 103),(R Z5375 u106 106),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2740 117),Z6462,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4056 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1339,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1339,Z1339⟩,⟨Z2145,Z5526,Z2145,Z2145⟩,⟨(R u57 Z2927 57),Z6734,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4222,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u78 Z1532 78),Z5072,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2291 u106 106),(R Z5765 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7106 u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,(R (R Z7226 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z882,Z4285,Z882,Z882⟩,⟨(R u96 Z1637 96),Z5114,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2345,Z5803,Z2345,Z2345⟩⟩,⟨⟨(R u68 Z171 68),Z3586,(R (R Z7604 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1084,(R Z4560 u106 106),Z1084,Z1084⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5276 u106 106),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2602 116),Z6234,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z387,Z3801,(R (R (R Z7845 u46 46) u64 64) u128 128),Z387⟩,⟨Z1211,(R (R Z4909 u15 15) u79 79),Z1211,Z1211⟩,⟨(R u103 Z2029 103),Z5404,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6550,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4096 u15 15) u79 79),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1398,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1398,Z1398⟩,⟨Z2219,Z5569,Z2219,Z2219⟩,⟨(R u121 Z2976 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,(R (R Z7319 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z915,(R (R Z4330 u91 91) u106 106),Z915,Z915⟩,⟨(R u65 Z1689 65),Z5158,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 Z2432 103),Z5847,(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨(R u65 Z214 65),Z3637,(R (R Z7672 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1117,Z4604,Z1117,Z1117⟩,⟨Z1924,Z5300,Z1924,Z1924⟩,⟨(R u116 Z2701 116),Z6322,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨Z440,Z3854,Z440,Z440⟩,⟨(R u57 Z1250 57),(R (R Z4930 u15 15) u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u103 Z2060 103),(R Z5453 u91 91),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2821 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z686 78),Z4134,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1447,(R (R Z5030 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2240,Z5674,Z2240,Z2240⟩,⟨(R u121 Z3036 121),Z6940,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3469,(R (R Z7443 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R Z4382 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1741,Z5182,Z1741,Z1741⟩,⟨(R (R Z2480 u46 46) u64 64),Z6030,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z274 78),Z3710,(R Z7727 u46 46),(R u78 Z274 78)⟩,⟨Z1137,Z4640,Z1137,Z1137⟩,⟨Z1965,Z5336,Z1965,Z1965⟩,⟨(R u53 Z2724 53),(R Z6386 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3881,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1317,(R (R Z4949 u15 15) u79 79),Z1317,Z1317⟩,⟨(R u57 Z2089 57),(R Z5489 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2885 u52 52) u64 64),(R (R Z6686 u64 64) u128 128),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4176,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1498,(R (R Z5050 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2266,Z5701,Z2266,Z2266⟩,⟨(R u116 Z3098 116),(R (R Z7035 u64 64) u128 128),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3531,(R (R Z7511 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1023,Z4480,Z1023,Z1023⟩,⟨Z1805,(R Z5219 u91 91),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6134,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z3739,(R Z7787 u46 46),(R u4 Z346 4)⟩,⟨Z1172,Z4682,Z1172,Z1172⟩,⟨(R u103 Z2009 103),(R Z5379 u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2744 117),(R Z6478 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4063 u15 15) u79 79) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1344,(R (R Z4971 u15 15) u79 79),Z1344,Z1344⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5542 u106 106),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2931 121),Z6761,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4232,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5079,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2295,(R Z5770 u106 106),Z2295,Z2295⟩,⟨(R Z3237 u61 61),(R (R Z7127 u64 64) u128 128),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R (R Z7256 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z889,Z4292,Z889,Z889⟩,⟨(R u96 Z1644 96),Z5131,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u78 Z2378 78),Z5813,(R u78 Z2378 78),(R u78 Z2378 78)⟩⟩,⟨⟨Z175,Z3594,(R (R Z7622 u64 64) u128 128),Z175⟩,⟨Z1093,(R Z4566 u106 106),Z1093,Z1093⟩,⟨Z1871,Z5285,Z1871,Z1871⟩,⟨(R Z2635 u52 52),Z6258,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u1 Z396 1),Z3808,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1217 96),(R (R Z4914 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2044,Z5414,Z2044,Z2044⟩,⟨(R u117 Z2782 117),(R (R Z6565 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4106 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1415 u32 32),(R (R (R Z5016 u15 15) u79 79) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2223,Z5574,Z2223,Z2223⟩,⟨(R u57 Z3001 57),(R (R Z6862 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3418,(R (R Z7361 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z922,(R Z4341 u91 91),Z922,Z922⟩,⟨(R u65 Z1700 65),Z5162,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2439,Z5865,Z2439,Z2439⟩⟩,⟨⟨Z228,Z3645,(R (R (R Z7684 u46 46) u64 64) u128 128),Z228⟩,⟨Z1122,Z4612,Z1122,Z1122⟩,⟨(R Z1948 u46 46),Z5306,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u116 Z2706 116),(R Z6334 u46 46),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R Z466 u14 14),Z3861,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u121 Z1279 121),(R (R Z4934 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2065 103),(R (R Z5469 u91 91) u106 106),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2836 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z690 78),Z4157,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1459,(R (R Z5035 u15 15) u79 79),Z1459,Z1459⟩,⟨Z2244,Z5680,Z2244,Z2244⟩,⟨Z3052,Z6966,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3473,Z7463,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),Z4394,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1761,Z5194,Z1761,Z1761⟩,⟨Z2485,Z6062,Z2485,Z2485⟩⟩,⟨⟨(R Z304 u39 39),Z3718,(R (R Z7740 u64 64) u128 128),(R Z304 u39 39)⟩,⟨Z1151,Z4654,Z1151,Z1151⟩,⟨Z1969,Z5355,Z1969,Z1969⟩,⟨(R u53 Z2729 53),Z6422,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z546,Z3885,Z546,Z546⟩,⟨Z1328,(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),Z1328,Z1328⟩,⟨(R u121 Z2121 121),(R Z5494 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u116 Z2898 116),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4190,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u62 Z1507 62),Z5057,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2274,(R Z5755 u106 106),Z2274,Z2274⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7067 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3540,(R (R Z7538 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u53 Z1039 53),Z4486,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1822 4),(R Z5248 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6150,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z3760,(R Z7799 u46 46),(R u4 Z353 4)⟩,⟨Z1179,Z4696,Z1179,Z1179⟩,⟨(R u103 Z2013 103),Z5385,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2749 117),Z6494,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4074 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1349,(R (R Z4975 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2193,(R Z5548 u106 106),Z2193,Z2193⟩,⟨(R u121 Z2935 121),Z6779,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z833,Z4244,Z833,Z833⟩,⟨Z1566,Z5084,Z1566,Z1566⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5779 u106 106),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z3259 u128 128),(R (R Z7162 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R (R Z7271 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z899,Z4300,Z899,Z899⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5148 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2401,Z5823,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z188 1),Z3601,(R Z7627 u46 46),(R u1 Z188 1)⟩,⟨Z1104,(R Z4576 u106 106),Z1104,Z1104⟩,⟨(R u117 Z1903 117),Z5289,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2649 116),(R (R Z6290 u64 64) u128 128),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u65 Z421 65),Z3828,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,(R (R Z4920 u15 15) u79 79),Z1224,Z1224⟩,⟨Z2050,(R Z5425 u91 91),Z2050,Z2050⟩,⟨(R u117 Z2789 117),Z6581,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4117 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1431 96),(R (R Z5021 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2230,(R Z5664 u106 106),Z2230,Z2230⟩,⟨(R u57 Z3011 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3425,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z938,(R Z4348 u91 91),Z938,Z938⟩,⟨Z1717,Z5167,Z1717,Z1717⟩,⟨Z2454,Z5982,Z2454,Z2454⟩⟩,⟨⟨(R Z253 u14 14),Z3677,(R Z7701 u46 46),(R Z253 u14 14)⟩,⟨Z1126,Z4624,Z1126,Z1126⟩,⟨Z1954,(R Z5319 u91 91),Z1954,Z1954⟩,⟨(R u116 Z2713 116),(R (R Z6348 u64 64) u128 128),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R Z490 u106 106),Z3873,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1291,(R (R Z4940 u15 15) u79 79),Z1291,Z1291⟩,⟨Z2070,(R Z5476 u91 91),Z2070,Z2070⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z6669 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z694 78),Z4161,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1476,(R (R Z5039 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2253,Z5687,Z2253,Z2253⟩,⟨(R (R Z3076 u52 52) u58 58),(R (R Z6991 u64 64) u128 128),(R (R Z3076 u52 52) u58 58),(R (R Z3076 u52 52) u58 58)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3489,(R (R Z7478 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u68 Z1004 68),Z4402,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1765,Z5200,Z1765,Z1765⟩,⟨Z2495,(R Z6086 u46 46),Z2495,Z2495⟩⟩,⟨⟨(R u103 Z323 103),Z3726,(R (R Z7758 u64 64) u128 128),(R u103 Z323 103)⟩,⟨Z1160,Z4662,Z1160,Z1160⟩,⟨Z1973,Z5359,Z1973,Z1973⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6446 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z555 4),Z3971,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1335,(R (R (R Z4960 u15 15) u79 79) u91 91),Z1335,Z1335⟩,⟨(R u121 Z2128 121),(R Z5502 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),Z6719,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4206,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1527 96),Z5065,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2285,(R Z5761 u106 106),Z2285,Z2285⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7087,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3568,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),Z4496,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1833 4),Z5255,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2560,Z6174,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z367 68),Z3776,(R (R Z7826 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1186,Z4707,Z1186,Z1186⟩,⟨(R u103 Z2021 103),Z5391,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2753,(R Z6518 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1358,(R (R Z4993 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2198,Z5558,Z2198,Z2198⟩,⟨(R u121 Z2939 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4256 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1581 96),(R Z5096 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2322,Z5789,Z2322,Z2322⟩,⟨Z3317,Z7189,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R (R Z7214 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z865,(R Z4275 u106 106),Z865,Z865⟩,⟨(R u96 Z1633 96),Z5108,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2336,Z5797,Z2336,Z2336⟩⟩,⟨⟨(R u68 Z168 68),Z3582,Z7589,(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),Z4512,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5271 u106 106),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2599 116),Z6214,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u68 Z378 68),Z3786,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R Z1208 u32 32),(R (R Z4905 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2026 103),Z5399,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6538,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4090 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1367,(R (R Z4998 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2212,Z5566,Z2212,Z2212⟩,⟨(R u121 Z2944 121),Z6823,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3385,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z911,(R Z4314 u91 91),Z911,Z911⟩,⟨Z1659,(R Z5154 u106 106),Z1659,Z1659⟩,⟨Z2428,Z5842,Z2428,Z2428⟩⟩,⟨⟨(R u65 Z208 65),Z3620,(R (R Z7659 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1114,Z4593,Z1114,Z1114⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5297,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u116 Z2697 116),Z6310,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3837,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2057 103),(R Z5448 u91 91),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2810 53),(R (R Z6597 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z683 78),Z4126,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1438 96),(R (R Z5026 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2237,(R Z5671 u106 106),Z2237,Z2237⟩,⟨(R u121 Z3026 121),(R (R Z6931 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3443,Z7428,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z968 u91 91),(R Z4366 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1735,Z5175,Z1735,Z1735⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6014 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z268 78),Z3696,(R (R Z7722 u64 64) u128 128),(R u78 Z268 78)⟩,⟨Z1132,Z4634,Z1132,Z1132⟩,⟨Z1962,Z5332,Z1962,Z1962⟩,⟨(R u116 Z2718 116),Z6370,(R u116 Z2718 116),(R u116 Z2718 116)⟩⟩,⟨⟨Z517,Z3878,Z517,Z517⟩,⟨(R Z1310 u58 58),(R (R Z4946 u15 15) u79 79),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2082,(R Z5482 u91 91),Z2082,Z2082⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z6676 u46 46),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z699 78),Z4170,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1495,(R (R Z5046 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2259,Z5694,Z2259,Z2259⟩,⟨(R u116 Z3092 116),(R (R Z7026 u64 64) u128 128),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3501,(R (R Z7487 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),Z4418,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z1796 103),(R Z5213 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2504 u128 128),Z6122,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),Z3735,(R (R Z7775 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1165,Z4676,Z1165,Z1165⟩,⟨(R u103 Z2005 103),(R Z5376 u106 106),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2741 117),Z6466,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4058 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1340,(R (R Z4967 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2151,Z5528,Z2151,Z2151⟩,⟨(R u57 Z2928 57),Z6740,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4226,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u78 Z1534 78),(R Z5073 u91 91),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2292 u106 106),(R Z5767 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7117 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,(R (R Z7237 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z885,Z4286,Z885,Z885⟩,⟨(R u96 Z1638 96),(R Z5128 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2346,Z5806,Z2346,Z2346⟩⟩,⟨⟨(R u68 Z172 68),Z3589,(R Z7608 u46 46),(R u68 Z172 68)⟩,⟨Z1087,(R Z4562 u106 106),Z1087,Z1087⟩,⟨(R u68 Z1862 68),Z5277,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2606,Z6242,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z389 1),Z3803,(R (R Z7847 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1212,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1212,Z1212⟩,⟨Z2030,Z5407,Z2030,Z2030⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6552,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4098 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1403,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1403,Z1403⟩,⟨Z2220,Z5571,Z2220,Z2220⟩,⟨(R u121 Z2981 121),Z6845,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3413,(R (R Z7331 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z916,(R Z4334 u91 91),Z916,Z916⟩,⟨(R u65 Z1692 65),Z5159,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2433,Z5849,Z2433,Z2433⟩⟩,⟨⟨(R u65 Z218 65),Z3641,(R Z7674 u46 46),(R u65 Z218 65)⟩,⟨Z1118,Z4606,Z1118,Z1118⟩,⟨Z1931,Z5302,Z1931,Z1931⟩,⟨(R u116 Z2703 116),Z6326,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R Z461 u14 14),Z3858,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1268 121),(R (R Z4931 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u103 Z2061 103),(R (R Z5464 u91 91) u106 106),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2833 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z687 78),Z4142,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1448,(R (R Z5031 u15 15) u79 79),Z1448,Z1448⟩,⟨Z2241,Z5675,Z2241,Z2241⟩,⟨(R u121 Z3037 121),Z6943,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3470,(R Z7449 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),Z4386,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1744,Z5189,Z1744,Z1744⟩,⟨Z2481,Z6042,Z2481,Z2481⟩⟩,⟨⟨Z277,Z3712,(R (R (R Z7729 u46 46) u64 64) u128 128),Z277⟩,⟨Z1141,Z4646,Z1141,Z1141⟩,⟨Z1966,Z5339,Z1966,Z1966⟩,⟨(R u53 Z2725 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3882,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1319,(R (R Z4951 u15 15) u79 79),Z1319,Z1319⟩,⟨(R u57 Z2095 57),(R Z5490 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z2892 116),(R (R Z6688 u64 64) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u78 Z703 78),Z4178,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1499,(R (R Z5051 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2267,Z5704,Z2267,Z2267⟩,⟨(R Z3101 u128 128),Z7038,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3534,Z7512,(R u4 Z156 4)⟩,⟨(R u53 Z1027 53),Z4482,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z1808 103),Z5228,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6136,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z3756,(R (R Z7790 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1176,Z4690,Z1176,Z1176⟩,⟨(R u103 Z2010 103),(R Z5381 u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2745 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1346,(R (R Z4972 u15 15) u79 79),Z1346,Z1346⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5543 u106 106),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2932 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z811,Z4234,Z811,Z811⟩,⟨(R u78 Z1543 78),Z5080,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2308,(R Z5773 u106 106),Z2308,Z2308⟩,⟨Z3256,(R (R Z7136 u64 64) u128 128),Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R Z7261 u46 46),(R u1 Z16 1)⟩,⟨Z890,Z4294,Z890,Z890⟩,⟨(R u96 Z1646 96),Z5132,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u78 Z2383 78),Z5817,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u1 Z176 1),Z3595,(R Z7623 u46 46),(R u1 Z176 1)⟩,⟨Z1098,(R Z4570 u106 106),Z1098,Z1098⟩,⟨(R u53 Z1879 53),Z5286,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,Z6270,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z398 1),Z3823,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1219 96),(R (R Z4915 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2045,(R Z5419 u91 91),Z2045,Z2045⟩,⟨(R u117 Z2783 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4108 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1417 u32 32),(R (R (R Z5017 u15 15) u79 79) u106 106),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2224,Z5576,Z2224,Z2224⟩,⟨(R u57 Z3002 57),(R (R Z6868 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,(R (R Z7369 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z926,(R Z4342 u91 91),Z926,Z926⟩,⟨(R u65 Z1703 65),Z5164,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u103 Z2441 103),Z5970,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨Z244,Z3647,(R (R Z7686 u64 64) u128 128),Z244⟩,⟨Z1123,Z4619,Z1123,Z1123⟩,⟨(R Z1949 u46 46),(R Z5313 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u116 Z2707 116),Z6338,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u78 Z467 78),Z3862,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1280 121),(R (R Z4936 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u103 Z2066 103),(R (R Z5470 u91 91) u106 106),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2843 117),Z6654,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z691 78),Z4158,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1469 u61 61),(R (R Z5036 u15 15) u79 79),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2245,Z5681,Z2245,Z2245⟩,⟨(R (R (R Z3073 u52 52) u58 58) u64 64),(R (R Z6970 u64 64) u128 128),(R (R (R Z3073 u52 52) u58 58) u64 64),(R (R (R Z3073 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3475,(R (R Z7467 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),Z4396,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1762 u106 106),Z5196,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2487,Z6074,Z2487,Z2487⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3719,(R Z7744 u46 46),(R (R Z306 u15 15) u39 39)⟩,⟨Z1156,Z4656,Z1156,Z1156⟩,⟨Z1970,Z5356,Z1970,Z1970⟩,⟨(R u53 Z2731 53),Z6426,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3914 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1329,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1329,Z1329⟩,⟨(R u121 Z2123 121),(R Z5496 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2901,(R (R Z6706 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4192,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u62 Z1509 62),(R Z5058 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2275,(R Z5756 u106 106),Z2275,Z2275⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z7071,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3548,(R (R Z7556 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),Z4488,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1825 4),Z5250,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6154 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z3762,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1180,Z4698,Z1180,Z1180⟩,⟨(R u103 Z2014 103),Z5386,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2750 117),Z6501,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4076 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1351,(R (R Z4976 u15 15) u79 79),Z1351,Z1351⟩,⟨Z2194,(R Z5550 u106 106),Z2194,Z2194⟩,⟨(R u121 Z2936 121),Z6781,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4250,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1568,Z5087,Z1568,Z1568⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5782 u106 106),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z3260 u128 128),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R Z7274 u46 46),(R u65 Z22 65)⟩,⟨Z901,Z4302,Z901,Z901⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5149 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2402,Z5824,Z2402,Z2402⟩⟩,⟨⟨(R u1 Z193 1),Z3602,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u1 Z193 1)⟩,⟨Z1105,(R Z4578 u106 106),Z1105,Z1105⟩,⟨(R u117 Z1905 117),Z5292,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2665,(R (R Z6292 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z422 65),Z3829,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1226 96),(R (R Z4921 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2052 u39 39),(R Z5428 u91 91),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2805 u126 126),Z6582,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4118 u15 15) u79 79),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1432 96),(R (R Z5022 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2233,(R Z5665 u106 106),Z2233,Z2233⟩,⟨(R u57 Z3012 57),(R (R Z6882 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3427,(R (R Z7410 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z956,(R Z4350 u91 91),Z956,Z956⟩,⟨Z1723,Z5168,Z1723,Z1723⟩,⟨Z2459,Z5986,Z2459,Z2459⟩⟩,⟨⟨(R Z254 u14 14),Z3689,(R (R Z7704 u64 64) u128 128),(R Z254 u14 14)⟩,⟨Z1127,Z4626,Z1127,Z1127⟩,⟨Z1955,(R Z5320 u91 91),Z1955,Z1955⟩,⟨(R u116 Z2714 116),Z6350,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨Z493,Z3874,Z493,Z493⟩,⟨Z1299,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1299,Z1299⟩,⟨Z2071,(R Z5477 u91 91),Z2071,Z2071⟩,⟨(R u117 Z2847 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z695 78),Z4162,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1478,(R (R Z5041 u15 15) u79 79),Z1478,Z1478⟩,⟨Z2254,Z5688,Z2254,Z2254⟩,⟨(R (R (R Z3078 u52 52) u58 58) u64 64),(R (R Z7000 u64 64) u128 128),(R (R (R Z3078 u52 52) u58 58) u64 64),(R (R (R Z3078 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3491,(R Z7479 u46 46),(R u4 Z147 4)⟩,⟨(R u116 (R u68 Z1006 68) 116),Z4404,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R Z1787 u39 39),Z5201,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2498,(R (R Z6098 u64 64) u128 128),Z2498,Z2498⟩⟩,⟨⟨(R Z328 u79 79),Z3727,(R (R Z7762 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1161,Z4664,Z1161,Z1161⟩,⟨Z1974,Z5362,Z1974,Z1974⟩,⟨(R u117 Z2737 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4050 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1336,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1336,Z1336⟩,⟨(R Z2131 u106 106),(R Z5503 u91 91),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2921 57),Z6725,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4214 u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1528 96),Z5066,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2287,(R Z5762 u106 106),Z2287,Z2287⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z7091 u46 46),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3574,(R (R Z7577 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),Z4498,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1836 4),Z5257,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6186,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩⟩,⟨⟨(R u68 Z371 68),Z3778,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1195,Z4718,Z1195,Z1195⟩,⟨(R u103 Z2022 103),Z5393,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2754 53),(R (R Z6529 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z595,(R (R Z4085 u15 15) u79 79),Z595,Z595⟩,⟨Z1361,(R (R Z4994 u15 15) u79 79),Z1361,Z1361⟩,⟨Z2202,Z5559,Z2202,Z2202⟩,⟨(R u121 Z2940 121),Z6808,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4258,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1583 96),(R Z5098 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2323,Z5790,Z2323,Z2323⟩,⟨Z3319,Z7191,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3341,Z7220,(R u1 Z8 1)⟩,⟨Z869,Z4279,Z869,Z869⟩,⟨(R u96 Z1634 96),Z5109,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2342,Z5798,Z2342,Z2342⟩⟩,⟨⟨(R u68 Z169 68),Z3583,(R (R Z7596 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1070,(R Z4556 u106 106),Z1070,Z1070⟩,⟨(R u68 Z1857 68),(R Z5273 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2600 116),(R Z6218 u46 46),(R u116 Z2600 116),(R u116 Z2600 116)⟩⟩,⟨⟨(R u68 Z379 68),Z3787,(R (R Z7841 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1209,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1209,Z1209⟩,⟨(R u103 Z2027 103),Z5402,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2759 53),Z6542,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4092 u15 15) u79 79),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1394,(R (R Z4999 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2216,Z5567,Z2216,Z2216⟩,⟨(R u121 Z2945 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3386,(R (R Z7291 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z913,(R Z4322 u91 91),Z913,Z913⟩,⟨(R u1 Z1663 1),(R Z5156 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2429 103),Z5843,(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨(R u65 Z212 65),Z3633,Z7662,(R u65 Z212 65)⟩,⟨Z1115,Z4596,Z1115,Z1115⟩,⟨(R u117 Z1914 117),Z5298,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 Z2699 116),Z6314,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3839,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z4928 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2058 103),(R Z5449 u91 91),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2817 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z684 78),Z4128,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1439 96),(R (R Z5028 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2238,Z5672,Z2238,Z2238⟩,⟨(R u121 Z3027 121),Z6933,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3445,(R (R Z7433 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z969 u91 91),(R Z4367 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1736,Z5177,Z1736,Z1736⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6026 u64 64) u128 128),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z269 78),Z3707,(R Z7723 u46 46),(R u78 Z269 78)⟩,⟨Z1134,Z4636,Z1134,Z1134⟩,⟨Z1963,Z5333,Z1963,Z1963⟩,⟨(R u53 Z2721 53),Z6372,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3879,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1311 u58 58),(R (R Z4947 u15 15) u79 79),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2083,(R Z5485 u91 91),Z2083,Z2083⟩,⟨(R (R Z2881 u52 52) u64 64),Z6678,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4172,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1496,(R (R Z5047 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2261,Z5697,Z2261,Z2261⟩,⟨(R u116 Z3093 116),(R (R Z7030 u64 64) u128 128),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3527,Z7491,(R u4 Z153 4)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z4474 u106 106),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u103 Z1802 103),(R Z5215 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2505 u128 128),Z6126,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z3737,(R (R Z7781 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1167,Z4678,Z1167,Z1167⟩,⟨(R u103 Z2007 103),(R Z5377 u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2742 117),Z6470,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4061 u15 15) u79 79) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1342,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1342,Z1342⟩,⟨(R (R Z2157 u46 46) u58 58),Z5529,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6745,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4228,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1537 96),Z5074,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2293,(R Z5768 u106 106),Z2293,Z2293⟩,⟨(R (R Z3234 u61 61) u64 64),Z7123,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3355,(R Z7244 u46 46),(R u1 Z13 1)⟩,⟨Z887,Z4288,Z887,Z887⟩,⟨(R u96 Z1640 96),Z5129,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2347,Z5807,Z2347,Z2347⟩⟩,⟨⟨(R u68 Z173 68),Z3591,(R (R Z7611 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1088,(R Z4563 u106 106),Z1088,Z1088⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5278,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨Z2611,Z6246,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z392 1),Z3805,(R (R (R Z7850 u46 46) u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u96 Z1213 96),(R (R Z4912 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2041,Z5408,Z2041,Z2041⟩,⟨(R u53 Z2763 53),(R Z6553 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4102 u15 15) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1409,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1409,Z1409⟩,⟨Z2221,Z5572,Z2221,Z2221⟩,⟨Z2999,(R (R Z6847 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,(R (R Z7342 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z917,(R Z4336 u91 91),Z917,Z917⟩,⟨(R u65 Z1694 65),Z5160,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u103 Z2435 103),Z5856,(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨(R u65 Z219 65),Z3642,(R (R Z7677 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1119,Z4608,Z1119,Z1119⟩,⟨Z1937,Z5303,Z1937,Z1937⟩,⟨(R u116 Z2704 116),Z6330,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R Z462 u14 14),Z3859,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1270 121),(R (R Z4932 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u103 Z2062 103),(R (R Z5465 u91 91) u106 106),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2834 117),Z6634,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4150 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1450,(R (R Z5032 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2242,Z5676,Z2242,Z2242⟩,⟨(R u121 Z3039 121),(R (R Z6945 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3471,(R (R Z7452 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),Z4390,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1750,Z5191,Z1750,Z1750⟩,⟨Z2482,Z6050,Z2482,Z2482⟩⟩,⟨⟨Z281,Z3713,(R (R Z7731 u64 64) u128 128),Z281⟩,⟨Z1146,Z4650,Z1146,Z1146⟩,⟨Z1967,(R Z5353 u106 106),Z1967,Z1967⟩,⟨(R u53 Z2726 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3883,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1322,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1322,Z1322⟩,⟨(R u57 Z2100 57),(R Z5491 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2895,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z704 78),Z4180,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1500,(R (R Z5053 u15 15) u79 79),Z1500,Z1500⟩,⟨Z2268,(R Z5753 u106 106),Z2268,Z2268⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7042,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3538,(R (R Z7521 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),Z4484,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1815,Z5229,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6140,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),Z3758,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1177,Z4692,Z1177,Z1177⟩,⟨(R u103 Z2011 103),Z5383,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2747 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4066 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1347,(R (R Z4973 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2189,(R Z5544 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2933 121),Z6767,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4238,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,Z5081,Z1553,Z1553⟩,⟨Z2310,(R Z5775 u106 106),Z2310,Z2310⟩,⟨Z3257,(R (R Z7144 u64 64) u128 128),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,(R (R Z7264 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z895,Z4296,Z895,Z895⟩,⟨(R u96 Z1649 96),Z5134,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u78 Z2389 78),Z5819,(R u78 Z2389 78),(R u78 Z2389 78)⟩⟩,⟨⟨(R u1 Z180 1),Z3596,Z7624,(R u1 Z180 1)⟩,⟨Z1101,(R Z4572 u106 106),Z1101,Z1101⟩,⟨(R u53 Z1891 53),Z5287,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u116 Z2646 116),Z6276,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u65 Z415 65),Z3826,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1222 96),(R (R Z4917 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2046,(R Z5423 u91 91),Z2046,Z2046⟩,⟨(R u117 Z2785 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z644,(R (R Z4110 u15 15) u79 79),Z644,Z644⟩,⟨(R Z1419 u32 32),(R (R (R Z5018 u15 15) u79 79) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2225,Z5583,Z2225,Z2225⟩,⟨(R u57 Z3003 57),(R (R Z6873 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨Z35,Z3422,(R (R Z7387 u64 64) u128 128),Z35⟩,⟨Z932,(R Z4344 u91 91),Z932,Z932⟩,⟨Z1706,Z5165,Z1706,Z1706⟩,⟨(R u103 Z2444 103),Z5974,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R Z249 u14 14),Z3651,(R Z7693 u46 46),(R Z249 u14 14)⟩,⟨Z1124,Z4621,Z1124,Z1124⟩,⟨Z1951,(R Z5315 u91 91),Z1951,Z1951⟩,⟨(R u116 Z2709 116),(R (R Z6345 u64 64) u128 128),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u78 Z472 78),Z3866,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1282 u91 91),(R (R (R Z4937 u15 15) u79 79) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2067,(R (R Z5472 u91 91) u106 106),Z2067,Z2067⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6658 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z692 78),Z4159,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1472 u61 61),(R (R Z5037 u15 15) u79 79),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2247,Z5682,Z2247,Z2247⟩,⟨(R (R (R Z3074 u52 52) u58 58) u64 64),Z6976,(R (R (R Z3074 u52 52) u58 58) u64 64),(R (R (R Z3074 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3485,(R (R Z7473 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),Z4398,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1763 u106 106),(R Z5198 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2491,Z6078,Z2491,Z2491⟩⟩,⟨⟨(R u103 Z311 103),Z3722,(R (R Z7747 u64 64) u128 128),(R u103 Z311 103)⟩,⟨Z1157,Z4658,Z1157,Z1157⟩,⟨Z1971,Z5357,Z1971,Z1971⟩,⟨(R u53 Z2732 53),(R Z6434 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3915 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1330,(R (R (R Z4958 u15 15) u79 79) u91 91),Z1330,Z1330⟩,⟨(R u121 Z2125 121),(R Z5498 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z2904 116),(R (R Z6708 u64 64) u128 128),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4194 u91 91),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u62 Z1518 62),Z5059,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2276,(R Z5757 u106 106),Z2276,Z2276⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7077,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3550,(R (R Z7560 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),Z4490,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1827 4),Z5251,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6166 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z3763,(R (R Z7816 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1181,Z4700,Z1181,Z1181⟩,⟨(R u103 Z2018 103),Z5387,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2751 117),Z6502,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1353,(R (R Z4978 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2196,Z5551,Z2196,Z2196⟩,⟨(R u121 Z2937 121),Z6787,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4252,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1571,(R Z5088 u91 91),Z1571,Z1571⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5783 u106 106),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R Z3261 u128 128),(R (R Z7171 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R (R Z7277 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z903,Z4304,Z903,Z903⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5150 u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2404,Z5832,Z2404,Z2404⟩⟩,⟨⟨(R u65 Z202 65),Z3603,(R (R Z7631 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1108,(R Z4580 u106 106),Z1108,Z1108⟩,⟨(R u117 Z1907 117),Z5293,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u116 Z2693 116),Z6294,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3830,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1228 96),(R (R (R Z4922 u15 15) u79 79) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2053 u39 39),(R (R Z5444 u91 91) u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2806,Z6584,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4119 u15 15) u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1433 96),(R (R Z5023 u15 15) u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2234,(R Z5666 u106 106),Z2234,Z2234⟩,⟨(R u57 Z3013 57),(R (R Z6900 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3428,Z7412,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u91 91),(R Z4354 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1726,Z5171,Z1726,Z1726⟩,⟨Z2461,Z5990,Z2461,Z2461⟩⟩,⟨⟨(R u78 Z262 78),Z3690,(R Z7708 u46 46),(R u78 Z262 78)⟩,⟨Z1128,Z4628,Z1128,Z1128⟩,⟨Z1957,(R Z5326 u91 91),Z1957,Z1957⟩,⟨(R u116 Z2715 116),Z6354,(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨Z509,Z3875,Z509,Z509⟩,⟨Z1300,(R (R Z4943 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2072,(R Z5478 u91 91),Z2072,Z2072⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z6672 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z696 78),Z4164,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1484,(R (R Z5042 u15 15) u79 79),Z1484,Z1484⟩,⟨Z2255,Z5689,Z2255,Z2255⟩,⟨(R u116 Z3086 116),(R (R Z7008 u64 64) u128 128),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3493,(R (R Z7482 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u68 Z1008 68),Z4406,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1788 u39 39),Z5204,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2501 u128 128),(R (R Z6100 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z334,Z3729,(R Z7763 u46 46),Z334⟩,⟨Z1162,Z4670,Z1162,Z1162⟩,⟨Z1975,(R Z5373 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2738 117),Z6450,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4052 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1337,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1337,Z1337⟩,⟨Z2138,Z5524,Z2138,Z2138⟩,⟨(R u57 Z2922 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4216 u106 106),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5069,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R Z2289 u106 106),(R Z5763 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3211,(R (R Z7094 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3575,Z7578,(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),Z4502,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1848 68),(R Z5268 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6194,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩⟩,⟨⟨(R u68 Z372 68),Z3780,(R Z7833 u46 46),(R u68 Z372 68)⟩,⟨Z1198,Z4720,Z1198,Z1198⟩,⟨(R u103 Z2023 103),Z5396,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z6530 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z599,(R (R Z4086 u15 15) u79 79),Z599,Z599⟩,⟨Z1363,(R (R Z4995 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2207,Z5560,Z2207,Z2207⟩,⟨(R u121 Z2941 121),Z6815,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4266,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1588 96),(R Z5101 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2325,Z5792,Z2325,Z2325⟩,⟨Z3321,Z7197,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R Z7223 u46 46),(R u1 Z9 1)⟩,⟨Z875,Z4282,Z875,Z875⟩,⟨(R u96 Z1635 96),Z5112,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2344,Z5801,Z2344,Z2344⟩⟩,⟨⟨(R u68 Z170 68),Z3585,(R Z7601 u46 46),(R u68 Z170 68)⟩,⟨Z1076,(R Z4558 u106 106),Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R Z5274 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2601 116),(R (R Z6232 u64 64) u128 128),(R u116 Z2601 116),(R u116 Z2601 116)⟩⟩,⟨⟨Z384,Z3789,(R Z7843 u46 46),Z384⟩,⟨(R u96 Z1210 96),(R (R Z4907 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2028 103),Z5403,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2760 53),Z6546,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4094 u15 15) u79 79),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1396,(R (R Z5001 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2217,Z5568,Z2217,Z2217⟩,⟨(R u121 Z2974 121),Z6836,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3390,(R (R Z7306 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z914,(R Z4324 u91 91),Z914,Z914⟩,⟨(R u1 Z1672 1),Z5157,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2430,Z5846,Z2430,Z2430⟩⟩,⟨⟨(R u65 Z213 65),Z3635,(R (R Z7666 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1116,Z4600,Z1116,Z1116⟩,⟨(R u117 Z1917 117),Z5299,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u116 Z2700 116),Z6318,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z436,Z3840,Z436,Z436⟩,⟨(R u57 Z1248 57),(R (R Z4929 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2059 103),(R Z5451 u91 91),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2819 53),(R (R Z6600 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4130 u91 91),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1444 u91 91),(R (R Z5029 u15 15) u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2239,Z5673,Z2239,Z2239⟩,⟨(R u121 Z3028 121),Z6934,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨Z88,Z3446,Z7439,Z88⟩,⟨Z970,Z4374,Z970,Z970⟩,⟨Z1738,Z5179,Z1738,Z1738⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6028 u64 64) u128 128),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3708,(R (R Z7726 u64 64) u128 128),Z270⟩,⟨Z1135,Z4638,Z1135,Z1135⟩,⟨Z1964,Z5334,Z1964,Z1964⟩,⟨(R u53 Z2722 53),Z6378,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z523,Z3880,Z523,Z523⟩,⟨Z1316,(R (R Z4948 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u57 Z2086 57),(R Z5488 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2883 u64 64),(R (R Z6685 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z701 78),Z4174,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1497,(R (R Z5048 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2264,Z5698,Z2264,Z2264⟩,⟨Z3094,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3530,(R (R Z7500 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R Z4476 u106 106),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u103 Z1803 103),(R Z5216 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2506 u128 128),Z6130,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z3738,(R (R Z7786 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1169,Z4680,Z1169,Z1169⟩,⟨(R u103 Z2008 103),(R Z5378 u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2743 117),Z6474,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1343,(R (R Z4970 u15 15) u79 79),Z1343,Z1343⟩,⟨(R (R Z2159 u46 46) u58 58),Z5531,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2930 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4230,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5076,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R Z2294 u106 106),(R Z5769 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7124 u46 46),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3357,(R (R Z7247 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z888,Z4290,Z888,Z888⟩,⟨(R u96 Z1643 96),Z5130,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2376,Z5811,Z2376,Z2376⟩⟩,⟨⟨(R u68 Z174 68),Z3593,(R (R Z7617 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1090,(R Z4564 u106 106),Z1090,Z1090⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5284,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R Z2634 u52 52),Z6254,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u1 Z395 1),Z3806,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1216 96),(R (R Z4913 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2042,Z5411,Z2042,Z2042⟩,⟨(R u117 Z2780 117),(R Z6554 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4104 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1410,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1410,Z1410⟩,⟨Z2222,Z5573,Z2222,Z2222⟩,⟨(R u57 Z3000 57),(R (R Z6855 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R (R Z7352 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z919,(R Z4338 u91 91),Z919,Z919⟩,⟨(R u65 Z1698 65),Z5161,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u103 Z2438 103),Z5859,(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨Z225,Z3644,(R (R Z7681 u64 64) u128 128),Z225⟩,⟨Z1121,Z4610,Z1121,Z1121⟩,⟨(R Z1945 u46 46),Z5304,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u116 Z2705 116),(R Z6333 u46 46),(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z464,Z3860,Z464,Z464⟩,⟨(R u121 Z1271 121),(R (R Z4933 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u103 Z2064 103),(R (R Z5466 u91 91) u106 106),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6638 u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z689 78),Z4156,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1453,(R (R Z5033 u15 15) u79 79),Z1453,Z1453⟩,⟨Z2243,Z5679,Z2243,Z2243⟩,⟨(R Z3050 u91 91),(R (R Z6958 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3472,(R (R Z7460 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),Z4393,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1760 u106 106),(R Z5193 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2484,Z6054,Z2484,Z2484⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3716,(R Z7737 u46 46),(R (R Z303 u15 15) u39 39)⟩,⟨Z1148,Z4652,Z1148,Z1148⟩,⟨Z1968,Z5354,Z1968,Z1968⟩,⟨(R u53 Z2728 53),Z6410,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3884,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1326,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1326,Z1326⟩,⟨(R u57 Z2102 57),(R Z5493 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u116 Z2897 116),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z758,Z4186,Z758,Z758⟩,⟨Z1505,(R (R Z5055 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2273,(R Z5754 u106 106),Z2273,Z2273⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7052 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3539,(R (R Z7530 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),Z4485,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1818,Z5234,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6146,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),Z3759,(R (R Z7795 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1178,Z4694,Z1178,Z1178⟩,⟨(R u103 Z2012 103),Z5384,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2748 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4068 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1348,(R (R Z4974 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2191,(R Z5547 u106 106),Z2191,Z2191⟩,⟨(R u121 Z2934 121),(R (R Z6778 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4242,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1564,Z5082,Z1564,Z1564⟩,⟨Z2313,(R Z5778 u106 106),Z2313,Z2313⟩,⟨(R Z3258 u128 128),(R (R Z7151 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R Z7268 u46 46),(R u65 Z20 65)⟩,⟨Z897,Z4298,Z897,Z897⟩,⟨(R u96 Z1653 96),Z5137,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2395 u106 106) u126 126),Z5822,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z186 1),Z3599,(R (R Z7626 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1103,(R Z4574 u106 106),Z1103,Z1103⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5288,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u116 Z2647 116),(R Z6278 u46 46),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u65 Z418 65),Z3827,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1223 96),(R (R Z4918 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2047,(R Z5424 u91 91),Z2047,Z2047⟩,⟨(R u117 Z2786 117),Z6578,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z645,(R (R Z4112 u15 15) u79 79),Z645,Z645⟩,⟨(R Z1420 u32 32),(R (R (R Z5020 u15 15) u79 79) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2228,(R Z5663 u106 106),Z2228,Z2228⟩,⟨(R u57 Z3010 57),(R (R Z6877 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3424,(R (R Z7391 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z935,(R Z4346 u91 91),Z935,Z935⟩,⟨Z1712,Z5166,Z1712,Z1712⟩,⟨(R Z2450 u79 79),Z5978,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R Z250 u14 14),Z3675,(R (R Z7696 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1125,Z4622,Z1125,Z1125⟩,⟨Z1952,(R Z5318 u91 91),Z1952,Z1952⟩,⟨(R u116 Z2710 116),(R (R Z6346 u64 64) u128 128),(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u78 Z478 78),Z3868,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1288,(R (R Z4938 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2068,(R Z5474 u91 91),Z2068,Z2068⟩,⟨(R u117 Z2845 117),Z6662,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z693 78),Z4160,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1473 u61 61),(R (R Z5038 u15 15) u79 79),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2248,Z5683,Z2248,Z2248⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z6981 u64 64) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3488,(R Z7475 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),Z4400,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1764 u106 106),Z5199,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2493,Z6082,Z2493,Z2493⟩⟩,⟨⟨(R u103 Z317 103),Z3725,(R (R Z7753 u64 64) u128 128),(R u103 Z317 103)⟩,⟨Z1158,Z4660,Z1158,Z1158⟩,⟨Z1972,Z5358,Z1972,Z1972⟩,⟨(R u53 Z2735 53),(R (R Z6445 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3935 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1331,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1331,Z1331⟩,⟨(R u121 Z2126 121),(R Z5500 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2909 u128 128),Z6716,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4198,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5064,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2278,(R Z5758 u106 106),Z2278,Z2278⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7081 u64 64) u128 128),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3566,(R Z7561 u46 46),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),Z4494,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1831 4),Z5254,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6168 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z3775,(R (R Z7822 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1182,Z4706,Z1182,Z1182⟩,⟨(R u103 Z2020 103),Z5390,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2752 117),Z6510,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1355,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1355,Z1355⟩,⟨Z2197,Z5552,Z2197,Z2197⟩,⟨(R u121 Z2938 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4254 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5095 u91 91),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5785 u106 106),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3263,(R (R Z7187 u64 64) u128 128),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,(R (R Z7282 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z905,Z4310,Z905,Z905⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5151 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2407,Z5838,Z2407,Z2407⟩⟩,⟨⟨(R u65 Z206 65),Z3611,(R (R Z7642 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1110,(R Z4586 u106 106),Z1110,Z1110⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5294,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u116 Z2694 116),Z6298,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3833,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1231,(R (R Z4923 u15 15) u79 79),Z1231,Z1231⟩,⟨(R Z2055 u39 39),(R Z5446 u91 91),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2807 53),(R Z6585 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4120 u15 15) u79 79),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1435,(R (R Z5024 u15 15) u79 79),Z1435,Z1435⟩,⟨Z2235,(R Z5667 u106 106),Z2235,Z2235⟩,⟨(R u57 Z3014 57),(R (R Z6916 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3430,Z7418,(R u68 (R u65 Z62 65) 68)⟩,⟨Z966,(R Z4356 u91 91),Z966,Z966⟩,⟨Z1729,Z5173,Z1729,Z1729⟩,⟨Z2463,Z6000,Z2463,Z2463⟩⟩,⟨⟨(R u78 Z263 78),Z3691,(R (R Z7711 u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1129,Z4630,Z1129,Z1129⟩,⟨Z1959,(R Z5330 u106 106),Z1959,Z1959⟩,⟨(R u116 Z2716 116),Z6358,(R u116 Z2716 116),(R u116 Z2716 116)⟩⟩,⟨⟨(R Z514 u15 15),Z3876,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1302,(R (R Z4944 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2073,(R Z5480 u91 91),Z2073,Z2073⟩,⟨Z2859,(R Z6673 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z697 78),Z4166,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1485,(R (R Z5043 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2256,Z5692,Z2256,Z2256⟩,⟨(R u116 Z3087 116),(R (R Z7015 u64 64) u128 128),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3495,(R Z7483 u46 46),(R u4 Z149 4)⟩,⟨(R u68 Z1010 68),Z4408,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1789,Z5207,Z1789,Z1789⟩,⟨Z2502,Z6110,Z2502,Z2502⟩⟩,⟨⟨(R u4 Z335 4),Z3732,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1163,Z4672,Z1163,Z1163⟩,⟨Z1976,(R Z5374 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2739 117),Z6454,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4054 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1338,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1338,Z1338⟩,⟨Z2140,Z5525,Z2140,Z2140⟩,⟨(R u57 Z2926 57),Z6732,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4220,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1531,Z5070,Z1531,Z1531⟩,⟨(R Z2290 u106 106),(R Z5764 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3230,Z7097,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3577,(R Z7584 u46 46),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),Z4504,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1851 68),(R Z5269 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2585 u58 58),Z6200,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u68 Z373 68),Z3782,(R (R Z7836 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),Z4726,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2024 103),Z5397,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2756 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z618,(R (R Z4087 u15 15) u79 79),Z618,Z618⟩,⟨Z1364,(R (R Z4996 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2208,Z5562,Z2208,Z2208⟩,⟨(R u121 Z2942 121),(R (R Z6817 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z859,Z4268,Z859,Z859⟩,⟨Z1594,(R Z5105 u106 106),Z1594,Z1594⟩,⟨Z2328,Z5795,Z2328,Z2328⟩,⟨Z3323,(R (R Z7201 u64 64) u128 128),Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42022 ok42022)
